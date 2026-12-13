theory Tuple_Symmetric_Invariant
  imports Base_Discharge
begin

text \<open>THE R-GENERALIZATION (Bocher; Heath directed: 'broaden our claim').

      For a phase with gap g after completed gap G = R*g, each mod-g
      class merges R mod-G classes {r + j*g | j < R}. Every lemma of
      the pair (R=2) story lifts mechanically: the tuple invariant is
      factoring through the R merge-set counts; the fold is already
      ratio-agnostic; the base (entering_state_count_factoring) was
      already proved for general G. Probed before building: [8,2,1]
      R=4 (0/96), [12,4,2,1] R=3 and R=2 (0/32, 0/96).\<close>

subsection \<open>R-case mod arithmetic\<close>

text \<open>A position's mod-(R*g) class lies in its mod-g class's merge-set:
      p mod (R*g) = p mod g + j*g for some j < R.\<close>

lemma mod_g_to_mod_Rg:
  fixes p g R :: nat
  assumes g0: "g > 0" and R0: "R > 0"
  shows "\<exists>j < R. p mod (R * g) = p mod g + j * g"
proof -
  define m where "m = p mod (R * g)"
  have mRg: "m < R * g" unfolding m_def using g0 R0 by simp
  have mm: "m mod g = p mod g" unfolding m_def
    by (metis mod_mod_cancel dvd_triv_right)
  define j where "j = m div g"
  have jR: "j < R" unfolding j_def
    using mRg g0 by (simp add: less_mult_imp_div_less mult.commute)
  have "m = m mod g + j * g" unfolding j_def
    by (simp add: mod_div_mult_eq mult.commute)
  hence "m = p mod g + j * g" using mm by simp
  thus ?thesis using jR unfolding m_def by blast
qed

subsection \<open>The tuple invariant\<close>

definition tuple_within_run_symmetric ::
  "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "tuple_within_run_symmetric wire k G g r \<longleftrightarrow>
     (\<forall>p p'. length p = k \<longrightarrow> length p' = k \<longrightarrow>
        (\<forall>j < G div g. count_res G (r + j * g) p = count_res G (r + j * g) p') \<longrightarrow>
        (\<lambda>w. wire (p @ w)) = (\<lambda>w. wire (p' @ w)))"

text \<open>Single-coordinate wires (factoring through ONE count whose class
      is in the merge-set) are tuple-symmetric.\<close>

lemma single_coord_imp_tuple:
  assumes sc: "single_coord_within_run wire k G (r + j0 * g)"
      and j0: "j0 < G div g"
  shows "tuple_within_run_symmetric wire k G g r"
  unfolding tuple_within_run_symmetric_def
proof (intro allI impI)
  fix p p' :: "bool list"
  assume lp: "length p = k" and lp': "length p' = k"
     and agree: "\<forall>j < G div g. count_res G (r + j * g) p = count_res G (r + j * g) p'"
  have "count_res G (r + j0 * g) p = count_res G (r + j0 * g) p'"
    using agree j0 by blast
  thus "(\<lambda>w. wire (p @ w)) = (\<lambda>w. wire (p' @ w))"
    using sc lp lp' unfolding single_coord_within_run_def by blast
qed

subsection \<open>The binop closure (the agnostic pattern, R-tuple instance)\<close>

lemma tuple_within_run_symmetric_binop:
  assumes w1: "tuple_within_run_symmetric wire1 k G g r"
      and w2: "tuple_within_run_symmetric wire2 k G g r"
  shows "tuple_within_run_symmetric (\<lambda>x. F (wire1 x) (wire2 x)) k G g r"
  unfolding tuple_within_run_symmetric_def
proof (intro allI impI)
  fix p p' :: "bool list"
  assume lp: "length p = k" and lp': "length p' = k"
     and agree: "\<forall>j < G div g. count_res G (r + j * g) p = count_res G (r + j * g) p'"
  have c1: "(\<lambda>w. wire1 (p @ w)) = (\<lambda>w. wire1 (p' @ w))"
    using w1 lp lp' agree unfolding tuple_within_run_symmetric_def by blast
  have c2: "(\<lambda>w. wire2 (p @ w)) = (\<lambda>w. wire2 (p' @ w))"
    using w2 lp lp' agree unfolding tuple_within_run_symmetric_def by blast
  show "(\<lambda>w. F (wire1 (p @ w)) (wire2 (p @ w))) = (\<lambda>w. F (wire1 (p' @ w)) (wire2 (p' @ w)))"
  proof (rule ext)
    fix w
    have "wire1 (p @ w) = wire1 (p' @ w)" using c1 by (metis (mono_tags))
    moreover have "wire2 (p @ w) = wire2 (p' @ w)" using c2 by (metis (mono_tags))
    ultimately show "F (wire1 (p @ w)) (wire2 (p @ w)) = F (wire1 (p' @ w)) (wire2 (p' @ w))"
      by simp
  qed
qed

lemma tuple_sym_and:
  "tuple_within_run_symmetric w1 k G g r \<Longrightarrow> tuple_within_run_symmetric w2 k G g r
    \<Longrightarrow> tuple_within_run_symmetric (\<lambda>x. w1 x \<and> w2 x) k G g r"
  by (rule tuple_within_run_symmetric_binop)

lemma tuple_sym_or:
  "tuple_within_run_symmetric w1 k G g r \<Longrightarrow> tuple_within_run_symmetric w2 k G g r
    \<Longrightarrow> tuple_within_run_symmetric (\<lambda>x. w1 x \<or> w2 x) k G g r"
  by (rule tuple_within_run_symmetric_binop)


subsection \<open>cas1 state preservation + the phase fold (R-tuple)\<close>

lemma cas1_state_preserves_tuple:
  assumes ab: "a < n" "b < n" "a \<noteq> b"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and syma: "tuple_within_run_symmetric (wire_of F n a) k G g r"
      and symb: "tuple_within_run_symmetric (wire_of F n b) k G g r"
      and symi: "tuple_within_run_symmetric (wire_of F n i) k G g ri"
      and iab: "i = a \<or> i = b \<Longrightarrow> ri = r"
  shows "tuple_within_run_symmetric (wire_of (\<lambda>x. cas1 a b (F x)) n i) k G g ri"
proof -
  have decomp: "wire_of (\<lambda>x. cas1 a b (F x)) n i =
          (if i = a then (\<lambda>x. wire_of F n a x \<and> wire_of F n b x)
           else if i = b then (\<lambda>x. wire_of F n a x \<or> wire_of F n b x)
           else wire_of F n i)"
    by (rule wire_of_cas1_comp[OF ab Flen])
  show ?thesis
  proof (cases "i = a")
    case True
    have rr: "ri = r" using iab True by simp
    have "tuple_within_run_symmetric (\<lambda>x. wire_of F n a x \<and> wire_of F n b x) k G g r"
      by (rule tuple_sym_and[OF syma symb])
    thus ?thesis using decomp True rr by simp
  next
    case notA: False
    show ?thesis
    proof (cases "i = b")
      case True
      have rr: "ri = r" using iab True by simp
      have "tuple_within_run_symmetric (\<lambda>x. wire_of F n a x \<or> wire_of F n b x) k G g r"
        by (rule tuple_sym_or[OF syma symb])
      thus ?thesis using decomp True notA rr by simp
    next
      case False
      thus ?thesis using decomp notA symi by simp
    qed
  qed
qed

definition phase_tuple_ok :: "(bool list \<Rightarrow> bool list) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "phase_tuple_ok F n k G g \<longleftrightarrow>
     (\<forall>i < n. tuple_within_run_symmetric (wire_of F n i) k G g (i mod g))"

lemma run_pass_preserves_phase_tuple:
  assumes g0: "g > 0"
      and sub: "set cs \<subseteq> set (phase_schedule g n)"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and base: "phase_tuple_ok F n k G g"
  shows "phase_tuple_ok (\<lambda>x. run_pass cs (F x)) n k G g
       \<and> (\<forall>x. length x = n \<longrightarrow> length (run_pass cs (F x)) = n)"
  using sub base Flen
proof (induct cs arbitrary: F)
  case Nil
  thus ?case by (simp add: run_pass_def)
next
  case (Cons pr cs)
  obtain a b where pr: "pr = (a, b)" by (cases pr)
  have mem: "(a, b) \<in> set (phase_schedule g n)" using Cons.prems(1) pr by auto
  from phase_schedule_class_pair[OF g0 mem]
  have abm: "a mod g = b mod g" and an: "a < n" and bn: "b < n" and ab: "a \<noteq> b" by auto
  have step_ok: "phase_tuple_ok (\<lambda>x. cas1 a b (F x)) n k G g"
    unfolding phase_tuple_ok_def
  proof (intro allI impI)
    fix i assume i: "i < n"
    have syma: "tuple_within_run_symmetric (wire_of F n a) k G g (a mod g)"
      using Cons.prems(2) an unfolding phase_tuple_ok_def by blast
    have symb: "tuple_within_run_symmetric (wire_of F n b) k G g (a mod g)"
      using Cons.prems(2) bn abm unfolding phase_tuple_ok_def by metis
    have symi: "tuple_within_run_symmetric (wire_of F n i) k G g (i mod g)"
      using Cons.prems(2) i unfolding phase_tuple_ok_def by blast
    show "tuple_within_run_symmetric (wire_of (\<lambda>x. cas1 a b (F x)) n i) k G g (i mod g)"
    proof (rule cas1_state_preserves_tuple[OF an bn ab Cons.prems(3) syma symb symi])
      assume "i = a \<or> i = b"
      thus "i mod g = a mod g" using abm by auto
    qed
  qed
  have step_len: "\<And>x. length x = n \<Longrightarrow> length (cas1 a b (F x)) = n"
    using Cons.prems(3) by (simp add: cas1_def)
  have unfold: "\<And>x. run_pass (pr # cs) (F x) = run_pass cs (cas1 a b (F x))"
    unfolding run_pass_def pr by simp
  have sub': "set cs \<subseteq> set (phase_schedule g n)" using Cons.prems(1) by auto
  from Cons.hyps[OF sub' step_ok step_len]
  show ?case unfolding unfold by simp
qed


subsection \<open>The base bridge and THE R-KEYSTONE\<close>

text \<open>Count-factoring at modulus G = (G div g)*g implies phase_tuple_ok:
      wire i factors through count_res G (i mod G); mod_g_to_mod_Rg
      places i mod G inside i mod g's merge-set; single_coord_imp_tuple
      lifts. The divisibility g dvd G supplies G = (G div g) * g.\<close>

lemma count_factoring_state_phase_tuple_ok:
  assumes guard: "\<And>i x. i < n \<Longrightarrow> length x \<noteq> n \<Longrightarrow> \<not> wire_of F n i x"
      and factor: "\<And>i x y. i < n \<Longrightarrow> length x = n \<Longrightarrow> length y = n \<Longrightarrow>
                    count_res G (i mod G) x = count_res G (i mod G) y \<Longrightarrow>
                    wire_of F n i x = wire_of F n i y"
      and g0: "g > 0" and gdvd: "g dvd G" and G0: "G > 0"
  shows "phase_tuple_ok F n k G g"
  unfolding phase_tuple_ok_def
proof (intro allI impI)
  fix i assume i: "i < n"
  have sc: "single_coord_within_run (wire_of F n i) k G (i mod G)"
    by (rule count_factoring_imp_single_coord[OF guard[OF i] factor[OF i]])
  define R where "R = G div g"
  have R0: "R > 0"
  proof (rule ccontr)
    assume "\<not> R > 0"
    hence "R = 0" by simp
    have GRg0: "G = G div g * g" using gdvd by simp
    hence "G = 0" using \<open>R = 0\<close> unfolding R_def by simp
    thus False using G0 by simp
  qed
  have GRg: "G = R * g" unfolding R_def using gdvd by simp
  from mod_g_to_mod_Rg[OF g0 R0, of i]
  obtain j where jR: "j < R" and jeq: "i mod (R * g) = i mod g + j * g" by blast
  have imodG: "i mod G = i mod g + j * g" using jeq GRg by simp
  have jRdiv: "j < G div g" using jR R_def by simp
  show "tuple_within_run_symmetric (wire_of F n i) k G g (i mod g)"
    by (rule single_coord_imp_tuple[OF sc[unfolded imodG] jRdiv])
qed

theorem phase_fold_preserves_tuple:
  assumes g0: "g > 0" and gdvd: "g dvd G" and G0: "G > 0"
      and sub: "set cs \<subseteq> set (phase_schedule g n)"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and guard: "\<And>i x. i < n \<Longrightarrow> length x \<noteq> n \<Longrightarrow> \<not> wire_of F n i x"
      and factor: "\<And>i x y. i < n \<Longrightarrow> length x = n \<Longrightarrow> length y = n \<Longrightarrow>
                    count_res G (i mod G) x = count_res G (i mod G) y \<Longrightarrow>
                    wire_of F n i x = wire_of F n i y"
  shows "\<forall>i < n. tuple_within_run_symmetric
           (wire_of (\<lambda>x. run_pass cs (F x)) n i) k G g (i mod g)"
proof -
  have base: "phase_tuple_ok F n k G g"
    by (rule count_factoring_state_phase_tuple_ok[OF guard factor g0 gdvd G0])
  from run_pass_preserves_phase_tuple[OF g0 sub Flen base]
  show ?thesis unfolding phase_tuple_ok_def by simp
qed

text \<open>THE R-KEYSTONE stands: any phase applied to a count-factoring
      base keeps every wire tuple-symmetric at its own merge-set —
      for ARBITRARY ratio R = G div g. The pair keystone is the R=2
      instance. Combined with entering_state_count_factoring (proved
      for general G), the base discharges for EVERY step of EVERY
      divisibility chain — the ratio now only parameterizes the CAP's
      degree (n+1)^R, not the invariant. Bounded adjacent ratio gives
      polynomial; the honest general theorem.\<close>

end