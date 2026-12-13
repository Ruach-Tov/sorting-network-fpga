theory Pair_Symmetric_Invariant
  imports Pair_Symmetric_Cap Gap_Network
begin

text \<open>F1: the pair-symmetric invariant for mid-phase states (Bocher).

      THE INVARIANT: during the phase with gap g (the phase AFTER the
      gap-2g phase completed), every wire is pair_within_run_symmetric
      for the two mod-2g classes {r, r+g} that its mod-g class merges.
      The simplex obstruction never materializes: no wire ever depends
      on more than TWO class counts (kill-shot 1 = the schedule fact
      below; probed 0 counterexamples n=8/12/16 before building).\<close>

subsection \<open>F1(1): the schedule never touches a third class\<close>

text \<open>A position in mod-g class r' sits in mod-2g class r' or r'+g.
      Both endpoints of every gap-g comparator therefore stay within
      the SAME two mod-2g classes — the structural fact that defeats
      staleness and carries the whole invariant.\<close>

lemma mod_g_to_mod_2g:
  fixes p g :: nat
  assumes g0: "g > 0"
  shows "p mod (2 * g) = p mod g \<or> p mod (2 * g) = p mod g + g"
proof -
  define m where "m = p mod (2 * g)"
  have m2g: "m < 2 * g" unfolding m_def using g0 by simp
  have mm: "m mod g = p mod g" unfolding m_def by (simp add: mod_mod_cancel)
  show ?thesis
  proof (cases "m < g")
    case True
    hence "m mod g = m" by simp
    hence "m = p mod g" using mm by simp
    thus ?thesis unfolding m_def[symmetric] by simp
  next
    case False
    hence gm: "g \<le> m" by simp
    have "m - g < g" using m2g gm by simp
    hence "(m - g) mod g = m - g" by simp
    moreover have "m mod g = (m - g) mod g"
      using gm by (simp add: le_mod_geq)
    ultimately have "m - g = p mod g" using mm by simp
    hence "m = p mod g + g" using gm by simp
    thus ?thesis unfolding m_def[symmetric] by simp
  qed
qed

lemma gap_phase_two_classes:
  assumes g0: "g > 0"
      and mem: "(a, b) \<in> set (class_pass n g r')"
  shows "(a mod (2*g) = r' mod g \<or> a mod (2*g) = r' mod g + g)
       \<and> (b mod (2*g) = r' mod g \<or> b mod (2*g) = r' mod g + g)"
proof -
  from mem obtain i j where ij: "(i, j) \<in> set (ins_sched_idx (length (class_positions n g r') - 1))"
      and ab: "a = class_positions n g r' ! i" "b = class_positions n g r' ! j"
    unfolding class_pass_def by auto
  from ins_sched_idx_shape[OF ij] have bnd: "i < length (class_positions n g r')"
                                            "j < length (class_positions n g r')"
    by auto
  have ma: "a mod g = r'" using ab(1) bnd(1) class_positions_mem by blast
  have mb: "b mod g = r'" using ab(2) bnd(2) class_positions_mem by blast
  have ra: "a mod (2*g) = a mod g \<or> a mod (2*g) = a mod g + g"
    by (rule mod_g_to_mod_2g[OF g0])
  have rb: "b mod (2*g) = b mod g \<or> b mod (2*g) = b mod g + g"
    by (rule mod_g_to_mod_2g[OF g0])
  \<comment> \<open>r' < g in well-formed schedules, so r' mod g = r'; but state it
      via a mod g = r' to avoid needing that hypothesis\<close>
  have rlt: "r' < g" using ma g0 by (metis mod_less_divisor)
  have rg: "r' mod g = a mod g" using ma rlt by simp
  show ?thesis using ra rb ma mb rg by simp
qed


subsection \<open>F1(2): single-coordinate symmetry, and it implies any-pair symmetry\<close>

text \<open>A wire whose cofactors factor through ONE class count is
      pair-symmetric for every pair containing that class — the base
      form that phase completion delivers (sorted classes = rank
      thresholds of the class count).\<close>

definition single_coord_within_run :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "single_coord_within_run wire k G r \<longleftrightarrow>
     (\<forall>p p'. length p = k \<longrightarrow> length p' = k \<longrightarrow>
        count_res G r p = count_res G r p' \<longrightarrow>
        (\<lambda>w. wire (p @ w)) = (\<lambda>w. wire (p' @ w)))"

lemma single_coord_imp_pair:
  assumes "single_coord_within_run wire k G r"
  shows "pair_within_run_symmetric wire k G r r2"
  using assms unfolding single_coord_within_run_def pair_within_run_symmetric_def
  by blast

lemma single_coord_imp_pair2:
  assumes "single_coord_within_run wire k G r2"
  shows "pair_within_run_symmetric wire k G r r2"
  using assms unfolding single_coord_within_run_def pair_within_run_symmetric_def
  by blast


subsection \<open>F1(4): the binop closure for pair symmetry (the agnostic pattern)\<close>

lemma pair_within_run_symmetric_binop:
  assumes w1: "pair_within_run_symmetric wire1 k G r r2"
      and w2: "pair_within_run_symmetric wire2 k G r r2"
  shows "pair_within_run_symmetric (\<lambda>x. F (wire1 x) (wire2 x)) k G r r2"
  unfolding pair_within_run_symmetric_def
proof (intro allI impI)
  fix p p' :: "bool list"
  assume lp: "length p = k" and lp': "length p' = k"
     and cr: "count_res G r p = count_res G r p'"
     and cr2: "count_res G r2 p = count_res G r2 p'"
  have c1: "(\<lambda>w. wire1 (p @ w)) = (\<lambda>w. wire1 (p' @ w))"
    using w1 lp lp' cr cr2 unfolding pair_within_run_symmetric_def by blast
  have c2: "(\<lambda>w. wire2 (p @ w)) = (\<lambda>w. wire2 (p' @ w))"
    using w2 lp lp' cr cr2 unfolding pair_within_run_symmetric_def by blast
  show "(\<lambda>w. F (wire1 (p @ w)) (wire2 (p @ w))) = (\<lambda>w. F (wire1 (p' @ w)) (wire2 (p' @ w)))"
  proof (rule ext)
    fix w
    have "wire1 (p @ w) = wire1 (p' @ w)" using c1 by (metis (mono_tags))
    moreover have "wire2 (p @ w) = wire2 (p' @ w)" using c2 by (metis (mono_tags))
    ultimately show "F (wire1 (p @ w)) (wire2 (p @ w)) = F (wire1 (p' @ w)) (wire2 (p' @ w))" by simp
  qed
qed

lemma pair_sym_and:
  "pair_within_run_symmetric w1 k G r r2 \<Longrightarrow> pair_within_run_symmetric w2 k G r r2
    \<Longrightarrow> pair_within_run_symmetric (\<lambda>x. w1 x \<and> w2 x) k G r r2"
  by (rule pair_within_run_symmetric_binop)

lemma pair_sym_or:
  "pair_within_run_symmetric w1 k G r r2 \<Longrightarrow> pair_within_run_symmetric w2 k G r r2
    \<Longrightarrow> pair_within_run_symmetric (\<lambda>x. w1 x \<or> w2 x) k G r r2"
  by (rule pair_within_run_symmetric_binop)


subsection \<open>F1(4b): cas1 state preservation for pair symmetry\<close>

text \<open>One comparator preserves the per-wire pair assignment PROVIDED
      its two endpoints carry the SAME pair — which gap_phase_two_classes
      guarantees for every comparator of a class_pass (both endpoints in
      the merge-pair {r', r'+g} of the class being passed). Wires other
      than a, b keep their functions verbatim, hence their own pairs.\<close>

lemma cas1_state_preserves_pair:
  assumes ab: "a < n" "b < n" "a \<noteq> b"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and syma: "pair_within_run_symmetric (wire_of F n a) k G r r2"
      and symb: "pair_within_run_symmetric (wire_of F n b) k G r r2"
      and symi: "pair_within_run_symmetric (wire_of F n i) k G ri ri2"
      and iab: "i = a \<or> i = b \<Longrightarrow> ri = r \<and> ri2 = r2"
  shows "pair_within_run_symmetric (wire_of (\<lambda>x. cas1 a b (F x)) n i) k G ri ri2"
proof -
  have decomp: "wire_of (\<lambda>x. cas1 a b (F x)) n i =
          (if i = a then (\<lambda>x. wire_of F n a x \<and> wire_of F n b x)
           else if i = b then (\<lambda>x. wire_of F n a x \<or> wire_of F n b x)
           else wire_of F n i)"
    by (rule wire_of_cas1_comp[OF ab Flen])
  show ?thesis
  proof (cases "i = a")
    case True
    have rr: "ri = r \<and> ri2 = r2" using iab True by simp
    have "pair_within_run_symmetric (\<lambda>x. wire_of F n a x \<and> wire_of F n b x) k G r r2"
      by (rule pair_sym_and[OF syma symb])
    thus ?thesis using decomp True rr by simp
  next
    case notA: False
    show ?thesis
    proof (cases "i = b")
      case True
      have rr: "ri = r \<and> ri2 = r2" using iab True by simp
      have "pair_within_run_symmetric (\<lambda>x. wire_of F n a x \<or> wire_of F n b x) k G r r2"
        by (rule pair_sym_or[OF syma symb])
      thus ?thesis using decomp True notA rr by simp
    next
      case False
      thus ?thesis using decomp notA symi by simp
    qed
  qed
qed


subsection \<open>F1(3a): count-factoring wires are single-coordinate\<close>

text \<open>A guarded wire whose value depends only on its class count (over
      full length-n inputs) has single-coordinate cofactors: equal
      prefix class counts extend to equal full-input class counts
      (count_res_append_eq), hence equal values on every suffix.\<close>

lemma count_factoring_imp_single_coord:
  assumes guard: "\<And>x. length x \<noteq> n \<Longrightarrow> \<not> wire x"
      and factor: "\<And>x y. length x = n \<Longrightarrow> length y = n \<Longrightarrow>
                    count_res G r x = count_res G r y \<Longrightarrow> wire x = wire y"
  shows "single_coord_within_run wire k G r"
  unfolding single_coord_within_run_def
proof (intro allI impI)
  fix p p' :: "bool list"
  assume lp: "length p = k" and lp': "length p' = k"
     and cr: "count_res G r p = count_res G r p'"
  show "(\<lambda>w. wire (p @ w)) = (\<lambda>w. wire (p' @ w))"
  proof (rule ext)
    fix w :: "bool list"
    show "wire (p @ w) = wire (p' @ w)"
    proof (cases "length (p @ w) = n")
      case True
      have l2: "length (p' @ w) = n" using True lp lp' by simp
      have ceq: "count_res G r (p @ w) = count_res G r (p' @ w)"
        by (rule count_res_append_eq[OF _ cr]) (simp add: lp lp')
      show ?thesis by (rule factor[OF True l2 ceq])
    next
      case False
      have l2: "length (p' @ w) \<noteq> n" using False lp lp' by simp
      show ?thesis using guard[OF False] guard[OF l2] by simp
    qed
  qed
qed


subsection \<open>F1(5): the phase fold — pair symmetry through a whole gap-g phase\<close>

lemma class_pass_distinct_endpoints:
  assumes "(a, b) \<in> set (class_pass n g r)"
  shows "a \<noteq> b"
proof -
  from assms obtain c d where cd: "(c,d) \<in> set (ins_sched_idx (length (class_positions n g r) - 1))"
      and ab: "a = class_positions n g r ! c" "b = class_positions n g r ! d"
    unfolding class_pass_def by auto
  have "c \<noteq> d" using cd unfolding ins_sched_idx_def by auto
  have bnd: "c \<le> length (class_positions n g r) - 1 \<and> d \<le> length (class_positions n g r) - 1"
    using ins_sched_idx_bound[OF cd] by simp
  have ne: "length (class_positions n g r) > 0" using cd unfolding ins_sched_idx_def
    by (cases "length (class_positions n g r) - 1") auto
  hence cd_lt: "c < length (class_positions n g r) \<and> d < length (class_positions n g r)"
    using bnd by linarith
  have "distinct (class_positions n g r)" unfolding class_positions_def by simp
  thus "a \<noteq> b" using ab cd_lt \<open>c \<noteq> d\<close> nth_eq_iff_index_eq by metis
qed

lemma phase_schedule_class_pair:
  assumes g0: "g > 0"
      and mem: "(a, b) \<in> set (phase_schedule g n)"
  shows "a mod g = b mod g \<and> a < n \<and> b < n \<and> a \<noteq> b"
proof -
  from mem obtain r where r: "r < g" and rmem: "(a, b) \<in> set (class_pass n g r)"
    unfolding phase_schedule_def by auto
  from class_pass_within[OF rmem] class_pass_distinct_endpoints[OF rmem]
  show ?thesis by simp
qed

text \<open>THE FOLD INVARIANT: every wire i is pair-symmetric at ITS OWN
      g-class pair (i mod g, i mod g + g) in modulus G = 2g. Untouched
      single-coordinate wires satisfy this via mod_g_to_mod_2g +
      single_coord_imp_pair; touched wires stay in it because every
      comparator's endpoints share a g-class hence the SAME pair.
      LOOSEST HYPOTHESIS (Heath's directive): only the base state's
      per-wire single-coordinate form at modulus 2g — i.e. the PHASE
      RATIO condition G = 2g appears only through the base; the fold
      itself is ratio-agnostic given the base.\<close>

definition phase_pair_ok :: "(bool list \<Rightarrow> bool list) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "phase_pair_ok F n k g \<longleftrightarrow>
     (\<forall>i < n. pair_within_run_symmetric (wire_of F n i) k (2*g) (i mod g) (i mod g + g))"

lemma run_pass_preserves_phase_pair:
  assumes g0: "g > 0"
      and sub: "set cs \<subseteq> set (phase_schedule g n)"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and base: "phase_pair_ok F n k g"
  shows "phase_pair_ok (\<lambda>x. run_pass cs (F x)) n k g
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
  \<comment> \<open>one comparator step: apply cas1_state_preserves_pair at every wire\<close>
  have step_ok: "phase_pair_ok (\<lambda>x. cas1 a b (F x)) n k g"
    unfolding phase_pair_ok_def
  proof (intro allI impI)
    fix i assume i: "i < n"
    have syma: "pair_within_run_symmetric (wire_of F n a) k (2*g) (a mod g) (a mod g + g)"
      using Cons.prems(2) an unfolding phase_pair_ok_def by blast
    have symb: "pair_within_run_symmetric (wire_of F n b) k (2*g) (a mod g) (a mod g + g)"
      using Cons.prems(2) bn abm unfolding phase_pair_ok_def by metis
    have symi: "pair_within_run_symmetric (wire_of F n i) k (2*g) (i mod g) (i mod g + g)"
      using Cons.prems(2) i unfolding phase_pair_ok_def by blast
    show "pair_within_run_symmetric (wire_of (\<lambda>x. cas1 a b (F x)) n i) k (2*g) (i mod g) (i mod g + g)"
    proof (rule cas1_state_preserves_pair[OF an bn ab Cons.prems(3) syma symb symi])
      assume "i = a \<or> i = b"
      thus "i mod g = a mod g \<and> i mod g + g = a mod g + g" using abm by auto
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


subsection \<open>F1(3b): the base — count-factoring states are phase_pair_ok\<close>

text \<open>LOOSEST base (Heath's directive): phase_pair_ok needs only that
      each wire factors through ONE mod-2g class count of the input.
      The concrete discharge for the actual network (completion
      sortedness + popcount preservation through earlier phases) cites
      this; but the fold's hypothesis is exactly this factoring — no
      chain structure, no ratio condition beyond the base's modulus.\<close>

lemma count_factoring_state_phase_pair_ok:
  assumes guard: "\<And>i x. i < n \<Longrightarrow> length x \<noteq> n \<Longrightarrow> \<not> wire_of F n i x"
      and factor: "\<And>i x y. i < n \<Longrightarrow> length x = n \<Longrightarrow> length y = n \<Longrightarrow>
                    count_res (2*g) (i mod (2*g)) x = count_res (2*g) (i mod (2*g)) y \<Longrightarrow>
                    wire_of F n i x = wire_of F n i y"
      and g0: "g > 0"
  shows "phase_pair_ok F n k g"
  unfolding phase_pair_ok_def
proof (intro allI impI)
  fix i assume i: "i < n"
  have sc: "single_coord_within_run (wire_of F n i) k (2*g) (i mod (2*g))"
    by (rule count_factoring_imp_single_coord[OF guard[OF i] factor[OF i]])
  \<comment> \<open>i's mod-2g class is i mod g or i mod g + g (mod_g_to_mod_2g);
      either way single-coord implies the pair at (i mod g, i mod g + g)\<close>
  from mod_g_to_mod_2g[OF g0, of i]
  show "pair_within_run_symmetric (wire_of F n i) k (2*g) (i mod g) (i mod g + g)"
  proof
    assume "i mod (2*g) = i mod g"
    thus ?thesis using single_coord_imp_pair[OF sc[unfolded \<open>i mod (2*g) = i mod g\<close>]] by simp
  next
    assume eq: "i mod (2*g) = i mod g + g"
    thus ?thesis using single_coord_imp_pair2[OF sc[unfolded eq]] by simp
  qed
qed

text \<open>THE KEYSTONE, conditionally at its loosest (Heath's directive):
      a gap-g phase applied to ANY count-factoring base state keeps
      every wire pair-symmetric at its own g-class pair. The base
      hypothesis is the weakest we know to suffice: per-wire factoring
      through one mod-2g count. For the ACTUAL network the base is
      discharged by completion sortedness (sorted_position_is_threshold
      + count_res_eq_class_count) + popcount preservation through the
      prior phases — that discharge is the remaining (separate) lemma;
      THIS theorem is the fold at maximum looseness.\<close>

theorem phase_fold_preserves_pair:
  assumes g0: "g > 0"
      and sub: "set cs \<subseteq> set (phase_schedule g n)"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and guard: "\<And>i x. i < n \<Longrightarrow> length x \<noteq> n \<Longrightarrow> \<not> wire_of F n i x"
      and factor: "\<And>i x y. i < n \<Longrightarrow> length x = n \<Longrightarrow> length y = n \<Longrightarrow>
                    count_res (2*g) (i mod (2*g)) x = count_res (2*g) (i mod (2*g)) y \<Longrightarrow>
                    wire_of F n i x = wire_of F n i y"
  shows "\<forall>i < n. pair_within_run_symmetric
           (wire_of (\<lambda>x. run_pass cs (F x)) n i) k (2*g) (i mod g) (i mod g + g)"
proof -
  have base: "phase_pair_ok F n k g"
    by (rule count_factoring_state_phase_pair_ok[OF guard factor g0])
  from run_pass_preserves_phase_pair[OF g0 sub Flen base]
  show ?thesis unfolding phase_pair_ok_def by simp
qed

end