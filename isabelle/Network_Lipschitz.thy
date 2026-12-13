theory Network_Lipschitz
  imports Support_Lemmas
begin

text \<open>(B) The whole comparator network is 1-Lipschitz in Hamming distance, by folding the single-
      comparator atom cas1_1lipschitz over the comparator list. This is the network induction that
      cas1_1lipschitz was the base atom for -- a clean fold, the metric analogue of netrun_monotone.\<close>

subsection \<open>Running a comparator network (a list of index pairs) via cas1\<close>

primrec netrun1 :: "(nat \<times> nat) list \<Rightarrow> bool list \<Rightarrow> bool list" where
  "netrun1 [] x = x"
| "netrun1 (c # cs) x = netrun1 cs (cas1 (fst c) (snd c) x)"

lemma netrun1_length: "length (netrun1 cs x) = length x"
  by (induct cs arbitrary: x) (simp_all add: cas1_length)

text \<open>Well-formedness: every comparator's indices are valid distinct positions.\<close>

definition wf_comps :: "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> bool" where
  "wf_comps n cs = (\<forall>c \<in> set cs. fst c < n \<and> snd c < n \<and> fst c \<noteq> snd c)"

lemma wf_comps_Cons:
  "wf_comps n (c # cs) \<Longrightarrow> fst c < n \<and> snd c < n \<and> fst c \<noteq> snd c \<and> wf_comps n cs"
  by (simp add: wf_comps_def)

subsection \<open>(B) The network is 1-Lipschitz -- the fold\<close>

theorem netrun1_1lipschitz:
  assumes "length x = length y" and "wf_comps (length x) cs"
  shows "hdist (netrun1 cs x) (netrun1 cs y) \<le> hdist x y"
  using assms
proof (induction cs arbitrary: x y)
  case Nil
  thus ?case by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a, b)" by (cases c)
  from Cons.prems(2) c have wf1: "a < length x" "b < length x" "a \<noteq> b"
    by (auto simp: wf_comps_def)
  \<comment> \<open>one comparator step is non-expansive (the atom)\<close>
  have step: "hdist (cas1 a b x) (cas1 a b y) \<le> hdist x y"
    by (rule cas1_1lipschitz[OF Cons.prems(1) wf1])
  \<comment> \<open>the cas1 step preserves length and well-formedness for the rest\<close>
  have lenx: "length (cas1 a b x) = length x" by (rule cas1_length)
  have leny: "length (cas1 a b y) = length y" by (rule cas1_length)
  have lxy: "length (cas1 a b x) = length (cas1 a b y)"
    using lenx leny Cons.prems(1) by simp
  have wf2: "wf_comps (length (cas1 a b x)) cs"
    using Cons.prems(2) c lenx by (simp add: wf_comps_def)
  \<comment> \<open>induction hypothesis on the rest of the network\<close>
  have "hdist (netrun1 cs (cas1 a b x)) (netrun1 cs (cas1 a b y))
          \<le> hdist (cas1 a b x) (cas1 a b y)"
    by (rule Cons.IH[OF lxy wf2])
  also have "\<dots> \<le> hdist x y" by (rule step)
  finally show ?case using c by simp
qed

subsection \<open>Network monotonicity: cas1 and netrun1 are monotone in the input (the structural fact)\<close>

text \<open>A comparator network is MONOTONE: a pointwise-larger input yields a pointwise-larger output at every
      wire. This is the structural property that discharges the "f monotone in the runs" premise of the grid
      bound (Grid_Image): a wire, as a function of its inputs, is monotone, so its cofactor is monotone in the
      run-popcounts. cas1 is monotone because min (\<and>) and max (\<or>) are monotone; netrun1 composes monotone
      steps. Pointwise order on equal-length bool lists via list_all2 (\<le>).\<close>

definition plist_le :: "bool list \<Rightarrow> bool list \<Rightarrow> bool" (infix "\<preceq>" 50) where
  "plist_le xs ys = (length xs = length ys \<and> (\<forall>i < length xs. xs ! i \<longrightarrow> ys ! i))"

text \<open>(cas1 monotone) a single comparator preserves the pointwise order. At positions other than a,b the
      value is unchanged (cas1_other); at a it becomes x!a \<and> x!b (monotone in both); at b it becomes
      x!a \<or> x!b (monotone in both). So x \<preceq> y \<Longrightarrow> cas1 a b x \<preceq> cas1 a b y.\<close>

lemma cas1_mono:
  assumes "x \<preceq> y" and "a < length x" and "b < length x" and "a \<noteq> b"
  shows "cas1 a b x \<preceq> cas1 a b y"
proof -
  have leneq: "length x = length y" and pw: "\<forall>i < length x. x ! i \<longrightarrow> y ! i"
    using assms(1) unfolding plist_le_def by auto
  have lx: "length (cas1 a b x) = length x" by (rule cas1_length)
  have ly: "length (cas1 a b y) = length y" by (rule cas1_length)
  have "\<And>i. i < length x \<Longrightarrow> (cas1 a b x) ! i \<longrightarrow> (cas1 a b y) ! i"
  proof -
    fix i assume i: "i < length x"
    show "(cas1 a b x) ! i \<longrightarrow> (cas1 a b y) ! i"
    proof (cases "i = a")
      case True
      have "(cas1 a b x) ! a = (x ! a \<and> x ! b)"
        using assms(2,4) by (rule cas1_at_a)
      moreover have "(cas1 a b y) ! a = (y ! a \<and> y ! b)"
        using assms(2,4) leneq by (simp add: cas1_at_a)
      moreover have "x ! a \<longrightarrow> y ! a" and "x ! b \<longrightarrow> y ! b"
        using pw assms(2,3) by auto
      ultimately show ?thesis using True by auto
    next
      case False
      show ?thesis
      proof (cases "i = b")
        case True
        have "(cas1 a b x) ! b = (x ! a \<or> x ! b)"
          using assms(3) by (rule cas1_at_b)
        moreover have "(cas1 a b y) ! b = (y ! a \<or> y ! b)"
          using assms(3) leneq by (simp add: cas1_at_b)
        moreover have "x ! a \<longrightarrow> y ! a" and "x ! b \<longrightarrow> y ! b"
          using pw assms(2,3) by auto
        ultimately show ?thesis using True by auto
      next
        case False' : False
        have "(cas1 a b x) ! i = x ! i" using \<open>i \<noteq> a\<close> False' by (rule cas1_other)
        moreover have "(cas1 a b y) ! i = y ! i" using \<open>i \<noteq> a\<close> False' by (rule cas1_other)
        moreover have "x ! i \<longrightarrow> y ! i" using pw i by simp
        ultimately show ?thesis by simp
      qed
    qed
  qed
  thus ?thesis using lx ly leneq by (simp add: plist_le_def)
qed

text \<open>(netrun1 monotone) the whole network preserves the pointwise order, by induction on the comparator
      list: each cas1 step is monotone (cas1_mono, using well-formedness for the index bounds) and preserves
      length and well-formedness for the rest.\<close>

theorem netrun1_mono:
  assumes "wf_comps (length x) cs" and "x \<preceq> y"
  shows "netrun1 cs x \<preceq> netrun1 cs y"
  using assms
proof (induct cs arbitrary: x y)
  case Nil
  thus ?case by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a,b)" by (cases c)
  have leneq: "length x = length y" using Cons.prems(2) unfolding plist_le_def by simp
  have wf1: "a < length x \<and> b < length x \<and> a \<noteq> b"
    using Cons.prems(1) c unfolding wf_comps_def by simp
  have step: "cas1 a b x \<preceq> cas1 a b y"
    using cas1_mono[OF Cons.prems(2)] wf1 by blast
  have lenc: "length (cas1 a b x) = length x" by (rule cas1_length)
  have wf2: "wf_comps (length (cas1 a b x)) cs"
    using Cons.prems(1) c lenc unfolding wf_comps_def by simp
  have "netrun1 cs (cas1 a b x) \<preceq> netrun1 cs (cas1 a b y)"
    by (rule Cons.hyps[OF wf2 step])
  thus ?case using c by simp
qed

text \<open>(wire monotone) each output wire is monotone in the input: if x \<preceq> y then netrun1 cs x ! j implies
      netrun1 cs y ! j. This is the f-monotonicity premise for a real comparator-network wire -- the structural
      property that discharges the grid bound's assumption. So "the wire function is monotone in its inputs" is
      DERIVED from the comparator-network definition (cas1 monotone => netrun1 monotone => each wire monotone),
      not assumed. No measurement.\<close>

corollary netrun1_wire_mono:
  assumes "wf_comps (length x) cs" and "x \<preceq> y" and "j < length x"
  shows "netrun1 cs x ! j \<longrightarrow> netrun1 cs y ! j"
proof -
  have "netrun1 cs x \<preceq> netrun1 cs y" by (rule netrun1_mono[OF assms(1,2)])
  moreover have "j < length (netrun1 cs x)"
    using assms(3) by (simp add: netrun1_length)
  ultimately show ?thesis unfolding plist_le_def by simp
qed

end
