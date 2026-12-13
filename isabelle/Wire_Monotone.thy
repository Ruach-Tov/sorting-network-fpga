theory Wire_Monotone
  imports Main
begin

text \<open>Every wire of a comparator network is a MONOTONE boolean function of the input, proved by
      induction on the comparator list. Monotonicity is the foundation the width bound rests on --
      it is what confines the cofactors.

      Model: a boolean vector is a bool list. A comparator CAS(a,b) puts the min at a, max at b.
      A network is a list of comparators; crun folds them.\<close>

definition vle :: "bool list \<Rightarrow> bool list \<Rightarrow> bool" (infix "\<preceq>" 50) where
  "vle x y = (length x = length y \<and> (\<forall>i < length x. x ! i \<longrightarrow> y ! i))"

text \<open>A single comparator on positions a,b (a\<noteq>b): min(x_a,x_b) to a, max to b. For booleans:
      new_a = x_a \<and> x_b, new_b = x_a \<or> x_b.\<close>
definition cas :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list" where
  "cas a b x = (let va = x!a \<and> x!b; vb = x!a \<or> x!b in x[a := va, b := vb])"

text \<open>A single comparator is monotone (order-preserving on the vle order).\<close>
lemma cas_monotone:
  assumes "x \<preceq> y" and "a < length x" and "b < length x" and "a \<noteq> b"
  shows "cas a b x \<preceq> cas a b y"
proof -
  from assms(1) have len: "length x = length y" and pt: "\<forall>i<length x. x!i \<longrightarrow> y!i"
    unfolding vle_def by auto
  have "length (cas a b x) = length (cas a b y)" using len unfolding cas_def by (simp add: Let_def)
  moreover have "\<forall>i < length (cas a b x). (cas a b x)!i \<longrightarrow> (cas a b y)!i"
  proof (intro allI impI)
    fix i assume ilt: "i < length (cas a b x)" and hi: "(cas a b x)!i"
    have lenx: "length (cas a b x) = length x" unfolding cas_def by (simp add: Let_def)
    from ilt lenx have iltx: "i < length x" by simp
    show "(cas a b y)!i"
    proof (cases "i = a")
      case True
      \<comment> \<open>at a: value is x!a \<and> x!b; monotone since both components monotone\<close>
      have "(cas a b x)!a = (x!a \<and> x!b)" using assms unfolding cas_def by (simp add: Let_def)
      moreover have "(cas a b y)!a = (y!a \<and> y!b)" using assms len unfolding cas_def by (simp add: Let_def)
      moreover have "x!a \<longrightarrow> y!a" using pt assms(2) by blast
      moreover have "x!b \<longrightarrow> y!b" using pt assms(3) by blast
      ultimately show ?thesis using True hi by auto
    next
      case False
      show ?thesis
      proof (cases "i = b")
        case True
        have "(cas a b x)!b = (x!a \<or> x!b)" using assms unfolding cas_def by (simp add: Let_def)
        moreover have "(cas a b y)!b = (y!a \<or> y!b)" using assms len unfolding cas_def by (simp add: Let_def)
        moreover have "x!a \<longrightarrow> y!a" using pt assms(2) by blast
        moreover have "x!b \<longrightarrow> y!b" using pt assms(3) by blast
        ultimately show ?thesis using True hi by auto
      next
        case False'': False
        \<comment> \<open>off a,b: unchanged, so monotone by the hypothesis\<close>
        have "(cas a b x)!i = x!i" using False False'' unfolding cas_def by (simp add: Let_def)
        moreover have "(cas a b y)!i = y!i" using False False'' len unfolding cas_def by (simp add: Let_def)
        moreover have "x!i \<longrightarrow> y!i" using pt iltx by blast
        ultimately show ?thesis using hi by simp
      qed
    qed
  qed
  ultimately show ?thesis unfolding vle_def by blast
qed

text \<open>Running a network preserves length (needed so the fold stays well-typed on the order).\<close>
fun netrun :: "(nat \<times> nat) list \<Rightarrow> bool list \<Rightarrow> bool list" where
  "netrun [] x = x"
| "netrun ((a,b) # cs) x = netrun cs (cas a b x)"

lemma netrun_length: "length (netrun cs x) = length x"
  by (induction cs arbitrary: x) (auto simp: cas_def Let_def split: prod.splits)

text \<open>Running any well-formed network is MONOTONE on the vle order.
      "Well-formed" = every comparator's indices are in range and distinct.\<close>
definition wf_net :: "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> bool" where
  "wf_net n cs = (\<forall>(a,b) \<in> set cs. a < n \<and> b < n \<and> a \<noteq> b)"

theorem netrun_monotone:
  assumes "wf_net (length x) cs" and "x \<preceq> y"
  shows "netrun cs x \<preceq> netrun cs y"
  using assms
proof (induction cs arbitrary: x y)
  case Nil
  thus ?case by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a,b)" by (cases c)
  from Cons.prems(1) c have wf1: "a < length x" "b < length x" "a \<noteq> b"
    unfolding wf_net_def by auto
  from Cons.prems(2) have len: "length x = length y" unfolding vle_def by simp
  have step: "cas a b x \<preceq> cas a b y"
    by (rule cas_monotone[OF Cons.prems(2) wf1])
  have wf2: "wf_net (length (cas a b x)) cs"
    using Cons.prems(1) c unfolding wf_net_def cas_def by (auto simp: Let_def)
  have "netrun cs (cas a b x) \<preceq> netrun cs (cas a b y)"
    by (rule Cons.IH[OF wf2 step])
  thus ?case using c by simp
qed

text \<open>Consequently each WIRE (coordinate j of the run) is a monotone boolean function of the input.\<close>
corollary wire_monotone:
  assumes "wf_net (length x) cs" and "wf_net (length y) cs"
      and "x \<preceq> y" and "j < length x"
  shows "netrun cs x ! j \<longrightarrow> netrun cs y ! j"
proof -
  have "netrun cs x \<preceq> netrun cs y" by (rule netrun_monotone[OF assms(1) assms(3)])
  moreover have "j < length (netrun cs x)" using assms(4) by (simp add: netrun_length)
  ultimately show ?thesis unfolding vle_def by blast
qed

end
