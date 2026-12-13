theory Retraction_Law
  imports Cut_Width Network_Lipschitz
begin

text \<open>Bocher's composition law (forward direction, the clean half): if a state y is fixed by EVERY
      comparator in a network (i.e. y lies in the fixed-point set U_c of each comparator c -- equivalently
      y is in the intersection of all the twisted-up-set regions), then running the whole network fixes y.
      Hence the network is the identity on the intersection of the comparators' fixed-point sets, which is
      a retraction onto (a subset of) that intersection. This is the wire-scale seed: composing pair-
      retractions gives a retraction onto the INTERSECTION of their regions -- and the revisiting of pairs
      is what makes the image land inside every U_c. Empirically the biconditional (retraction <=> Im in
      cap U_c) holds at n=4,5,6 including non-adjacent comparators; this file proves the forward direction.\<close>

text \<open>y is fixed by the comparator c = (a,b) exactly when it is ordered at (a,b) (cas1_fixes_ordered).
      If y is ordered at every comparator in cs, netrun1 cs leaves y unchanged -- by induction on cs, each
      step fixes y and passes the same y to the rest.\<close>

lemma netrun1_fixes_all_ordered:
  assumes "\<And>c. c \<in> set cs \<Longrightarrow> fst c < length y \<and> snd c < length y \<and> fst c \<noteq> snd c"
      and "\<And>c. c \<in> set cs \<Longrightarrow> (y ! fst c \<longrightarrow> y ! snd c)"
  shows "netrun1 cs y = y"
  using assms
proof (induct cs)
  case Nil
  show ?case by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a, b)" by (cases c)
  have wf: "a < length y" "b < length y" "a \<noteq> b"
    using Cons.prems(1)[of c] c by auto
  have ord: "y ! a \<longrightarrow> y ! b"
    using Cons.prems(2)[of c] c by simp
  have "cas1 a b y = y" by (rule cas1_fixes_ordered[OF wf ord])
  hence "netrun1 (c # cs) y = netrun1 cs y" by (simp add: c)
  also have "\<dots> = y"
    by (rule Cons.hyps) (use Cons.prems in auto)
  finally show ?case .
qed

text \<open>Consequence: the network is the identity on the set of states ordered at every comparator (the
      intersection of the fixed-point regions). This is the forward direction of Bocher's law: such states
      are all fixed, so the network restricted to them is the identity -- a retraction onto (a superset-
      subset of) the intersection. The backward direction (retraction => image in the intersection) carries
      the "monotone network cannot undo a fix" content and is flagged as the harder half.\<close>

definition ordered_all :: "(nat \<times> nat) list \<Rightarrow> bool list \<Rightarrow> bool" where
  "ordered_all cs y = (\<forall>c \<in> set cs. y ! fst c \<longrightarrow> y ! snd c)"

theorem netrun1_identity_on_intersection:
  assumes "\<And>c. c \<in> set cs \<Longrightarrow> fst c < length y \<and> snd c < length y \<and> fst c \<noteq> snd c"
      and "ordered_all cs y"
  shows "netrun1 cs y = y"
  using assms netrun1_fixes_all_ordered by (simp add: ordered_all_def)

end
