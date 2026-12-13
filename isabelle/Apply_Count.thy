theory Apply_Count
  imports Robdd_Level_Count
begin

text \<open>CLAIM 2 (the apply-count bridge), datatype core: the memoized apply recursion on two ROBDDs a, b visits a set
      of operand-pairs bounded by subtrees(a) x subtrees(b). This models bdd_verifier.py's _apply: it recurses by the
      MIN variable, stepping BOTH operands to their children when their var matches, HOLDING an operand fixed when its
      var is larger; the persistent cache means each distinct pair is expanded at most once. So the apply-work of one
      top-level apply(a,b) is <= size(a)*size(b) -- the classical O(|f|.|g|) bound (Bryant 1986).\<close>

fun robdd_var :: "robdd \<Rightarrow> nat" where
  "robdd_var (Leaf _) = 0"
| "robdd_var (Node v _ _) = v"

text \<open>apply_keys: the set of operand-pairs reachable by the co-recursion from (a,b). Terminals stop; otherwise step
      the operand(s) whose var equals the min. Modeled as an inductive set (mirrors the recursion structure).\<close>
inductive_set apply_keys :: "robdd \<Rightarrow> robdd \<Rightarrow> (robdd \<times> robdd) set"
  for a0 :: robdd and b0 :: robdd where
  base: "(a0, b0) \<in> apply_keys a0 b0"
| step_both_lo: "(Node va alo ahi, Node vb blo bhi) \<in> apply_keys a0 b0 \<Longrightarrow> va = vb
                   \<Longrightarrow> (alo, blo) \<in> apply_keys a0 b0"
| step_both_hi: "(Node va alo ahi, Node vb blo bhi) \<in> apply_keys a0 b0 \<Longrightarrow> va = vb
                   \<Longrightarrow> (ahi, bhi) \<in> apply_keys a0 b0"
| step_a_lo: "(Node va alo ahi, b) \<in> apply_keys a0 b0 \<Longrightarrow> va < robdd_var b \<or> (\<nexists>vb bl bh. b = Node vb bl bh)
                 \<Longrightarrow> (alo, b) \<in> apply_keys a0 b0"
| step_a_hi: "(Node va alo ahi, b) \<in> apply_keys a0 b0 \<Longrightarrow> va < robdd_var b \<or> (\<nexists>vb bl bh. b = Node vb bl bh)
                 \<Longrightarrow> (ahi, b) \<in> apply_keys a0 b0"
| step_b_lo: "(a, Node vb blo bhi) \<in> apply_keys a0 b0 \<Longrightarrow> vb < robdd_var a \<or> (\<nexists>va al ah. a = Node va al ah)
                 \<Longrightarrow> (a, blo) \<in> apply_keys a0 b0"
| step_b_hi: "(a, Node vb blo bhi) \<in> apply_keys a0 b0 \<Longrightarrow> vb < robdd_var a \<or> (\<nexists>va al ah. a = Node va al ah)
                 \<Longrightarrow> (a, bhi) \<in> apply_keys a0 b0"

text \<open>Datatype fact: the low/high child of a Node is a subtree of that Node.\<close>
lemma node_child_subtree:
  "lo \<in> subtrees (Node v lo hi)" "hi \<in> subtrees (Node v lo hi)"
  by (auto simp: subtrees_refl)

lemma subtree_child_lo: "Node v lo hi \<in> subtrees t \<Longrightarrow> lo \<in> subtrees t"
  using node_child_subtree(1) subtrees_trans by blast
lemma subtree_child_hi: "Node v lo hi \<in> subtrees t \<Longrightarrow> hi \<in> subtrees t"
  using node_child_subtree(2) subtrees_trans by blast

text \<open>THE KEY LEMMA: every reachable operand-pair is a (subtree of a0, subtree of b0). By induction on the reachability
      derivation -- each step moves to a CHILD (still a subtree) of one or both operands, or holds fixed.\<close>
lemma apply_keys_subset_subtrees:
  "(a, b) \<in> apply_keys a0 b0 \<Longrightarrow> a \<in> subtrees a0 \<and> b \<in> subtrees b0"
proof (induct rule: apply_keys.induct)
    case base
    show ?case by (simp add: subtrees_refl)
  next
    case (step_both_lo va alo ahi vb blo bhi)
    from step_both_lo(2) have "Node va alo ahi \<in> subtrees a0" "Node vb blo bhi \<in> subtrees b0" by auto
    hence "alo \<in> subtrees a0" "blo \<in> subtrees b0" using subtree_child_lo by blast+
    thus ?case by simp
  next
    case (step_both_hi va alo ahi vb blo bhi)
    from step_both_hi(2) have "Node va alo ahi \<in> subtrees a0" "Node vb blo bhi \<in> subtrees b0" by auto
    hence "ahi \<in> subtrees a0" "bhi \<in> subtrees b0" using subtree_child_hi by blast+
    thus ?case by simp
  next
    case (step_a_lo va alo ahi b)
    from step_a_lo(2) have A: "Node va alo ahi \<in> subtrees a0" and B: "b \<in> subtrees b0" by auto
    from A have "alo \<in> subtrees a0" using subtree_child_lo by blast
    thus ?case using B by simp
  next
    case (step_a_hi va alo ahi b)
    from step_a_hi(2) have A: "Node va alo ahi \<in> subtrees a0" and B: "b \<in> subtrees b0" by auto
    from A have "ahi \<in> subtrees a0" using subtree_child_hi by blast
    thus ?case using B by simp
  next
    case (step_b_lo a vb blo bhi)
    from step_b_lo(2) have A: "a \<in> subtrees a0" and B: "Node vb blo bhi \<in> subtrees b0" by auto
    from B have "blo \<in> subtrees b0" using subtree_child_lo by blast
    thus ?case using A by simp
  next
    case (step_b_hi a vb blo bhi)
    from step_b_hi(2) have A: "a \<in> subtrees a0" and B: "Node vb blo bhi \<in> subtrees b0" by auto
    from B have "bhi \<in> subtrees b0" using subtree_child_hi by blast
    thus ?case using A by simp
  qed

text \<open>THE APPLY-WORK BOUND (Bryant 1986, datatype form): the number of distinct operand-pairs the memoized apply
      recursion visits is \<le> size(a) * size(b), where size = card of subtrees (the ROBDD node count). This is the
      per-top-level-apply work bound; the persistent cache makes each pair cost O(1) amortized, so total apply-work for
      one apply(a,b) is O(|a|.|b|).\<close>
theorem apply_keys_card_le:
  "card (apply_keys a0 b0) \<le> card (subtrees a0) * card (subtrees b0)"
proof -
  have sub: "apply_keys a0 b0 \<subseteq> subtrees a0 \<times> subtrees b0"
    using apply_keys_subset_subtrees by auto
  have fin: "finite (subtrees a0 \<times> subtrees b0)" by (simp add: subtrees_finite)
  have "card (apply_keys a0 b0) \<le> card (subtrees a0 \<times> subtrees b0)"
    by (rule card_mono[OF fin sub])
  thus ?thesis by (simp add: card_cartesian_product)
qed

text \<open>CLAIM 2 part (A) + composition: the TOTAL apply-work over a run. The run is a list of top-level applies, each
      a pair of operand ROBDDs. If every operand appearing in the run has ROBDD size (subtree count) \<le> B, then the
      total apply-work is \<le> (length of the run) * B^2 -- polynomial when the run length and B are polynomial. This
      composes the per-apply bound (apply_keys_card_le) with a uniform operand-size bound B (supplied by Claim 1: the
      peak/mid-run BDD size bound).\<close>
theorem total_apply_work_le:
  fixes run :: "(robdd \<times> robdd) list" and B :: nat
  assumes sz: "\<And>a b. (a, b) \<in> set run \<Longrightarrow> card (subtrees a) \<le> B \<and> card (subtrees b) \<le> B"
  shows "(\<Sum>(a, b) \<leftarrow> run. card (apply_keys a b)) \<le> length run * (B * B)"
proof -
  have "(\<Sum>(a, b) \<leftarrow> run. card (apply_keys a b)) \<le> (\<Sum>(a, b) \<leftarrow> run. B * B)"
  proof (rule sum_list_mono, clarify)
    fix a b assume ab: "(a, b) \<in> set run"
    have "card (apply_keys a b) \<le> card (subtrees a) * card (subtrees b)" by (rule apply_keys_card_le)
    also have "\<dots> \<le> B * B" using sz[OF ab] by (intro mult_le_mono) auto
    finally show "card (apply_keys a b) \<le> B * B" .
  qed
  also have "(\<Sum>(a, b) \<leftarrow> run. B * B) = length run * (B * B)"
    by (induct run) auto
  finally show ?thesis .
qed

end
