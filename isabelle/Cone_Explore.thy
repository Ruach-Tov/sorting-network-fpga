theory Cone_Explore
  imports Main
begin

text \<open>EXPLORATORY (not goal-directed): a chain-free "threshold defect" of a boolean function -- a
      candidate cone-position independent of the chain. We prove small true facts to see what the
      object IS. Kept finiteness-free for a fast cold-HOL build.\<close>

definition count_true :: "bool list \<Rightarrow> nat" where
  "count_true xs = length (filter id xs)"

definition tdefect :: "nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> nat" where
  "tdefect n f = card {(x,y). length x = n \<and> length y = n \<and> count_true x = count_true y \<and> f x \<noteq> f y}"

definition count_determined :: "nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "count_determined n f = (\<forall>x y. length x = n \<longrightarrow> length y = n \<longrightarrow> count_true x = count_true y \<longrightarrow> f x = f y)"

text \<open>FACT 1: the defect is INVARIANT under negating f. Measuring disagreement does not care which
      value is "true" -- the defect is a property of the PARTITION f induces on each weight-class,
      not of the labels. Non-vacuous and finiteness-free.\<close>
lemma tdefect_neg_invariant:
  "tdefect n f = tdefect n (\<lambda>x. \<not> f x)"
proof -
  have "{(x,y). length x = n \<and> length y = n \<and> count_true x = count_true y \<and> f x \<noteq> f y}
      = {(x,y). length x = n \<and> length y = n \<and> count_true x = count_true y \<and> (\<not> f x) \<noteq> (\<not> f y)}"
    by auto
  thus ?thesis unfolding tdefect_def by simp
qed

text \<open>FACT 2: count_determined is preserved under negation -- if f is threshold-like, so is its
      complement. A sanity fact about the "zero-defect" class (thresholds are closed under negation).\<close>
lemma count_determined_neg:
  "count_determined n f \<Longrightarrow> count_determined n (\<lambda>x. \<not> f x)"
  unfolding count_determined_def by auto

text \<open>FACT 3: count_determined is preserved under composing f with any boolean map g of its output
      (const, id, not). The zero-defect class is closed under post-composition with a fixed g -- so
      "distance from threshold" is a property of the LEVEL-PARTITION, invariant under relabeling
      output. This is the structural content: tdefect measures the partition, not the values.\<close>
lemma count_determined_postcomp:
  "count_determined n f \<Longrightarrow> count_determined n (\<lambda>x. g (f x))"
proof (unfold count_determined_def, intro allI impI)
  fix x y
  assume "\<forall>x y. length x = n \<longrightarrow> length y = n \<longrightarrow> count_true x = count_true y \<longrightarrow> f x = f y"
     and "length x = n" and "length y = n" and "count_true x = count_true y"
  hence "f x = f y" by blast
  thus "g (f x) = g (f y)" by (rule arg_cong)
qed

text \<open>FACT 4: a count_determined function agrees on ALL equal-weight inputs, so it factors through
      count_true. The witness that "zero defect = depends only on the weight" is the defining property
      spelled out as a factorization.\<close>
lemma count_determined_factors:
  assumes "count_determined n f" and "length x = n" and "length y = n" and "count_true x = count_true y"
  shows "f x = f y"
  using assms unfolding count_determined_def by blast

end
