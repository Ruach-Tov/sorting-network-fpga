theory Weight_Statistic
  imports Main
begin

text \<open>The weight statistic (count_true) of monotone wire functions and its cofactor structure.
      We work with boolean functions on bool lists. The weight statistic is count_true. We prove the
      clean, general facts the E-transform depends on: (M1) count_true is additive over @; (M2) any
      monotone f has cofactors monotone in the prefix; (M4) f is "count-determined" (threshold-like)
      iff its cofactor depends on the prefix only through count_true.\<close>

definition count_true :: "bool list \<Rightarrow> nat" where
  "count_true xs = length (filter id xs)"

text \<open>M1 -- THE WEIGHT STATISTIC IS ADDITIVE OVER CONCATENATION. This is the algebraic root of the
      restriction law (cofactor_general_prefix rests exactly on this). It is a fact about count_true
      alone, independent of any f -- count_true is a MONOID HOMOMORPHISM (list, @) -> (nat, +).\<close>
lemma count_true_additive:
  "count_true (p @ w) = count_true p + count_true w"
  unfolding count_true_def by simp

text \<open>The cofactor of f after fixing prefix p: a function of the residual w.\<close>
definition cof :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool list \<Rightarrow> (bool list \<Rightarrow> bool)" where
  "cof f p = (\<lambda>w. f (p @ w))"

text \<open>The prefix order: p \<le> q coordinatewise (same length).\<close>
definition ple :: "bool list \<Rightarrow> bool list \<Rightarrow> bool" (infix "\<sqsubseteq>" 50) where
  "ple p q = (length p = length q \<and> (\<forall>i < length p. p ! i \<longrightarrow> q ! i))"

text \<open>Monotone on bool lists (of a fixed relevant length): x \<le> y pointwise implies f x \<le> f y.\<close>
definition bmono :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "bmono f = (\<forall>x y. length x = length y \<longrightarrow> (\<forall>i<length x. x!i \<longrightarrow> y!i) \<longrightarrow> f x \<longrightarrow> f y)"

text \<open>M2 -- FOR A MONOTONE f, THE COFACTOR IS MONOTONE IN THE PREFIX. If p \<sqsubseteq> q then cof f p
      implies cof f q pointwise on the residual. This is DEP-2's foundation: the cofactor family is
      ordered by the prefix, which (with a 1-dim statistic) gives the chain. Provable from bmono alone,
      NO threshold/symmetry needed -- it holds for EVERY monotone function.\<close>
lemma cof_mono_in_prefix:
  assumes "bmono f" and "p \<sqsubseteq> q"
  shows "cof f p w \<longrightarrow> cof f q w"
proof -
  from assms(2) have len: "length p = length q" and pt: "\<forall>i<length p. p!i \<longrightarrow> q!i"
    unfolding ple_def by auto
  have "length (p @ w) = length (q @ w)" using len by simp
  moreover have "\<forall>i < length (p @ w). (p @ w)!i \<longrightarrow> (q @ w)!i"
  proof (intro allI impI)
    fix i assume ilt: "i < length (p @ w)" and hi: "(p @ w)!i"
    show "(q @ w)!i"
    proof (cases "i < length p")
      case True
      hence "(p @ w)!i = p!i" by (simp add: nth_append)
      moreover have "(q @ w)!i = q!i" using True len by (simp add: nth_append)
      moreover have "p!i \<longrightarrow> q!i" using pt True by blast
      ultimately show ?thesis using hi by simp
    next
      case False
      hence "(p @ w)!i = w!(i - length p)" by (simp add: nth_append)
      moreover have "(q @ w)!i = w!(i - length q)" using False len by (simp add: nth_append)
      ultimately show ?thesis using hi len by simp
    qed
  qed
  ultimately show ?thesis using assms(1) unfolding cof_def bmono_def by blast
qed

text \<open>The "count-determined" property: the cofactor depends on the prefix ONLY through count_true.
      This is the algebraic characterization of thresholds among monotone functions (M4).\<close>
definition cof_count_determined :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "cof_count_determined f =
     (\<forall>p q w. length p = length q \<longrightarrow> count_true p = count_true q \<longrightarrow> f (p @ w) = f (q @ w))"

text \<open>A "count function" factors through count_true on a fixed length: f x = g (count_true x) for
      inputs of that length. (The abstract shape of a threshold / symmetric function.)\<close>
definition count_function_on :: "nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "count_function_on n f = (\<exists>g. \<forall>x. length x = n \<longrightarrow> f x = g (count_true x))"

text \<open>M4 (one direction, the clean provable half): a function that factors through count_true (a
      count/symmetric function) has count-determined cofactors. The forward direction of the algebraic
      characterization -- symmetry IMPLIES restriction-count-invariance, which is what DEP-1 exploits.\<close>
lemma count_function_imp_cof_count_determined:
  assumes "\<forall>N. count_function_on N f"
  shows "cof_count_determined f"
proof (unfold cof_count_determined_def, intro allI impI)
  fix p q w :: "bool list"
  assume l: "length p = length q" and c: "count_true p = count_true q"
  from assms have "count_function_on (length (p @ w)) f" by blast
  then obtain g where g: "\<forall>x. length x = length (p @ w) \<longrightarrow> f x = g (count_true x)"
    unfolding count_function_on_def by blast
  have lpw: "length (p @ w) = length (q @ w)" using l by simp
  have "f (p @ w) = g (count_true (p @ w))" using g by simp
  also have "count_true (p @ w) = count_true (q @ w)"
    using c by (simp add: count_true_additive)
  also have "g (count_true (q @ w)) = f (q @ w)" using g lpw by simp
  finally show "f (p @ w) = f (q @ w)" .
qed

text \<open>So the E-transform's hinge, cleanly: DEP-1 (restriction acts on a count) is available for ANY
      f that factors through count_true -- and count-determined cofactors are exactly the property
      that makes the cofactor a function of ONE integer (count), hence a chain under M2's monotonicity.
      This isolates what E needs: (M2) monotone => cofactor ordered by prefix + (this) count-function
      => cofactor determined by count => cofactor a monotone function of ONE integer => a chain.\<close>

end
