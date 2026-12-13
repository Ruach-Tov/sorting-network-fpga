theory Recognizer_HardDir_atoms
  imports Threshold_Cofactors
begin

definition canon :: "nat \<Rightarrow> nat \<Rightarrow> bool list" where
  "canon n k = replicate k True @ replicate (n - k) False"
lemma canon_length: "k \<le> n \<Longrightarrow> length (canon n k) = n"
  unfolding canon_def by simp
lemma canon_count: "k \<le> n \<Longrightarrow> count_true (canon n k) = k"
  unfolding canon_def count_true_def by (simp add: filter_replicate)
lemma canon_nth: "i < n \<Longrightarrow> k \<le> n \<Longrightarrow> canon n k ! i = (i < k)"
  unfolding canon_def by (simp add: nth_append)
lemma canon_mono:
  assumes "k \<le> k'" and "k' \<le> n"
  shows "list_all2 (\<le>) (canon n k) (canon n k')"
proof (rule list_all2_all_nthI)
  from assms show "length (canon n k) = length (canon n k')" by (simp add: canon_length)
next
  fix i assume "i < length (canon n k)"
  hence "i < n" using assms by (simp add: canon_length)
  hence "canon n k ! i = (i < k)" "canon n k' ! i = (i < k')" using assms by (simp_all add: canon_nth)
  thus "canon n k ! i \<le> canon n k' ! i" using \<open>k \<le> k'\<close> by simp
qed

definition counting :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "counting f \<longleftrightarrow> (\<forall>x y. length x = length y \<longrightarrow> count_true x = count_true y \<longrightarrow> f x = f y)"
definition monotone_bl :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "monotone_bl f \<longleftrightarrow> (\<forall>x y. list_all2 (\<le>) x y \<longrightarrow> f x \<le> f y)"

text \<open>Core lemma: mono hyp stated as bool-\<open>\<le>\<close> (matches canon_g_mono output, no bridging).\<close>
lemma monotone_nat_is_threshold:
  fixes g :: "nat \<Rightarrow> bool"
  assumes mono: "\<And>a b. a \<le> b \<Longrightarrow> b \<le> n \<Longrightarrow> g a \<le> g b"
  shows "\<exists>t. \<forall>k \<le> n. g k = (t \<le> k)"
proof (cases "\<exists>k \<le> n. g k")
  case True
  define t where "t = (LEAST k. k \<le> n \<and> g k)"
  have "\<forall>k \<le> n. g k = (t \<le> k)"
  proof (intro allI impI)
    fix k assume "k \<le> n"
    show "g k = (t \<le> k)"
    proof
      assume "g k" with \<open>k \<le> n\<close> have "k \<le> n \<and> g k" by simp
      thus "t \<le> k" unfolding t_def by (rule Least_le)
    next
      assume "t \<le> k"
      from True obtain k0 where k0: "k0 \<le> n \<and> g k0" by blast
      have "t \<le> n \<and> g t" unfolding t_def using k0 by (rule LeastI)
      hence "g t" "t \<le> n" by auto
      from mono[OF \<open>t \<le> k\<close> \<open>k \<le> n\<close>] \<open>g t\<close> show "g k" by simp
    qed
  qed
  thus ?thesis by blast
next
  case False
  hence "\<forall>k \<le> n. g k = (Suc n \<le> k)" by auto
  thus ?thesis by blast
qed

lemma factor_through_canon:
  assumes "counting f" and "length x = n"
  shows "f x = f (canon n (count_true x))"
proof -
  have "count_true x \<le> n" using assms by (metis count_true_def length_filter_le)
  hence "length (canon n (count_true x)) = n" by (simp add: canon_length)
  moreover have "count_true (canon n (count_true x)) = count_true x"
    using \<open>count_true x \<le> n\<close> by (simp add: canon_count)
  ultimately show ?thesis using assms unfolding counting_def by metis
qed

lemma canon_g_mono:
  assumes "monotone_bl f" and "k \<le> k'" and "k' \<le> n"
  shows "f (canon n k) \<le> f (canon n k')"
  using canon_mono[OF assms(2,3)] assms(1) unfolding monotone_bl_def by blast

end
