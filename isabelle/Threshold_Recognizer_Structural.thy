theory Threshold_Recognizer_Structural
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

text \<open>Per-length (parametrised by n) counting and monotone -- Mavdil's parametrise-from-the-start.\<close>
definition counting_n :: "nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "counting_n n f \<longleftrightarrow>
     (\<forall>x y. length x = n \<longrightarrow> length y = n \<longrightarrow> count_true x = count_true y \<longrightarrow> f x = f y)"
definition monotone_n :: "nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "monotone_n n f \<longleftrightarrow>
     (\<forall>x y. length x = n \<longrightarrow> length y = n \<longrightarrow> list_all2 (\<le>) x y \<longrightarrow> f x \<le> f y)"
definition detector_accepts_n :: "nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "detector_accepts_n n f \<longleftrightarrow> counting_n n f \<and> monotone_n n f"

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
  assumes "counting_n n f" and "length x = n"
  shows "f x = f (canon n (count_true x))"
proof -
  have "count_true x \<le> n" using assms by (metis count_true_def length_filter_le)
  hence "length (canon n (count_true x)) = n" by (simp add: canon_length)
  moreover have "count_true (canon n (count_true x)) = count_true x"
    using \<open>count_true x \<le> n\<close> by (simp add: canon_count)
  ultimately show ?thesis using assms unfolding counting_n_def by metis
qed

lemma canon_g_mono:
  assumes "monotone_n n f" and "k \<le> k'" and "k' \<le> n"
  shows "f (canon n k) \<le> f (canon n k')"
proof -
  have "list_all2 (\<le>) (canon n k) (canon n k')" using canon_mono[OF assms(2,3)] .
  moreover have "length (canon n k) = n" "length (canon n k') = n"
    using assms by (simp_all add: canon_length)
  ultimately show ?thesis using assms(1) unfolding monotone_n_def by blast
qed

text \<open>HARD direction, per-length.\<close>
lemma counting_monotone_is_threshold:
  assumes "counting_n n f" and "monotone_n n f"
  shows "\<exists>t. \<forall>x::bool list. length x = n \<longrightarrow> f x = thr t x"
proof -
  define g where "g = (\<lambda>k. f (canon n k))"
  have gmono: "\<And>a b. a \<le> b \<Longrightarrow> b \<le> n \<Longrightarrow> g a \<le> g b"
    unfolding g_def using canon_g_mono[OF assms(2)] by simp
  obtain t where t: "\<forall>k \<le> n. g k = (t \<le> k)"
    using monotone_nat_is_threshold[of n g, OF gmono] by blast
  have "\<forall>x::bool list. length x = n \<longrightarrow> f x = thr t x"
  proof (intro allI impI)
    fix x :: "bool list" assume L: "length x = n"
    have c: "count_true x \<le> n" using L by (metis count_true_def length_filter_le)
    have "f x = g (count_true x)"
      using factor_through_canon[OF assms(1) L] unfolding g_def by simp
    also have "... = (t \<le> count_true x)" using t c by simp
    also have "... = thr t x" unfolding thr_def by simp
    finally show "f x = thr t x" .
  qed
  thus ?thesis by blast
qed

text \<open>EASY direction, per-length: a threshold is counting_n and monotone_n.\<close>
lemma threshold_is_counting_n: "counting_n n (thr t)"
  unfolding counting_n_def thr_def by simp

lemma count_true_mono_listall2:
  "list_all2 (\<le>) x y \<Longrightarrow> count_true x \<le> count_true y"
proof (induction x y rule: list_all2_induct)
  case Nil then show ?case by simp
next
  case (Cons a as b bs)
  from Cons.hyps have "a \<le> b" by simp
  then show ?case using Cons.IH by (cases a; cases b) (simp_all add: count_true_def)
qed

lemma threshold_is_monotone_n: "monotone_n n (thr t)"
  unfolding monotone_n_def thr_def using count_true_mono_listall2 by fastforce

text \<open>THE REAL CHARACTERIZATION (per-length n), non-tautological: detector = threshold.\<close>
theorem recognizer_eq_characterization:
  "detector_accepts_n n f \<longleftrightarrow> (\<exists>t. \<forall>x::bool list. length x = n \<longrightarrow> f x = thr t x)"
proof
  assume "detector_accepts_n n f"
  hence "counting_n n f" "monotone_n n f" unfolding detector_accepts_n_def by auto
  thus "\<exists>t. \<forall>x::bool list. length x = n \<longrightarrow> f x = thr t x"
    using counting_monotone_is_threshold by blast
next
  assume "\<exists>t. \<forall>x::bool list. length x = n \<longrightarrow> f x = thr t x"
  then obtain t where t: "\<forall>x::bool list. length x = n \<longrightarrow> f x = thr t x" by blast
  have "counting_n n f"
    unfolding counting_n_def
  proof (intro allI impI)
    fix x y :: "bool list"
    assume "length x = n" "length y = n" "count_true x = count_true y"
    from t \<open>length x = n\<close> have "f x = thr t x" by simp
    moreover from t \<open>length y = n\<close> have "f y = thr t y" by simp
    ultimately show "f x = f y"
      using \<open>count_true x = count_true y\<close> unfolding thr_def by simp
  qed
  moreover have "monotone_n n f"
    unfolding monotone_n_def
  proof (intro allI impI)
    fix x y :: "bool list"
    assume "length x = n" "length y = n" "list_all2 (\<le>) x y"
    from \<open>list_all2 (\<le>) x y\<close> have "count_true x \<le> count_true y" by (rule count_true_mono_listall2)
    from t \<open>length x = n\<close> have "f x = thr t x" by simp
    moreover from t \<open>length y = n\<close> have "f y = thr t y" by simp
    ultimately show "f x \<le> f y"
      using \<open>count_true x \<le> count_true y\<close> unfolding thr_def by simp
  qed
  ultimately show "detector_accepts_n n f" unfolding detector_accepts_n_def by simp
qed

text \<open>counting alone is insufficient: count_true = 1 is counting_n but not a threshold (for n>=2).\<close>
theorem counting_not_enough:
  assumes "n \<ge> 2"
  shows "counting_n n (\<lambda>x. count_true x = 1) \<and> \<not> (\<exists>t. \<forall>x::bool list. length x = n \<longrightarrow> (count_true x = 1) = thr t x)"
proof
  show "counting_n n (\<lambda>x. count_true x = 1)" unfolding counting_n_def by simp
next
  show "\<not> (\<exists>t. \<forall>x::bool list. length x = n \<longrightarrow> (count_true x = 1) = thr t x)"
  proof
    assume "\<exists>t. \<forall>x::bool list. length x = n \<longrightarrow> (count_true x = 1) = thr t x"
    then obtain t where t: "\<forall>x::bool list. length x = n \<longrightarrow> (count_true x = 1) = thr t x" by blast
    define u where "u = True # replicate (n-1) False"
    define w where "w = True # True # replicate (n-2) False"
    have u_len: "length u = n" using assms unfolding u_def by simp
    have w_len: "length w = n" using assms unfolding w_def by simp
    have u_cnt: "count_true u = 1" unfolding u_def count_true_def by (simp add: filter_replicate)
    have w_cnt: "count_true w = 2" unfolding w_def count_true_def using assms by (simp add: filter_replicate)
    from t u_len have "(count_true u = 1) = thr t u" by simp
    hence "t \<le> 1" using u_cnt unfolding thr_def by simp
    from t w_len have "(count_true w = 1) = thr t w" by simp
    hence "\<not> t \<le> 2" using w_cnt unfolding thr_def by simp
    thus False using \<open>t \<le> 1\<close> by simp
  qed
qed

end
