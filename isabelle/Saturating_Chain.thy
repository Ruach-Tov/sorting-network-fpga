theory Saturating_Chain
  imports Main
begin

text \<open>THE SATURATING CHAIN abstraction (the structure the BLA=W0 arc kept re-deriving).
      For a threshold thr t after a length-k prefix of popcount j, the residual thr(t-j) on m
      variables saturates: t-j <= 0 -> const True (bottom), t-j > m -> const False (top). The
      distinct residuals as j ranges 0..k are labelled by the CLAMP, and counted as an INTERVAL.
      Pure integer arithmetic, so level_count / tent / leaf-collapse / atom-5 are corollaries.\<close>

subsection \<open>The clamp: canonical label with two absorbing ends\<close>

definition clamp :: "int \<Rightarrow> int \<Rightarrow> int" where
  "clamp m s = max 0 (min s (m + 1))"

lemma clamp_lower: "0 \<le> clamp m s"
  unfolding clamp_def by simp

lemma clamp_upper: "0 \<le> m \<Longrightarrow> clamp m s \<le> m + 1"
  unfolding clamp_def by simp

lemma clamp_mono: "s \<le> s' \<Longrightarrow> clamp m s \<le> clamp m s'"
  unfolding clamp_def by simp

lemma clamp_mid: "0 \<le> s \<Longrightarrow> s \<le> m + 1 \<Longrightarrow> clamp m s = s"
  unfolding clamp_def by simp

subsection \<open>Key lemma: the chain image is the integer interval between its endpoints\<close>

lemma clamp_chain_image:
  assumes "0 \<le> m"
  shows "(\<lambda>j. clamp m (t - int j)) ` {0..k} = {clamp m (t - int k) .. clamp m t}"
proof (rule set_eqI, rule iffI)
  fix x assume "x \<in> (\<lambda>j. clamp m (t - int j)) ` {0..k}"
  then obtain j where j: "j \<le> k" and x: "x = clamp m (t - int j)" by auto
  from j have a: "t - int k \<le> t - int j" and b: "t - int j \<le> t" by simp_all
  have "clamp m (t - int k) \<le> x" using x clamp_mono[OF a] by simp
  moreover have "x \<le> clamp m t" using x clamp_mono[OF b] by simp
  ultimately show "x \<in> {clamp m (t - int k) .. clamp m t}" by simp
next
  fix x assume xin: "x \<in> {clamp m (t - int k) .. clamp m t}"
  hence lo: "clamp m (t - int k) \<le> x" and hi: "x \<le> clamp m t" by auto
  from clamp_lower[of m "t - int k"] lo have x_nonneg: "0 \<le> x" by simp
  from clamp_upper[OF assms, of t] hi have x_le: "x \<le> m + 1" by simp
  define j where "j = nat (max 0 (min (int k) (t - x)))"
  have jk: "j \<le> k" unfolding j_def by simp
  have tj_val: "clamp m (t - int j) = x"
  proof (cases "t - x \<le> 0")
    case True
    hence "j = 0" unfolding j_def by simp
    hence "clamp m (t - int j) = clamp m t" by simp
    moreover have "clamp m t \<le> x"
    proof -
      from True have "t \<le> x" by simp
      hence "clamp m t \<le> clamp m x" using clamp_mono by simp
      also have "clamp m x = x" using x_nonneg x_le by (simp add: clamp_mid)
      finally show ?thesis .
    qed
    ultimately show ?thesis using hi by simp
  next
    case False
    hence pos: "0 < t - x" by simp
    show ?thesis
    proof (cases "int k \<le> t - x")
      case True
      hence "j = k" unfolding j_def using pos by simp
      hence jeq: "clamp m (t - int j) = clamp m (t - int k)" by simp
      have "x \<le> t - int k" using True by simp
      hence "clamp m x \<le> clamp m (t - int k)" using clamp_mono by simp
      hence "x \<le> clamp m (t - int k)" using x_nonneg x_le by (simp add: clamp_mid)
      hence "clamp m (t - int k) = x" using lo by simp
      thus ?thesis using jeq by simp
    next
      case False
      from pos False have "int j = t - x" unfolding j_def by simp
      hence "t - int j = x" by simp
      thus ?thesis using x_nonneg x_le by (simp add: clamp_mid)
    qed
  qed
  show "x \<in> (\<lambda>j. clamp m (t - int j)) ` {0..k}"
    using tj_val jk by (auto intro!: image_eqI[where x=j])
qed

subsection \<open>The count: chain image size = interval length\<close>

text \<open>THE COUNTING ABSTRACTION: the number of distinct residual labels as j ranges 0..k is the
      interval length clamp m t - clamp m (t-k) + 1. From this, level_count, the tent bound, the
      leaf/collapse, and atom 5's cofactor count all follow.\<close>

theorem clamp_chain_count:
  assumes "0 \<le> m"
  shows "int (card ((\<lambda>j. clamp m (t - int j)) ` {0..k}))
         = clamp m t - clamp m (t - int k) + 1"
proof -
  have img: "(\<lambda>j. clamp m (t - int j)) ` {0..k} = {clamp m (t - int k) .. clamp m t}"
    by (rule clamp_chain_image[OF assms])
  have le: "clamp m (t - int k) \<le> clamp m t" using clamp_mono by simp
  have "card {clamp m (t - int k) .. clamp m t} = nat (clamp m t - clamp m (t - int k) + 1)" by simp
  thus ?thesis using img le by simp
qed

subsection \<open>Corollary: the count is bounded by both arms (the tent, abstractly)\<close>

text \<open>The interval length is at most (top - 0) + 1 = m + 2 clamped, and at most (t - (t-k)) + 1
      = k + 1. The genuine bound is the min. Here we record the two easy arms; the tent (min of
      distance-to-each-absorbing-end) is the sharp form used downstream.\<close>

lemma clamp_chain_count_le_span:
  assumes "0 \<le> m"
  shows "int (card ((\<lambda>j. clamp m (t - int j)) ` {0..k})) \<le> int k + 1"
proof -
  have "clamp m t - clamp m (t - int k) \<le> t - (t - int k)"
    unfolding clamp_def by simp
  hence "clamp m t - clamp m (t - int k) + 1 \<le> int k + 1" by simp
  thus ?thesis using clamp_chain_count[OF assms] by simp
qed

lemma clamp_chain_count_le_height:
  assumes "0 \<le> m"
  shows "int (card ((\<lambda>j. clamp m (t - int j)) ` {0..k})) \<le> m + 2"
proof -
  have "clamp m t \<le> m + 1" using clamp_upper[OF assms] .
  moreover have "0 \<le> clamp m (t - int k)" using clamp_lower .
  ultimately have "clamp m t - clamp m (t - int k) + 1 \<le> m + 2" by simp
  thus ?thesis using clamp_chain_count[OF assms] by simp
qed

end
