theory E_Popcount_Collapse
  imports Cofactor_Count_Real
begin

text \<open>ATOM 5a (the popcount collapse, cofactor side): the real_cofactor_set of a threshold is exactly
      the set of residuals indexed by POPCOUNT, {residual thr(t-j) : j in 0..k}. This is the
      "popcount is the shared coordinate" fact: real_cofactor_set is indexed by length-k prefixes p,
      but the cofactor depends only on count_true p, and count_true ranges over 0..k as p varies, so
      the set collapses to the j-indexed residual set. Pure bool-list domain -- no assignment bridge.

      real_cofactor_set t k n = (\<lambda>p. \<lambda>w. if length w = n-k then thr(t - count_true p) w else undefined)
                                  ` {p. length p = k}
      We show this equals the image over j in 0..k of the same expression with count_true p replaced by j.\<close>

lemma count_true_replicate_prefix:
  "count_true (replicate j True @ replicate (k - j) False) = j" if "j \<le> k"
  using that by (simp add: count_true_def)

lemma length_replicate_prefix:
  "length (replicate j True @ replicate (k - j) False) = k" if "j \<le> k"
  using that by simp

text \<open>The residual as a function of the popcount j (the abstract, prefix-free form).\<close>
definition residual_label :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool list \<Rightarrow> bool)" where
  "residual_label t k n j = (\<lambda>w. if length w = n - k then thr (t - j) w else undefined)"

text \<open>The number of true entries never exceeds the length: count_true is dominated by length.\<close>
lemma count_true_le_length: "count_true xs \<le> length xs"
proof -
  have "count_true xs = length (filter id xs)" unfolding count_true_def ..
  also have "length (filter id xs) \<le> length xs" by (rule length_filter_le)
  finally show ?thesis .
qed

lemma real_cofactor_set_eq_popcount_image:
  "real_cofactor_set t k n = residual_label t k n ` {..k}"
proof (rule set_eqI, rule iffI)
  fix g assume "g \<in> real_cofactor_set t k n"
  then obtain p where p: "length p = k"
    and g: "g = (\<lambda>w. if length w = n - k then thr (t - count_true p) w else undefined)"
    unfolding real_cofactor_set_def by auto
  have "count_true p \<le> k"
  proof -
    have "count_true p \<le> length p" by (rule count_true_le_length)
    also have "length p = k" by (rule p)
    finally show ?thesis .
  qed
  moreover have "g = residual_label t k n (count_true p)"
    using g unfolding residual_label_def by simp
  ultimately show "g \<in> residual_label t k n ` {..k}" by auto
next
  fix g assume "g \<in> residual_label t k n ` {..k}"
  then obtain j where j: "j \<le> k" and g: "g = residual_label t k n j" by auto
  \<comment> \<open>exhibit a length-k prefix of popcount j: replicate j True @ replicate (k-j) False\<close>
  define p where "p = replicate j True @ replicate (k - j) False"
  have "length p = k" using j unfolding p_def by simp
  moreover have "count_true p = j" using j unfolding p_def by (simp add: count_true_def)
  moreover have "g = (\<lambda>w. if length w = n - k then thr (t - count_true p) w else undefined)"
    using g \<open>count_true p = j\<close> unfolding residual_label_def by simp
  ultimately show "g \<in> real_cofactor_set t k n"
    unfolding real_cofactor_set_def by auto
qed

text \<open>So the real_cofactor_set is the image of {0..k} under the residual label -- the popcount-indexed
      set. Its cardinality is therefore the number of distinct residual labels as j ranges 0..k, which
      is exactly the saturating-chain count (level_count). This confirms real_cofactor_set is the
      popcount quotient: the prefix presentation is collapsed to the j-index before counting.\<close>

theorem real_cofactor_card_eq_label_card:
  "card (real_cofactor_set t k n) = card (residual_label t k n ` {..k})"
  by (simp add: real_cofactor_set_eq_popcount_image)

end
