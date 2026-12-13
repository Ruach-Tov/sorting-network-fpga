theory Threshold_ROBDD_Exists
  imports Existence_via_ifex_ite Lift_List_To_Assignment
begin

text \<open>E ASSEMBLY STEP A (easiest -- composition of proved pieces): the lifted threshold has an ROBDD.
      Lift thr t (a bool-list function) to the assignment domain via lift_fn; it has finite support
      {0..<n} (lift_has_support); so shannon_total_ifex gives a reduced-ordered ifex representing it.\<close>

theorem lifted_threshold_has_robdd:
  "\<exists>b. (lift_fn n (thr t), b) \<in> bf_ifex_rel"
proof -
  have "\<And>ass ass'. (\<forall>v<n. ass v = ass' v) \<Longrightarrow> lift_fn n (thr t) ass = lift_fn n (thr t) ass'"
    by (rule lift_has_support)
  thus ?thesis by (rule shannon_total_ifex)
qed

text \<open>And the ROBDD's val is the lifted threshold, on the nose (from bf_ifex_rel).\<close>
lemma robdd_val_is_lifted_threshold:
  assumes "(lift_fn n (thr t), b) \<in> bf_ifex_rel"
  shows "val_ifex b ass = lift_fn n (thr t) ass"
  using assms unfolding bf_ifex_rel_def by simp

end
