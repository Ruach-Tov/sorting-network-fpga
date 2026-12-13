theory E_Tree_Cofactor_Is_Residual
  imports Threshold_ROBDD_Exists E_Lifted_Cofactor
begin

text \<open>E ASSEMBLY STEP C1 + the C1;C2 composition: the ROBDD's cofactor after a length-k prefix IS
      the residual threshold. C1 is trivial (instantiate step A's robdd_val_is_lifted_threshold at
      the overridden assignment); composing with C2 (lifted_threshold_cofactor) gives the tree
      cofactor = residual thr(t - prefix-popcount) directly. This is the bridge that B then counts.\<close>

text \<open>C1: the ROBDD's value on an overridden assignment = the lifted threshold's (step A, instantiated).\<close>
lemma robdd_cofactor_is_lifted:
  assumes "(lift_fn n (thr t), b) \<in> bf_ifex_rel"
  shows "val_ifex b (override ass p k) = lift_fn n (thr t) (override ass p k)"
  using assms unfolding bf_ifex_rel_def by simp

text \<open>C1;C2: the ROBDD's cofactor after a length-k prefix = the residual threshold.\<close>
theorem robdd_cofactor_is_residual:
  assumes "(lift_fn n (thr t), b) \<in> bf_ifex_rel" and "k \<le> n"
  shows "val_ifex b (override ass p k)
         = thr (t - count_true (map p [0..<k])) (map ass [k..<n])"
proof -
  have "val_ifex b (override ass p k) = lift_fn n (thr t) (override ass p k)"
    by (rule robdd_cofactor_is_lifted[OF assms(1)])
  also have "... = thr (t - count_true (map p [0..<k])) (map ass [k..<n])"
    by (rule lifted_threshold_cofactor[OF assms(2)])
  finally show ?thesis .
qed

end
