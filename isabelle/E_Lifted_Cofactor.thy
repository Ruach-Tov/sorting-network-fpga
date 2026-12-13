theory E_Lifted_Cofactor
  imports Cofactor_Count_Real Lift_List_To_Assignment E_Prefix_Restriction
begin

text \<open>The range [0..<n] splits at any k \<le> n into [0..<k] @ [k..<n].\<close>
lemma upt_split_at:
  assumes "k \<le> n"
  shows "[0..<n] = [0..<k] @ [k..<n]"
proof -
  have "n = k + (n - k)" using assms by (rule le_add_diff_inverse[symmetric])
  hence "[0..<n] = [0..<k + (n - k)]" by simp
  also have "... = [0..<k] @ [k..<k + (n - k)]" by (rule upt_add_eq_append) simp
  also have "k + (n - k) = n" using assms by simp
  finally show ?thesis .
qed

text \<open>E ASSEMBLY STEP C2 (the val-level seam): the lifted threshold, restricted by a length-k
      prefix, is the residual threshold on the remaining variables. This is where the assignment
      (nat=>bool) domain meets the bool-list domain -- override quotients cleanly into two list
      ranges, and the @ is where the assignment becomes a bool list.\<close>

text \<open>The load-bearing sub-fact (named, per Mavdil, so simp does not chase upt_add_eq_append):
      mapping the override over [0..<n] splits at k into the prefix map and the residual map.\<close>

lemma map_override_split:
  assumes "k \<le> n"
  shows "map (override ass p k) [0..<n] = map p [0..<k] @ map ass [k..<n]"
proof -
  have "[0..<n] = [0..<k] @ [k..<n]" by (rule upt_split_at[OF assms])
  hence "map (override ass p k) [0..<n]
       = map (override ass p k) [0..<k] @ map (override ass p k) [k..<n]" by simp
  moreover have "map (override ass p k) [0..<k] = map p [0..<k]"
    by (rule map_cong) (auto simp: override_def)
  moreover have "map (override ass p k) [k..<n] = map ass [k..<n]"
    by (rule map_cong) (auto simp: override_def)
  ultimately show ?thesis by simp
qed

text \<open>C2 (the seam): the lifted threshold restricted by prefix p (length-k) = the residual threshold
      thr (t - prefix-popcount) on the residual assignment. The nat subtraction t - count_true (map
      p [0..<k]) truncates when the prefix popcount already meets t -- that is the saturation (third
      face: clamp / leaf / nat-truncation), CORRECT here (threshold met, residual constant-True).\<close>

theorem lifted_threshold_cofactor:
  assumes "k \<le> n"
  shows "lift_fn n (thr t) (override ass p k)
         = thr (t - count_true (map p [0..<k])) (map ass [k..<n])"
proof -
  have "lift_fn n (thr t) (override ass p k) = thr t (map (override ass p k) [0..<n])"
    unfolding lift_fn_def by simp
  also have "... = thr t (map p [0..<k] @ map ass [k..<n])"
    using map_override_split[OF assms] by simp
  also have "... = thr (t - count_true (map p [0..<k])) (map ass [k..<n])"
    by (rule cofactor_general_prefix)
  finally show ?thesis .
qed

end
