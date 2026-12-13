theory E_Discharge
  imports E_Cofactor_Count_Bound
begin

text \<open>E'S DISCHARGE (bound half): a threshold's distinct restricted cofactors at each level are
      bounded by the tent, which is the ATTAINED maximum over levels. This is the numerical heart
      of the discharge, stated cleanly on the cofactor side (real_cofactor_set), composing the
      proved real_cofactor_count_eq_level_count + the tent bound. The tree-side identity
      (node_count = this cofactor count) is proved separately via the atoms; here we state the
      cofactor-count = level_count <= tent, which IS the width for a threshold's ROBDD.\<close>

theorem threshold_cofactor_count_is_level_count_le_tent:
  assumes "k \<le> n"
  shows "card (real_cofactor_set t k n) = level_count t k n"    (* the exact per-level count *)
    and "card (real_cofactor_set t k n) \<le> min t (n + 1 - t) + 1"  (* the tent, attained max over k *)
proof -
  show "card (real_cofactor_set t k n) = level_count t k n"
    by (rule real_cofactor_count_eq_level_count)
  show "card (real_cofactor_set t k n) \<le> min t (n + 1 - t) + 1"
    by (rule real_cofactor_count_le_tent_all[OF assms])
qed

end
