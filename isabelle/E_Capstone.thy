theory E_Capstone
  imports E_Node_Count E_Tree_Cofactor_Is_Residual E_Popcount_Collapse
          E_Ass_Popcount_Collapse E_Cofactor_Count_Bound Residual_Surjective
begin

text \<open>E'S CAPSTONE (the discharge, self-documenting per Mavdil): the ROBDD of a threshold has
      per-level node count EXACTLY level_count (the identity, k-dependent), which is bounded by the
      tent (the attained maximum over levels). The identity chain is written end-to-end here so the
      route is visible: node_count -> cofactor count -> ass-popcount labels -> clamp kernel ->
      w-popcount labels -> real_cofactor_set -> level_count.\<close>

definition node_count :: "nat ifex \<Rightarrow> nat \<Rightarrow> nat" where
  "node_count b k = card ((\<lambda>p. restrict_prefix b p k) ` UNIV)"

text \<open>The kernel bridge: an ass-popcount label and a w-popcount label at the same j have the SAME
      kernel across j, because both collapse exactly by the clamp of (t-j). For the ass-side this
      uses surjectivity (map ass [k..<n] reaches every length-(n-k) list); for the w-side it is the
      residual_label definition. So the two label maps over {..k} have equal-card images.\<close>

lemma ass_label_kernel_eq_w_label_kernel:
  assumes "k \<le> n"
  shows "card (ass_residual_label t k n ` {..k}) = card (residual_label t k n ` {..k})"
proof (rule card_image_eq_of_same_kernel)
  fix i j assume "i \<in> {..k}" "j \<in> {..k}"
  show "(ass_residual_label t k n i = ass_residual_label t k n j)
      \<longleftrightarrow> (residual_label t k n i = residual_label t k n j)"
  proof
    assume "ass_residual_label t k n i = ass_residual_label t k n j"
    hence eq: "\<forall>ass. thr (t - i) (map ass [k..<n]) = thr (t - j) (map ass [k..<n])"
      unfolding ass_residual_label_def by meson
    have "\<forall>ys. length ys = n - k \<longrightarrow> thr (t - i) ys = thr (t - j) ys"
    proof (intro allI impI)
      fix ys :: "bool list" assume "length ys = n - k"
      then obtain ass where ass: "map ass [k..<n] = ys"
        using map_residual_surjective[OF assms] by blast
      have "thr (t - i) (map ass [k..<n]) = thr (t - j) (map ass [k..<n])"
        by (rule eq[rule_format])
      thus "thr (t - i) ys = thr (t - j) ys" unfolding ass .
    qed
    thus "residual_label t k n i = residual_label t k n j"
      unfolding residual_label_def by auto
  next
    assume "residual_label t k n i = residual_label t k n j"
    hence "\<forall>ys. length ys = n - k \<longrightarrow> thr (t - i) ys = thr (t - j) ys"
      unfolding residual_label_def by (meson)
    hence "\<forall>ass. thr (t - i) (map ass [k..<n]) = thr (t - j) (map ass [k..<n])"
      by simp
    thus "ass_residual_label t k n i = ass_residual_label t k n j"
      unfolding ass_residual_label_def by blast
  qed
qed

text \<open>THE CAPSTONE. Identity (exact per level) + bound (tent, attained max).\<close>

theorem threshold_robdd_discharge:
  assumes rel: "(lift_fn n (thr t), b) \<in> bf_ifex_rel"
      and kn: "k \<le> n"
  shows "node_count b k = level_count t k n"          (* IDENTITY: exact per-level width *)
    and "level_count t k n \<le> min t (n + 1 - t) + 1"   (* BOUND: the tent, attained at max over k *)
proof -
  from rel have ro: "ro_ifex b" unfolding bf_ifex_rel_def by simp
  \<comment> \<open>THE IDENTITY CHAIN, end-to-end (Mavdil: the capstone shows its own route):\<close>
  have "node_count b k = card ((\<lambda>p. (\<lambda>ass. val_ifex b (override ass p k))) ` UNIV)"
    \<comment> \<open>distinct subtrees = distinct cofactor functions (atom 4, generic kernel-card)\<close>
    unfolding node_count_def by (rule node_count_eq_cofactor_count[OF ro])
  also have "... = card ((\<lambda>p. (\<lambda>ass. thr (t - count_true (map p [0..<k])) (map ass [k..<n]))) ` UNIV)"
    \<comment> \<open>each cofactor function IS the residual after its prefix (C1;C2)\<close>
    by (simp cong: image_cong add: robdd_cofactor_is_residual[OF rel kn])
  also have "... = card (ass_residual_label t k n ` {..k})"
    \<comment> \<open>the ass-cofactors collapse to popcount labels (ass-side popcount collapse)\<close>
    by (simp add: ass_cofactor_set_eq_popcount_image)
  also have "... = card (residual_label t k n ` {..k})"
    \<comment> \<open>ass-labels and w-labels have the same clamp kernel (the bridge, via surjectivity)\<close>
    by (rule ass_label_kernel_eq_w_label_kernel[OF kn])
  also have "... = card (real_cofactor_set t k n)"
    \<comment> \<open>the w-labels ARE the real_cofactor_set (5a)\<close>
    by (simp add: real_cofactor_set_eq_popcount_image)
  also have "... = level_count t k n"
    \<comment> \<open>and its cardinality is level_count (proved)\<close>
    by (rule real_cofactor_count_eq_level_count)
  finally show "node_count b k = level_count t k n" .
next
  \<comment> \<open>THE BOUND: level_count is bounded by the tent (5b via the cofactor identity)\<close>
  have "level_count t k n = card (real_cofactor_set t k n)"
    by (rule real_cofactor_count_eq_level_count[symmetric])
  also have "... \<le> min t (n + 1 - t) + 1"
    by (rule real_cofactor_count_le_tent_all[OF kn])
  finally show "level_count t k n \<le> min t (n + 1 - t) + 1" .
qed

end
