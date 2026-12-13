theory E_Ass_Popcount_Collapse
  imports Cofactor_Count_Real Lift_List_To_Assignment E_Prefix_Restriction
begin

text \<open>count_true never exceeds length (local copy; identical to count_true_le_length in
      E_Popcount_Collapse).\<close>
lemma count_true_le_length: "count_true xs \<le> length xs"
proof -
  have "count_true xs = length (filter id xs)" unfolding count_true_def ..
  also have "length (filter id xs) \<le> length xs" by (rule length_filter_le)
  finally show ?thesis .
qed

text \<open>THE ASS-SIDE POPCOUNT COLLAPSE (the bridge lemma the shape-map found): the set of tree
      cofactors, viewed as functions of the ASSIGNMENT, over all prefix-assignments p, equals the
      popcount-indexed set {(\<lambda>ass. thr (t - j) (map ass [k..<n])) : j \<in> {..k}}. This is the 5a-analog
      for ass-functions: the cofactor depends on p only through count_true (map p [0..<k]), which
      ranges over exactly {0..k}. Mirrors real_cofactor_set_eq_popcount_image's forward/backward
      structure, with witness p = (\<lambda>i. i < j).\<close>

definition ass_residual_label :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ((nat \<Rightarrow> bool) \<Rightarrow> bool)" where
  "ass_residual_label t k n j = (\<lambda>ass. thr (t - j) (map ass [k..<n]))"

lemma ass_cofactor_set_eq_popcount_image:
  "(\<lambda>p. (\<lambda>ass. thr (t - count_true (map p [0..<k])) (map ass [k..<n]))) ` UNIV
   = ass_residual_label t k n ` {..k}"
proof (rule set_eqI, rule iffI)
  fix g assume "g \<in> (\<lambda>p. (\<lambda>ass. thr (t - count_true (map p [0..<k])) (map ass [k..<n]))) ` UNIV"
  then obtain p where g: "g = (\<lambda>ass. thr (t - count_true (map p [0..<k])) (map ass [k..<n]))" by auto
  have "count_true (map p [0..<k]) \<le> k"
  proof -
    have "count_true (map p [0..<k]) \<le> length (map p [0..<k])" by (rule count_true_le_length)
    also have "length (map p [0..<k]) = k" by simp
    finally show ?thesis .
  qed
  moreover have "g = ass_residual_label t k n (count_true (map p [0..<k]))"
    using g unfolding ass_residual_label_def by simp
  ultimately show "g \<in> ass_residual_label t k n ` {..k}" by auto
next
  fix g assume "g \<in> ass_residual_label t k n ` {..k}"
  then obtain j where j: "j \<le> k" and g: "g = ass_residual_label t k n j" by auto
  \<comment> \<open>witness p = (\<lambda>i. i < j): then map p [0..<k] = map (\<lambda>i. i < j) [0..<k], with j Trues (indices 0..j-1)\<close>
  define p where "p = (\<lambda>i::nat. i < j)"
  have cnt: "\<And>m. j \<le> m \<Longrightarrow> count_true (map (\<lambda>i. i < j) [0..<m]) = j"
  proof -
    fix m :: nat assume "j \<le> m"
    thus "count_true (map (\<lambda>i. i < j) [0..<m]) = j"
    proof (induction m)
      case 0 thus ?case by (simp add: count_true_def)
    next
      case (Suc m)
      show ?case
      proof (cases "j \<le> m")
        case True
        have "map (\<lambda>i. i < j) [0..<Suc m] = map (\<lambda>i. i < j) [0..<m] @ [m < j]" by simp
        thus ?thesis using Suc.IH[OF True] True by (simp add: count_true_def)
      next
        case False
        with Suc.prems have "j = Suc m" by simp
        thus ?thesis by (simp add: count_true_def)
      qed
    qed
  qed
  have "count_true (map p [0..<k]) = j" using cnt[OF j] unfolding p_def by simp
  hence "g = (\<lambda>ass. thr (t - count_true (map p [0..<k])) (map ass [k..<n]))"
    using g unfolding ass_residual_label_def by simp
  thus "g \<in> (\<lambda>p. (\<lambda>ass. thr (t - count_true (map p [0..<k])) (map ass [k..<n]))) ` UNIV" by auto
qed

end
