theory E_Node_Count
  imports E_Canonicity_Distinct
begin

text \<open>E ASSEMBLY STEP B: the node count (distinct restricted subtrees) equals the count of distinct
      cofactor functions. atom 4 (restrict_prefix_eq_iff_cofactor_eq) says the two maps
        p |-> restrict_prefix b p k        (subtrees)
        p |-> (\<lambda>ass. val_ifex b (override ass p k))   (cofactor functions)
      have the SAME KERNEL, so their images over any prefix set have equal cardinality.\<close>

text \<open>Generic: two maps with the same kernel on a set have equal-card images.\<close>
lemma card_image_eq_of_same_kernel:
  assumes "\<And>x y. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> (f x = f y \<longleftrightarrow> g x = g y)"
  shows "card (f ` A) = card (g ` A)"
proof -
  \<comment> \<open>the equivalence relation induced on A by f equals that induced by g; the number of classes
      is the image cardinality, so they agree. We exhibit a bijection between the two images.\<close>
  have "bij_betw (\<lambda>fx. g (SOME x. x \<in> A \<and> f x = fx)) (f ` A) (g ` A)"
  proof (rule bij_betw_imageI)
    show "inj_on (\<lambda>fx. g (SOME x. x \<in> A \<and> f x = fx)) (f ` A)"
    proof (rule inj_onI)
      fix u v assume u: "u \<in> f ` A" and v: "v \<in> f ` A"
        and eq: "g (SOME x. x \<in> A \<and> f x = u) = g (SOME x. x \<in> A \<and> f x = v)"
      from u obtain a where a: "a \<in> A" "f a = u" by auto
      from v obtain c where c: "c \<in> A" "f c = v" by auto
      have sa: "(SOME x. x \<in> A \<and> f x = u) \<in> A \<and> f (SOME x. x \<in> A \<and> f x = u) = u"
        using a by (rule_tac someI2) auto
      have sc: "(SOME x. x \<in> A \<and> f x = v) \<in> A \<and> f (SOME x. x \<in> A \<and> f x = v) = v"
        using c by (rule_tac someI2) auto
      \<comment> \<open>g of the two chosen reps are equal; by same-kernel their f-values are equal, so u = v\<close>
      from eq sa sc assms have "f (SOME x. x \<in> A \<and> f x = u) = f (SOME x. x \<in> A \<and> f x = v)" by blast
      thus "u = v" using sa sc by simp
    qed
  next
    show "(\<lambda>fx. g (SOME x. x \<in> A \<and> f x = fx)) ` (f ` A) = g ` A"
    proof
      show "(\<lambda>fx. g (SOME x. x \<in> A \<and> f x = fx)) ` (f ` A) \<subseteq> g ` A"
      proof
        fix y assume "y \<in> (\<lambda>fx. g (SOME x. x \<in> A \<and> f x = fx)) ` (f ` A)"
        then obtain a where a: "a \<in> A" and y: "y = g (SOME x. x \<in> A \<and> f x = f a)" by auto
        have "(SOME x. x \<in> A \<and> f x = f a) \<in> A"
          using a by (rule_tac someI2) auto
        thus "y \<in> g ` A" using y by auto
      qed
    next
      show "g ` A \<subseteq> (\<lambda>fx. g (SOME x. x \<in> A \<and> f x = fx)) ` (f ` A)"
      proof
        fix y assume "y \<in> g ` A"
        then obtain a where a: "a \<in> A" "g a = y" by auto
        have s: "(SOME x. x \<in> A \<and> f x = f a) \<in> A \<and> f (SOME x. x \<in> A \<and> f x = f a) = f a"
          using a by (rule_tac someI2) auto
        hence "g (SOME x. x \<in> A \<and> f x = f a) = g a" using a assms by blast
        hence "g (SOME x. x \<in> A \<and> f x = f a) = y" using a by simp
        moreover have "f a \<in> f ` A" using a by auto
        ultimately show "y \<in> (\<lambda>fx. g (SOME x. x \<in> A \<and> f x = fx)) ` (f ` A)" by (auto intro: image_eqI)
      qed
    qed
  qed
  thus ?thesis by (rule bij_betw_same_card)
qed

text \<open>B: node count = count of distinct cofactor functions, via atom 4's kernel-equality.\<close>
theorem node_count_eq_cofactor_count:
  assumes "ro_ifex b"
  shows "card ((\<lambda>p. restrict_prefix b p k) ` P)
       = card ((\<lambda>p. (\<lambda>ass. val_ifex b (override ass p k))) ` P)"
proof (rule card_image_eq_of_same_kernel)
  fix p q assume "p \<in> P" "q \<in> P"
  show "(restrict_prefix b p k = restrict_prefix b q k)
      \<longleftrightarrow> ((\<lambda>ass. val_ifex b (override ass p k)) = (\<lambda>ass. val_ifex b (override ass q k)))"
    using restrict_prefix_eq_iff_cofactor_eq[OF assms] by (simp add: fun_eq_iff)
qed

end
