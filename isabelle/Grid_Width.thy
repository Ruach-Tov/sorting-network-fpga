theory Grid_Width
  imports Main
begin

text \<open>The GRID WIDTH LAW (measurement-free): the max antichain of a p x q product order is at most min(p,q).
      This is the standard product-of-chains fact, and it is the wire-scale analog of the W0 width bound --
      the cofactor family of a run-structured wire is a product order (Bocher's decode), so the number of
      SIMULTANEOUSLY incomparable cofactors (the width, = max antichain) is bounded by the shorter side, even
      when the family SIZE (the product) is large. Pure combinatorics: an antichain projects injectively to
      each coordinate.\<close>

subsection \<open>The product order on index pairs\<close>

definition prod_le :: "nat \<times> nat \<Rightarrow> nat \<times> nat \<Rightarrow> bool" where
  "prod_le a b = (fst a \<le> fst b \<and> snd a \<le> snd b)"

text \<open>An antichain: a set of pairs, pairwise incomparable under prod_le (in both directions).\<close>

definition antichain :: "(nat \<times> nat) set \<Rightarrow> bool" where
  "antichain S = (\<forall>a \<in> S. \<forall>b \<in> S. prod_le a b \<longrightarrow> a = b)"

text \<open>prod_le is a partial order (reflexive, antisymmetric, transitive); on an antichain the only comparable
      pairs are equal ones. Stating antichain via one direction (prod_le a b => a = b) is the standard form for
      a partial order and is what the projections need.\<close>

subsection \<open>An antichain projects injectively to each coordinate\<close>

text \<open>If two antichain elements share a first coordinate, they are comparable (ordered by the second
      coordinate), hence equal. So projection to the first coordinate is injective on the antichain.\<close>

lemma antichain_fst_inj:
  assumes "antichain S"
  shows "inj_on fst S"
proof (rule inj_onI)
  fix a b assume aS: "a \<in> S" and bS: "b \<in> S" and eqf: "fst a = fst b"
  show "a = b"
  proof (cases "snd a \<le> snd b")
    case True
    hence "prod_le a b" using eqf by (simp add: prod_le_def)
    thus ?thesis using assms aS bS unfolding antichain_def by blast
  next
    case False
    hence "prod_le b a" using eqf by (simp add: prod_le_def)
    thus ?thesis using assms aS bS unfolding antichain_def by blast
  qed
qed

text \<open>Symmetrically, projection to the second coordinate is injective on the antichain.\<close>

lemma antichain_snd_inj:
  assumes "antichain S"
  shows "inj_on snd S"
proof (rule inj_onI)
  fix a b assume aS: "a \<in> S" and bS: "b \<in> S" and eqs: "snd a = snd b"
  show "a = b"
  proof (cases "fst a \<le> fst b")
    case True
    hence "prod_le a b" using eqs by (simp add: prod_le_def)
    thus ?thesis using assms aS bS unfolding antichain_def by blast
  next
    case False
    hence "prod_le b a" using eqs by (simp add: prod_le_def)
    thus ?thesis using assms aS bS unfolding antichain_def by blast
  qed
qed

subsection \<open>The width bound: antichain in the p x q grid has size \<le> min(p,q)\<close>

text \<open>An antichain confined to {0..<p} x {0..<q} injects (via fst) into {0..<p}, so has at most p elements;
      symmetrically at most q; hence at most min(p,q). This is the grid WIDTH law.\<close>

theorem grid_antichain_le_min:
  assumes "antichain S"
      and "S \<subseteq> {0..<p} \<times> {0..<q}"
    shows "card S \<le> min p q"
proof -
  have finS: "finite S"
    using assms(2) by (rule finite_subset) simp
  \<comment> \<open>project to first coordinate: injective, image in {0..<p}\<close>
  have "card S = card (fst ` S)"
    using antichain_fst_inj[OF assms(1)] by (simp add: card_image)
  moreover have "fst ` S \<subseteq> {0..<p}" using assms(2) by auto
  ultimately have le_p: "card S \<le> p"
    using card_mono[of "{0..<p}" "fst ` S"] by simp
  \<comment> \<open>project to second coordinate: injective, image in {0..<q}\<close>
  have "card S = card (snd ` S)"
    using antichain_snd_inj[OF assms(1)] by (simp add: card_image)
  moreover have "snd ` S \<subseteq> {0..<q}" using assms(2) by auto
  ultimately have le_q: "card S \<le> q"
    using card_mono[of "{0..<q}" "snd ` S"] by simp
  from le_p le_q show ?thesis by simp
qed

text \<open>Corollary in the (p+1) x (q+1) form matching the cofactor grid (levels 0..p, 0..q): an antichain of
      cofactors indexed by run-thresholds has size \<le> min(p+1, q+1). This is the wire-scale W0 analog: the
      SIMULTANEOUS defect (incomparable cofactors coexisting) is bounded by the shorter run side, even when
      the family size (p+1)(q+1) is large.\<close>

corollary grid_antichain_le_min_plus1:
  assumes "antichain S"
      and "S \<subseteq> {0..p} \<times> {0..q}"
    shows "card S \<le> min (p + 1) (q + 1)"
proof -
  have sub: "S \<subseteq> {0..<p+1} \<times> {0..<q+1}"
  proof
    fix x assume "x \<in> S"
    with assms(2) have "fst x \<in> {0..p}" "snd x \<in> {0..q}" by auto
    hence "fst x < p + 1" "snd x < q + 1" by auto
    thus "x \<in> {0..<p+1} \<times> {0..<q+1}" by (cases x) auto
  qed
  from grid_antichain_le_min[OF assms(1) sub] show ?thesis by simp
qed

subsection \<open>The GRID SIZE LAW: a cofactor family that is a grid image has size \<le> (p+1)(q+1)\<close>

text \<open>Bocher's decode: each cofactor of a run-structured wire is a lattice polynomial A_a \<squnion> B_b in the two
      run-threshold families, with a \<in> {0..p} (p+1 A-levels) and b \<in> {0..q} (q+1 B-levels). So the cofactor
      family V is the IMAGE of the grid {0..p} \<times> {0..q} under the join map g (a,b) = A_a \<squnion> B_b. The SIZE
      bound is then immediate: the image of a set of size (p+1)(q+1) has at most that many elements. This is the
      SIZE half of the size-vs-width split (the WIDTH half is grid_antichain_le_min_plus1). Together, FOR A
      FAMILY THAT IS A GRID IMAGE, size \<le> (p+1)(q+1) and width (max antichain) \<le> min(p+1,q+1). These are
      CONDITIONAL theorems: the hypothesis "V is a grid image / a single-join family" is NOT proved to hold for
      all wires (it does not -- see Grid_Image). The runtime does NOT rest on this sharp size law; it rests on
      the universal monotone-grid-function bound (card_MonoGridSet_le). This grid size law is retained as a
      sharp CONDITIONAL result, not a load-bearing step.\<close>

theorem grid_image_card_le:
  assumes "V = (\<lambda>(a,b). g a b) ` ({0..p} \<times> {0..q})"
  shows "card V \<le> (p + 1) * (q + 1)"
proof -
  have fin: "finite ({0..p} \<times> {0..q})" by simp
  have "card V = card ((\<lambda>(a,b). g a b) ` ({0..p} \<times> {0..q}))" using assms by simp
  also have "\<dots> \<le> card ({0..p} \<times> {0..q})" using fin by (rule card_image_le)
  finally have "card V \<le> card ({0..p} \<times> {0..q})" .
  also have "\<dots> = (p + 1) * (q + 1)"
    by (simp add: card_cartesian_product)
  finally show ?thesis .
qed

text \<open>The two grid laws combined, as the structural characterization of a run-structured cofactor family:
      SIZE \<le> (p+1)(q+1) [drives runtime mass] AND WIDTH \<le> min(p+1,q+1) [the simultaneous defect / W0 analog].
      A family can be large in size (product) yet small in width (min) -- the size-vs-width split, both halves
      now derived and machine-checked, no measurement.\<close>

theorem grid_size_and_width:
  assumes size_img: "V = (\<lambda>(a,b). g a b) ` ({0..p} \<times> {0..q})"
      and width_ac: "antichain S" and width_sub: "S \<subseteq> {0..p} \<times> {0..q}"
  shows "card V \<le> (p + 1) * (q + 1) \<and> card S \<le> min (p + 1) (q + 1)"
  using grid_image_card_le[OF size_img] grid_antichain_le_min_plus1[OF width_ac width_sub]
  by blast

end
