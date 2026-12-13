theory Residual_Surjective
  imports Main
begin

text \<open>The SURJECTIVITY under the kernel argument (Mavdil: name it, do not leave implicit).
      For k <= n, mapping an assignment over the residual indices [k..<n] reaches EVERY
      length-(n-k) bool list. This is why two ass-cofactors agree iff their residual thresholds
      agree on all length-(n-k) lists -- the residual assignments are unconstrained.

      For any target list ys of length n-k, the assignment (\<lambda>i. ys ! (i - k)) maps [k..<n]
      onto ys.\<close>

lemma map_residual_surjective:
  assumes "k \<le> n" and "length ys = n - k"
  shows "\<exists>ass. map ass [k..<n] = ys"
proof
  let ?ass = "\<lambda>i. ys ! (i - k)"
  show "map ?ass [k..<n] = ys"
  proof (rule nth_equalityI)
    show "length (map ?ass [k..<n]) = length ys" using assms by simp
  next
    fix i assume "i < length (map ?ass [k..<n])"
    hence i: "i < n - k" using assms by simp
    have "map ?ass [k..<n] ! i = ?ass ([k..<n] ! i)" using i by simp
    also have "[k..<n] ! i = k + i" using i by simp
    also have "?ass (k + i) = ys ! i" by simp
    finally show "map ?ass [k..<n] ! i = ys ! i" .
  qed
qed

text \<open>Consequence: the image of (\<lambda>ass. map ass [k..<n]) is EVERY length-(n-k) list. So a property
      holding for all (map ass [k..<n]) holds for all length-(n-k) lists, and vice versa -- the
      residual assignments are unconstrained.\<close>

lemma residual_image_is_all_lists:
  assumes "k \<le> n"
  shows "(\<lambda>ass. map ass [k..<n]) ` UNIV = {ys. length ys = n - k}"
proof
  show "(\<lambda>ass. map ass [k..<n]) ` UNIV \<subseteq> {ys. length ys = n - k}"
    using assms by auto
next
  show "{ys. length ys = n - k} \<subseteq> (\<lambda>ass. map ass [k..<n]) ` UNIV"
  proof
    fix ys assume "ys \<in> {ys. length ys = n - k}"
    hence "length ys = n - k" by simp
    then obtain ass where "map ass [k..<n] = ys"
      using map_residual_surjective[OF assms] by blast
    thus "ys \<in> (\<lambda>ass. map ass [k..<n]) ` UNIV" by auto
  qed
qed

end
