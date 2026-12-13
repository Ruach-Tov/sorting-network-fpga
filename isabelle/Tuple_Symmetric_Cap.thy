theory Tuple_Symmetric_Cap
  imports Tuple_Symmetric_Invariant Pair_Symmetric_Cap
begin

text \<open>R-GENERAL BOX CAP (Iyun; the cost side of Bocher's R-generalization). A tuple-symmetric wire's cofactor at cut k
      factors through the R = G div g class counts (count_res G (r+j*g) p, j<R). So the cofactor family is indexed by an
      R-tuple of counts, each in {0..n} -- an (n+1)^R box. Mechanical R-lift of pair_cofactor_family_le_tight (R=2).\<close>

text \<open>The R-coordinate index of a prefix: the list of its R merge-class counts.\<close>
definition tuple_index :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list" where
  "tuple_index G g r p = map (\<lambda>j. count_res G (r + j * g) p) [0 ..< G div g]"

lemma tuple_index_length: "length (tuple_index G g r p) = G div g"
  by (simp add: tuple_index_def)

text \<open>Two prefixes with equal tuple-index have equal cofactors (unfolding tuple_within_run_symmetric).\<close>
lemma tuple_index_factors:
  assumes ts: "tuple_within_run_symmetric wire k G g r"
      and lp: "length p = k" and lp': "length p' = k"
      and ix: "tuple_index G g r p = tuple_index G g r p'"
  shows "wire_cofactor wire k p = wire_cofactor wire k p'"
proof -
  have "\<forall>j < G div g. count_res G (r + j * g) p = count_res G (r + j * g) p'"
  proof (intro allI impI)
    fix j assume j: "j < G div g"
    have "tuple_index G g r p ! j = tuple_index G g r p' ! j" using ix by simp
    thus "count_res G (r + j * g) p = count_res G (r + j * g) p'"
      using j by (simp add: tuple_index_def)
  qed
  hence "(\<lambda>w. wire (p @ w)) = (\<lambda>w. wire (p' @ w))"
    using ts lp lp' unfolding tuple_within_run_symmetric_def by blast
  thus ?thesis unfolding wire_cofactor_def .
qed

text \<open>The R-tuple index image lies in the box of length-R lists over {0..n} (each count \<le> prefix length \<le> n).\<close>
lemma tuple_index_in_box:
  assumes lp: "length p = k" and kn: "k \<le> n"
  shows "tuple_index G g r p \<in> {xs. length xs = G div g \<and> set xs \<subseteq> {0..n}}"
proof -
  have "length (tuple_index G g r p) = G div g" by (rule tuple_index_length)
  moreover have "set (tuple_index G g r p) \<subseteq> {0..n}"
  proof
    fix c assume "c \<in> set (tuple_index G g r p)"
    then obtain j where "j < G div g" and cj: "c = count_res G (r + j * g) p"
      by (auto simp: tuple_index_def)
    have "count_res G (r + j * g) p \<le> length p"
    proof -
      have "{i. i < length p \<and> i mod G = (r + j*g) \<and> p ! i} \<subseteq> {..<length p}" by auto
      hence "card {i. i < length p \<and> i mod G = (r + j*g) \<and> p ! i} \<le> card {..<length p}"
        by (rule card_mono[OF finite_lessThan])
      thus ?thesis unfolding count_res_def by simp
    qed
    hence "c \<le> n" using cj lp kn by simp
    thus "c \<in> {0..n}" by simp
  qed
  ultimately show ?thesis by simp
qed

text \<open>THE R-BOX CAP: a tuple-symmetric wire's cofactor family at cut k has \<le> (n+1)^R distinct cofactors (R = G div g)
      -- polynomial for bounded R, mechanical R-lift of pair_cofactor_family_le_tight.\<close>
lemma tuple_cofactor_family_le:
  assumes ts: "tuple_within_run_symmetric wire k G g r" and kn: "k \<le> n"
  shows "card (cofactor_family wire n k) \<le> (n + 1) ^ (G div g)"
proof -
  let ?P = "{p::bool list. length p = k \<and> set p \<subseteq> UNIV}"
  let ?box = "{xs. set xs \<subseteq> {0..n} \<and> length xs = G div g}"
  have finP: "finite ?P"
  proof (rule finite_subset)
    show "?P \<subseteq> {p. set p \<subseteq> UNIV \<and> length p = k}" by auto
    show "finite {p::bool list. set p \<subseteq> UNIV \<and> length p = k}"
      by (rule finite_lists_length_eq) (rule finite_UNIV)
  qed
  have fac: "\<And>p p'. p \<in> ?P \<Longrightarrow> p' \<in> ?P \<Longrightarrow> tuple_index G g r p = tuple_index G g r p'
               \<Longrightarrow> wire_cofactor wire k p = wire_cofactor wire k p'"
  proof -
    fix p p' assume "p \<in> ?P" "p' \<in> ?P" and eqx: "tuple_index G g r p = tuple_index G g r p'"
    hence lp: "length p = k" and lp': "length p' = k" by auto
    show "wire_cofactor wire k p = wire_cofactor wire k p'"
      by (rule tuple_index_factors[OF ts lp lp' eqx])
  qed
  have cf: "cofactor_family wire n k = wire_cofactor wire k ` ?P"
    unfolding cofactor_family_def by simp
  have subbox: "tuple_index G g r ` ?P \<subseteq> ?box"
  proof
    fix xs assume "xs \<in> tuple_index G g r ` ?P"
    then obtain p where p: "p \<in> ?P" and xp: "xs = tuple_index G g r p" by auto
    have "tuple_index G g r p \<in> {ys. length ys = G div g \<and> set ys \<subseteq> {0..n}}"
      using tuple_index_in_box[OF _ kn] p by auto
    thus "xs \<in> ?box" using xp by auto
  qed
  have finbox: "finite ?box" by (rule finite_lists_length_eq) simp
  have cardbox: "card ?box = (n + 1) ^ (G div g)"
    using card_lists_length_eq[of "{0..n::nat}" "G div g"] by simp
  have "card (cofactor_family wire n k) = card (wire_cofactor wire k ` ?P)" using cf by simp
  also have "\<dots> \<le> card (tuple_index G g r ` ?P)"
  proof (rule card_image_le_of_factors[where S="?P" and g="wire_cofactor wire k" and h="tuple_index G g r", OF finP])
    fix p p' assume "p \<in> ?P" "p' \<in> ?P" "tuple_index G g r p = tuple_index G g r p'"
    thus "wire_cofactor wire k p = wire_cofactor wire k p'" by (rule fac)
  qed
  also have "\<dots> \<le> card ?box" by (rule card_mono[OF finbox subbox])
  also have "\<dots> = (n + 1) ^ (G div g)" using cardbox .
  finally show ?thesis .
qed

text \<open>R-general cost aggregate: a wire set each of whose wires is tuple-symmetric (at its own G,g,r, with G div g \<le> R)
      has verifier_cost \<le> card wires * n * (n+1)^R -- polynomial for BOUNDED adjacent ratio R. The R-lift of
      pair_verifier_cost_poly_ex.\<close>
theorem tuple_verifier_cost_poly:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n R :: nat
  assumes finw: "finite wires"
      and ts: "\<And>wire k. wire \<in> wires \<Longrightarrow> k \<le> n \<Longrightarrow>
                 \<exists>G g r. G div g \<le> R \<and> tuple_within_run_symmetric wire k G g r"
  shows "verifier_cost wires n \<le> card wires * n * ((n + 1) ^ R)"
proof (rule verifier_cost_poly_aggregate[OF finw])
  fix wire k assume w: "wire \<in> wires" and k: "k < n"
  from ts[OF w less_imp_le[OF k]] obtain G g r
    where Rle: "G div g \<le> R" and tsw: "tuple_within_run_symmetric wire k G g r" by blast
  have "card (cofactor_family wire n k) \<le> (n + 1) ^ (G div g)"
    by (rule tuple_cofactor_family_le[OF tsw less_imp_le[OF k]])
  also have "\<dots> \<le> (n + 1) ^ R" using Rle by (rule power_increasing) simp
  finally show "card (cofactor_family wire n k) \<le> (n + 1) ^ R" .
qed

end
