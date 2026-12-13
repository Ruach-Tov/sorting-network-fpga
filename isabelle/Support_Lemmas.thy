theory Support_Lemmas
  imports Main
begin

text \<open>Pure supporting lemmas adjacent to the width-bound (A) and 1-Lipschitz (B) targets.
      Each is a one-line lattice or metric fact, reusable and target-independent. These do NOT
      prove A or B; they are the pieces those proofs will fold in.\<close>

subsection \<open>min/max monotone in each argument (supports chain-preservation, A)\<close>

text \<open>On booleans, conjunction is min and disjunction is max. Both are monotone in each argument.\<close>

lemma conj_mono: "(a::bool) \<le> a' \<Longrightarrow> b \<le> b' \<Longrightarrow> (a \<and> b) \<le> (a' \<and> b')"
  by (simp add: le_bool_def)

lemma disj_mono: "(a::bool) \<le> a' \<Longrightarrow> b \<le> b' \<Longrightarrow> (a \<or> b) \<le> (a' \<or> b')"
  by (simp add: le_bool_def)

text \<open>min and max on a linear order are monotone in each argument (the general form).\<close>

lemma min_mono2: "(a::'a::linorder) \<le> a' \<Longrightarrow> b \<le> b' \<Longrightarrow> min a b \<le> min a' b'"
  by (rule min.mono)

lemma max_mono2: "(a::'a::linorder) \<le> a' \<Longrightarrow> b \<le> b' \<Longrightarrow> max a b \<le> max a' b'"
  by (rule max.mono)

subsection \<open>Hamming distance and 1-Lipschitz atoms (supports B)\<close>

text \<open>Hamming distance on equal-length boolean lists: the number of positions that differ.\<close>

definition hdist :: "bool list \<Rightarrow> bool list \<Rightarrow> nat" where
  "hdist x y = length (filter (\<lambda>i. x!i \<noteq> y!i) [0..<length x])"

lemma hdist_self: "hdist x x = 0"
  by (simp add: hdist_def)

lemma hdist_sym: "length x = length y \<Longrightarrow> hdist x y = hdist y x"
  by (simp add: hdist_def) (metis (mono_tags, lifting) filter_cong)

text \<open>A pointwise operation that changes at most the positions where inputs differ cannot increase
      Hamming distance: if g agrees wherever x and y agree, then hdist(g-image) \<le> hdist(x,y).
      This is the metric core of "comparators are 1-Lipschitz": the atomic non-expansiveness fact,
      stated purely on lists.\<close>

lemma hdist_mono_pointwise:
  assumes "length x = length y"
      and "\<And>i. i < length x \<Longrightarrow> x!i = y!i \<Longrightarrow> f x ! i = f y ! i"
      and "length (f x) = length x" and "length (f y) = length x"
  shows "hdist (f x) (f y) \<le> hdist x y"
proof -
  have imp: "\<And>i. i \<in> set [0..<length x] \<Longrightarrow> f x ! i \<noteq> f y ! i \<Longrightarrow> x ! i \<noteq> y ! i"
    using assms(2) by auto
  have "filter (\<lambda>i. f x ! i \<noteq> f y ! i) [0..<length x]
          = filter (\<lambda>i. f x ! i \<noteq> f y ! i) (filter (\<lambda>i. x ! i \<noteq> y ! i) [0..<length x])"
    using imp by (metis (mono_tags, lifting) filter_cong filter_filter)
  hence "length (filter (\<lambda>i. f x ! i \<noteq> f y ! i) [0..<length x])
          \<le> length (filter (\<lambda>i. x ! i \<noteq> y ! i) [0..<length x])"
    by (metis length_filter_le)
  thus ?thesis
    unfolding hdist_def by (simp add: assms(3))
qed

subsection \<open>Crude counting bound on level width (supports A, NOT the tent)\<close>

text \<open>The number of distinct cofactor-signatures at a cut is bounded by the number of prefixes
      AND by the number of possible signatures. This is the trivial ceiling, not the tent bound --
      it is true and easy, and it is the frame the tent must sit inside.\<close>

lemma card_image_le_domain:
  "finite A \<Longrightarrow> card (g ` A) \<le> card A"
  by (rule card_image_le)

lemma card_image_le_codomain:
  "finite A \<Longrightarrow> g ` A \<subseteq> B \<Longrightarrow> finite B \<Longrightarrow> card (g ` A) \<le> card B"
  by (meson card_mono)

text \<open>Combined crude width bound: distinct cofactors \<le> min(#prefixes, #signatures).\<close>

lemma level_width_crude:
  assumes "finite P" and "cof ` P \<subseteq> V" and "finite V"
  shows "card (cof ` P) \<le> min (card P) (card V)"
  using assms by (simp add: card_image_le card_mono)

subsection \<open>Sorting a boolean pair is non-expansive (the 2-coordinate crux for cas 1-Lipschitz, B)\<close>

text \<open>The comparator on two booleans replaces (xa, xb) by (xa AND xb, xa OR xb) = (min, max). Counting the
      two coordinates, this never increases the number of positions where two pairs differ. This is the
      atomic non-expansiveness fact underlying "a single comparator is 1-Lipschitz" -- it does NOT prove that
      (which needs the full list decomposition), it is the 2-coordinate core, provable by boolean cases.\<close>

lemma sort_pair_nonexpansive:
  fixes xa xb ya yb :: bool
  shows "(if (xa \<and> xb) \<noteq> (ya \<and> yb) then 1 else 0)
       + (if (xa \<or> xb) \<noteq> (ya \<or> yb) then 1 else 0)
       \<le> (if xa \<noteq> ya then (1::nat) else 0) + (if xb \<noteq> yb then 1 else 0)"
  by (cases xa; cases xb; cases ya; cases yb; simp)


subsection \<open>Hamming distance as a sum of indicators (decomposition tool for cas 1-Lipschitz, B)\<close>

text \<open>hdist counted as a sum of 0/1 indicators over positions -- the form in which position-set
      decomposition and per-coordinate bounds compose. Equivalent to the filter-length definition.\<close>

lemma length_filter_sum: "length (filter P xs) = (\<Sum>x \<leftarrow> xs. if P x then 1 else 0)"
  by (induct xs) auto

lemma hdist_sum:
  "hdist x y = (\<Sum>i \<leftarrow> [0..<length x]. if x!i \<noteq> y!i then 1 else 0)"
  unfolding hdist_def by (rule length_filter_sum)


subsection \<open>A single comparator is 1-Lipschitz (B-sup3) -- assembled from the atoms\<close>

text \<open>The comparator cas a b sets position a to (x!a AND x!b) and b to (x!a OR x!b), leaving all other
      positions fixed. It is NON-EXPANSIVE in Hamming distance: hdist (cas x) (cas y) \<le> hdist x y.
      This is the foundational metric fact -- 1-Lipschitzness of a single comparator -- assembled from
      hdist_sum, list_update, and sort_pair_nonexpansive. It does NOT prove the whole network is
      1-Lipschitz (that is the comparator-list induction); it is the single-comparator base atom.\<close>

definition cas1 :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list" where
  "cas1 a b x = x[a := x!a \<and> x!b, b := x!a \<or> x!b]"

lemma cas1_length: "length (cas1 a b x) = length x"
  by (simp add: cas1_def)

lemma cas1_other:
  "i \<noteq> a \<Longrightarrow> i \<noteq> b \<Longrightarrow> (cas1 a b x) ! i = x ! i"
  by (simp add: cas1_def)

lemma cas1_at_a: "a < length x \<Longrightarrow> a \<noteq> b \<Longrightarrow> (cas1 a b x) ! a = (x!a \<and> x!b)"
  by (simp add: cas1_def)

lemma cas1_at_b: "b < length x \<Longrightarrow> (cas1 a b x) ! b = (x!a \<or> x!b)"
  by (simp add: cas1_def)



lemma sum_list_mono_offset:
  fixes f g :: "nat \<Rightarrow> nat"
  assumes "a < n" and "b < n" and "a \<noteq> b"
      and off: "\<And>i. i < n \<Longrightarrow> i \<noteq> a \<Longrightarrow> i \<noteq> b \<Longrightarrow> f i \<le> g i"
      and pair: "f a + f b \<le> g a + g b"
  shows "(\<Sum>i \<leftarrow> [0..<n]. f i) \<le> (\<Sum>i \<leftarrow> [0..<n]. g i)"
proof -
  have fin: "finite {0..<n}" by simp
  have sl: "\<And>h::nat\<Rightarrow>nat. (\<Sum>i \<leftarrow> [0..<n]. h i) = (\<Sum>i \<in> {0..<n}. h i)"
    by (simp add: interv_sum_list_conv_sum_set_nat)
  have ab: "{a,b} \<subseteq> {0..<n}" using assms by auto
  have ab2: "(\<Sum>i \<in> {a,b}. (h::nat\<Rightarrow>nat) i) = h a + h b" for h
    using assms(3) by simp
  have restf: "(\<Sum>i \<in> {0..<n}. f i) = (\<Sum>i \<in> {0..<n} - {a,b}. f i) + (f a + f b)"
    using ab by (subst sum.subset_diff[of "{a,b}" "{0..<n}" f]) (simp_all add: ab2)
  have restg: "(\<Sum>i \<in> {0..<n}. g i) = (\<Sum>i \<in> {0..<n} - {a,b}. g i) + (g a + g b)"
    using ab by (subst sum.subset_diff[of "{a,b}" "{0..<n}" g]) (simp_all add: ab2)
  have "(\<Sum>i \<in> {0..<n} - {a,b}. f i) \<le> (\<Sum>i \<in> {0..<n} - {a,b}. g i)"
    by (rule sum_mono) (use off in auto)
  hence "(\<Sum>i \<in> {0..<n}. f i) \<le> (\<Sum>i \<in> {0..<n}. g i)"
    using restf restg pair by linarith
  thus ?thesis by (simp add: sl)
qed

text \<open>The main non-expansiveness lemma. Proof: hdist as a sum of per-position indicators (hdist_sum);
      positions other than a, b are unchanged by cas1 (cas1_other), so their indicators are identical;
      the two positions a, b together have their indicator-sum bounded by sort_pair_nonexpansive.\<close>

lemma cas1_1lipschitz:
  assumes "length x = length y" and "a < length x" and "b < length x" and "a \<noteq> b"
  shows "hdist (cas1 a b x) (cas1 a b y) \<le> hdist x y"
proof -
  let ?n = "length x"
  let ?d = "\<lambda>u v i. if u!i \<noteq> v!i then (1::nat) else 0"
  have lx: "length (cas1 a b x) = ?n" and ly: "length (cas1 a b y) = ?n"
    by (simp_all add: cas1_length assms(1))
  \<comment> \<open>after-indicator equals before-indicator off {a,b}, and pointwise \<le> at a and b via the pair bound\<close>
  have off: "\<And>i. i < ?n \<Longrightarrow> i \<noteq> a \<Longrightarrow> i \<noteq> b \<Longrightarrow>
              ?d (cas1 a b x) (cas1 a b y) i = ?d x y i"
    by (simp add: cas1_other)
  \<comment> \<open>sum over all positions splits; only a,b differ, bounded by sort_pair_nonexpansive\<close>
  have key: "?d (cas1 a b x) (cas1 a b y) a + ?d (cas1 a b x) (cas1 a b y) b
             \<le> ?d x y a + ?d x y b"
    using assms cas1_at_a cas1_at_b sort_pair_nonexpansive
    by (simp add: cas1_at_a cas1_at_b assms(1))
  have "hdist (cas1 a b x) (cas1 a b y)
        = (\<Sum>i \<leftarrow> [0..<?n]. ?d (cas1 a b x) (cas1 a b y) i)"
    using lx by (simp add: hdist_sum)
  also have "\<dots> \<le> (\<Sum>i \<leftarrow> [0..<?n]. ?d x y i)"
  proof (rule sum_list_mono_offset)
    show "a < ?n" "b < ?n" "a \<noteq> b" using assms by auto
    show "\<And>i. i < ?n \<Longrightarrow> i \<noteq> a \<Longrightarrow> i \<noteq> b \<Longrightarrow>
            ?d (cas1 a b x) (cas1 a b y) i \<le> ?d x y i" using off by simp
    show "?d (cas1 a b x) (cas1 a b y) a + ?d (cas1 a b x) (cas1 a b y) b
            \<le> ?d x y a + ?d x y b" using key by simp
  qed
  also have "\<dots> = hdist x y" by (simp add: hdist_sum)
  finally show ?thesis .
qed


end
