theory Tent_Preliminaries
  imports Main
begin

text \<open>Preliminaries supporting the TENT / width bound (A): distinct cofactors of a sorting-network
      wire at a cut are bounded. The strategy: a sorted 0/1 vector's j-th position is a THRESHOLD of
      the input popcount (the 0-1 principle core), and a threshold's cofactor over a k-prefix depends
      only on the prefix popcount, which ranges over 0..k -- so distinct cofactors \<le> k+1. This file
      derives the sorted-position-is-threshold preliminary (A2) abstractly; the popcount-collapse arm
      (A1) is already proved in E_Popcount_Collapse. These are the pieces the tent folds in.\<close>

subsection \<open>The count of ones (align with the corpus count_true)\<close>

definition count_true :: "bool list \<Rightarrow> nat" where
  "count_true xs = length (filter id xs)"

lemma count_true_le_length: "count_true xs \<le> length xs"
  unfolding count_true_def by (rule length_filter_le)

subsection \<open>The threshold predicate on a boolean vector's popcount\<close>

text \<open>thr t x holds iff the vector x has at least t ones. On sorted 0/1 vectors this is exactly the
      value at a fixed position -- the 0-1 principle. thr depends on x ONLY through count_true x.\<close>

definition thr :: "nat \<Rightarrow> bool list \<Rightarrow> bool" where
  "thr t x = (t \<le> count_true x)"

lemma thr_popcount_only:
  "count_true x = count_true y \<Longrightarrow> thr t x = thr t y"
  by (simp add: thr_def)

subsection \<open>A sorted boolean vector is a run of Falses then a run of Trues (the 0-1 normal form)\<close>

text \<open>A boolean list sorted in nondecreasing order (False < True) has all its Trues at the end.
      Its j-th entry (from the top) is 1 iff there are more than j positions above it holding 1 --
      i.e. iff count_true \<ge> (a position-dependent threshold). This is the shape that makes a sorted
      output wire a threshold of the popcount.\<close>

lemma sorted_bool_is_run:
  assumes "sorted xs"
  shows "\<exists>i \<le> length xs. xs = replicate i False @ replicate (length xs - i) True"
proof -
  let ?i = "length (filter (\<lambda>b. \<not> b) xs)"
  have "sorted xs \<longrightarrow> xs = replicate (length (filter Not xs)) False
                        @ replicate (length xs - length (filter Not xs)) True"
  proof (induct xs)
    case Nil show ?case by simp
  next
    case (Cons a xs)
    show ?case
    proof
      assume s: "sorted (a # xs)"
      hence sx: "sorted xs" by simp
      show "a # xs = replicate (length (filter Not (a # xs))) False
                     @ replicate (length (a # xs) - length (filter Not (a # xs))) True"
      proof (cases a)
        case True
        \<comment> \<open>if the head is True, sortedness forces every later entry True\<close>
        have "\<forall>b \<in> set xs. b" using s True by (simp add: sorted_wrt_append) auto
        hence allT: "filter Not xs = []" by (induct xs) auto
        have allTrue: "\<forall>y \<in> set xs. y = True"
          using allT by (auto simp: filter_empty_conv)
        have "xs = replicate (length xs) True"
          using replicate_length_same[of xs True] allTrue by auto
        thus ?thesis using True allT by simp
      next
        case False
        have "a # xs = a # (replicate (length (filter Not xs)) False
                            @ replicate (length xs - length (filter Not xs)) True)"
          using Cons.hyps sx by blast
        also have "\<dots> = replicate (Suc (length (filter Not xs))) False
                        @ replicate (length xs - length (filter Not xs)) True"
          using False by simp
        finally show ?thesis using False by (simp add: le_diff_conv)
      qed
    qed
  qed
  hence "xs = replicate ?i False @ replicate (length xs - ?i) True" using assms by simp
  moreover have "?i \<le> length xs" by (simp add: length_filter_le)
  ultimately show ?thesis by blast
qed

text \<open>L2b combinatorial core (offered for the sortedness=>symmetry step): a sorted bool list is DETERMINED by its
      length and popcount -- two sorted bool lists of equal length and equal count_true are EQUAL. This is the
      pointwise core Bocher's L2b upgrade leans on: after a phase sorts each residue class, the class is pinned by
      its popcount, so equal per-class popcounts force equal (sorted) classes, hence equal effective input, hence
      equal cofactor -- which is within_run_symmetric. This lemma is the network-independent half; the
      network-dependent half (each class IS sorted after the phase) is Bocher's per-class insertion-sort
      correctness.\<close>

lemma sorted_bool_eq_of_count:
  assumes "sorted xs" and "sorted ys"
      and "length xs = length ys" and "count_true xs = count_true ys"
  shows "xs = ys"
proof -
  obtain i where i: "i \<le> length xs" "xs = replicate i False @ replicate (length xs - i) True"
    using sorted_bool_is_run[OF assms(1)] by blast
  obtain j where j: "j \<le> length ys" "ys = replicate j False @ replicate (length ys - j) True"
    using sorted_bool_is_run[OF assms(2)] by blast
  \<comment> \<open>the count of Trues equals (length - number of leading Falses)\<close>
  have cx: "count_true xs = length xs - i"
    unfolding count_true_def by (subst i(2)) simp
  moreover have cy: "count_true ys = length ys - j"
    unfolding count_true_def by (subst j(2)) simp
  ultimately have "length xs - i = length ys - j" using assms(4) by simp
  hence "i = j" using i j assms(3) by simp
  thus ?thesis using i j assms(3) by simp
qed


subsection \<open>Sorted position value is a threshold of the popcount (A2, the load-bearing preliminary)\<close>

text \<open>In the sorted run replicate i False @ replicate (len-i) True, position p (0-indexed) holds True
      iff p \<ge> i, i.e. iff (len - count_true) \<le> p, i.e. iff count_true \<ge> len - p. So the value at a
      fixed position p is thr (len - p) of the popcount -- a THRESHOLD. This is the 0-1-principle core:
      each output wire of a sorting network is a threshold of the input popcount.\<close>

lemma sorted_position_is_threshold:
  assumes "sorted xs" and "p < length xs"
  shows "xs ! p = (length xs - p \<le> count_true xs)"
proof -
  obtain i where i: "i \<le> length xs"
    and xs: "xs = replicate i False @ replicate (length xs - i) True"
    using sorted_bool_is_run[OF assms(1)] by blast
  have ct: "count_true xs = length xs - i"
  proof -
    have "count_true xs = length (filter id (replicate i False @ replicate (length xs - i) True))"
      unfolding count_true_def using xs by simp
    also have "\<dots> = length (filter id (replicate i False)) + length (filter id (replicate (length xs - i) True))"
      by simp
    also have "\<dots> = length xs - i" by (simp add: filter_replicate)
    finally show ?thesis .
  qed
  have "xs ! p = (i \<le> p)"
  proof -
    have "xs ! p = (replicate i False @ replicate (length xs - i) True) ! p"
      using xs by simp
    also have "\<dots> = (i \<le> p)"
      using assms(2) i by (auto simp: nth_append)
    finally show ?thesis .
  qed
  also have "(i \<le> p) = (length xs - p \<le> count_true xs)"
    using ct i assms(2) by linarith
  finally show ?thesis .
qed

text \<open>Consequence: the sorted value at position p is thr (length xs - p) applied to xs, and by
      thr_popcount_only it depends on xs only through count_true xs. So the map "prefix popcount \<mapsto>
      output-wire value" is well-defined, and as the prefix popcount ranges over 0..k the number of
      distinct cofactors is at most k+1 (the popcount arm of the tent, discharged against A1 in
      E_Popcount_Collapse).\<close>

lemma sorted_position_eq_thr:
  assumes "sorted xs" and "p < length xs"
  shows "xs ! p = thr (length xs - p) xs"
  using sorted_position_is_threshold[OF assms] by (simp add: thr_def)

subsection \<open>count_true splits over append (popcount is additive over the cut)\<close>

lemma count_true_append: "count_true (p @ w) = count_true p + count_true w"
  by (simp add: count_true_def)

subsection \<open>(A) THE TENT, k+1 arm: a sorted wire has at most k+1 distinct cofactors over a k-prefix\<close>

text \<open>The cofactor of the sorted output wire at position pos, for a length-k prefix p, is the function
      taking a length-(n-k) suffix w to the wire's value on p @ w, i.e. thr (n - pos) (p @ w). By A2 +
      additivity of count_true, this value depends on the prefix p ONLY through count_true p. Since
      count_true p ranges over 0..k as p varies over length-k prefixes, the set of distinct cofactors
      is the image of a map factoring through count_true p, hence has at most k+1 elements. This is the
      k+1 arm of the tent -- DERIVED (no measurement), assembling A2 with popcount additivity.\<close>

definition cofactor :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (bool list \<Rightarrow> bool)" where
  "cofactor n pos k p = (\<lambda>w. thr (n - pos) (p @ w))"

text \<open>The cofactor depends on the prefix only through its popcount (the collapse).\<close>

lemma cofactor_popcount_only:
  assumes "count_true p = count_true q"
  shows "cofactor n pos k p = cofactor n pos k q"
proof
  fix w
  have "thr (n - pos) (p @ w) = thr (n - pos) (q @ w)"
    unfolding thr_def using assms by (simp add: count_true_append)
  thus "cofactor n pos k p w = cofactor n pos k q w"
    by (simp add: cofactor_def)
qed

text \<open>Therefore the set of cofactors over length-k prefixes is the image of the popcount-indexed
      family, whose index set is {0..k}.\<close>

theorem tent_kplus1_arm:
  fixes n pos k :: nat
  defines "prefixes \<equiv> {p. length p = k}"
  shows "cofactor n pos k ` prefixes \<subseteq> (\<lambda>j. cofactor n pos k (replicate j True @ replicate (k - j) False)) ` {..k}"
proof
  fix c assume "c \<in> cofactor n pos k ` prefixes"
  then obtain p where p: "length p = k" and c: "c = cofactor n pos k p"
    unfolding prefixes_def by auto
  let ?j = "count_true p"
  have jk: "?j \<le> k" using p count_true_le_length[of p] by simp
  let ?pj = "replicate ?j True @ replicate (k - ?j) False"
  have "count_true ?pj = ?j"
    using jk by (simp add: count_true_def)
  hence "cofactor n pos k p = cofactor n pos k ?pj"
    by (rule cofactor_popcount_only[symmetric])
  hence "c = cofactor n pos k ?pj" using c by simp
  moreover have "?j \<in> {..k}" using jk by simp
  ultimately show "c \<in> (\<lambda>j. cofactor n pos k (replicate j True @ replicate (k - j) False)) ` {..k}"
    by auto
qed

corollary tent_kplus1_card:
  fixes n pos k :: nat
  shows "card (cofactor n pos k ` {p. length p = k}) \<le> k + 1"
proof -
  have "card (cofactor n pos k ` {p. length p = k})
          \<le> card ((\<lambda>j. cofactor n pos k (replicate j True @ replicate (k - j) False)) ` {..k})"
    using tent_kplus1_arm[of n pos k] by (simp add: card_mono)
  also have "\<dots> \<le> card {..k}" by (rule card_image_le) simp
  also have "\<dots> = k + 1" by simp
  finally show ?thesis .
qed


subsection \<open>(A) THE TENT, m+2 arm: at most m+2 distinct cofactors over an m-suffix\<close>

text \<open>Dual to the k+1 arm. The cofactor cof(p) = (w \<mapsto> thr (n-pos) (p @ w)) is, as a function of the
      length-m suffix w, a THRESHOLD on count_true w: its value is (count_true w \<ge> (n-pos) - count_true p).
      Over count_true w \<in> {0..m}, such a threshold is determined by its effective value clamped to {0..m+1}
      (0 = always True, m+1 = always False, 1..m = proper thresholds). So the cofactor is determined by the
      clamped effective threshold e(p) \<in> {0..m+1}, a set of size m+2 -- the m+2 arm. Here the suffixes all
      have length m and prefixes length k, with the wire on n = k+m wires.\<close>

definition eff_thr :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat" where
  "eff_thr n pos m p = min (Suc m) ((n - pos) - count_true p)"

text \<open>Cofactors over suffixes of length m depend on the prefix only through eff_thr, PROVIDED the suffix
      length is m (so count_true w ranges 0..m and the clamp at Suc m collapses the all-False case). We state
      the collapse for suffixes of length m.\<close>

lemma cofactor_eff_thr_only:
  assumes "eff_thr n pos m p = eff_thr n pos m q"
  shows "\<forall>w::bool list. length w = m \<longrightarrow> cofactor n pos k p w = cofactor n pos k q w"
proof (intro allI impI)
  fix w::"bool list" assume w: "length w = m"
  have cw: "count_true w \<le> m" using w count_true_le_length[of w] by simp
  have "cofactor n pos k p w = ((n - pos) \<le> count_true p + count_true w)"
    by (simp add: cofactor_def thr_def count_true_append)
  also have "\<dots> = ((n - pos) - count_true p \<le> count_true w)" by linarith
  also have "\<dots> = (min (Suc m) ((n - pos) - count_true p) \<le> count_true w)"
    using cw by linarith
  also have "\<dots> = (min (Suc m) ((n - pos) - count_true q) \<le> count_true w)"
    using assms by (simp add: eff_thr_def)
  also have "\<dots> = ((n - pos) - count_true q \<le> count_true w)" using cw by linarith
  also have "\<dots> = ((n - pos) \<le> count_true q + count_true w)" by linarith
  also have "\<dots> = cofactor n pos k q w"
    by (simp add: cofactor_def thr_def count_true_append)
  finally show "cofactor n pos k p w = cofactor n pos k q w" .
qed

text \<open>Restricting cofactors to length-m suffixes (the relevant domain), the cofactor map factors through
      eff_thr, whose range is {0..Suc m} of size m+2.\<close>

definition cofactor_m :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (bool list \<Rightarrow> bool)" where
  "cofactor_m n pos k m p = (\<lambda>w. if length w = m then cofactor n pos k p w else False)"

lemma cofactor_m_eff_thr_only:
  assumes "eff_thr n pos m p = eff_thr n pos m q"
  shows "cofactor_m n pos k m p = cofactor_m n pos k m q"
  unfolding cofactor_m_def using cofactor_eff_thr_only[OF assms] by auto

theorem tent_mplus2_card:
  fixes n pos k m :: nat
  shows "card (cofactor_m n pos k m ` P) \<le> m + 2"
proof -
  have "cofactor_m n pos k m ` P
          \<subseteq> (\<lambda>e. SOME c. \<exists>p. eff_thr n pos m p = e \<and> c = cofactor_m n pos k m p) ` {..Suc m}"
  proof
    fix c assume "c \<in> cofactor_m n pos k m ` P"
    then obtain p where c: "c = cofactor_m n pos k m p" by auto
    let ?e = "eff_thr n pos m p"
    have "?e \<le> Suc m" by (simp add: eff_thr_def)
    moreover have "cofactor_m n pos k m p
                     = (SOME c. \<exists>p'. eff_thr n pos m p' = ?e \<and> c = cofactor_m n pos k m p')"
    proof (rule some_equality[symmetric])
      show "\<exists>p'. eff_thr n pos m p' = ?e \<and> cofactor_m n pos k m p = cofactor_m n pos k m p'"
        by (rule exI[of _ p]) simp
    next
      fix c' assume "\<exists>p'. eff_thr n pos m p' = ?e \<and> c' = cofactor_m n pos k m p'"
      then obtain p' where "eff_thr n pos m p' = ?e" and "c' = cofactor_m n pos k m p'" by blast
      thus "c' = cofactor_m n pos k m p"
        using cofactor_m_eff_thr_only by metis
    qed
    ultimately show "c \<in> (\<lambda>e. SOME c. \<exists>p. eff_thr n pos m p = e \<and> c = cofactor_m n pos k m p) ` {..Suc m}"
      using c by auto
  qed
  hence "card (cofactor_m n pos k m ` P) \<le> card {..Suc m}"
    by (meson card_mono finite_atMost surj_card_le)
  also have "\<dots> = m + 2" by simp
  finally show ?thesis .
qed

subsection \<open>(A) THE FULL TENT SHAPE: min(k+1, m+2)\<close>

text \<open>Combining the two arms: over length-k prefixes the sorted-wire cofactor count is at most k+1 (popcount
      arm), and over length-m suffixes at most m+2 (threshold arm). Taking the tighter bound gives the tent.\<close>

theorem tent_shape:
  fixes n pos k m :: nat
  shows "card (cofactor n pos k ` {p. length p = k}) \<le> k + 1
       \<and> card (cofactor_m n pos k m ` P) \<le> m + 2"
  using tent_kplus1_card tent_mplus2_card by blast


subsection \<open>(L1 / the additive-width core) A symmetric wire has the tent bound width \<le> deps + 2\<close>

text \<open>A wire function is SYMMETRIC if it depends on its inputs only through their popcount (count_true).
      A rank function of internally-sorted runs is symmetric in this sense. For a symmetric function the
      cofactor over a prefix depends only on the prefix popcount (as in cofactor_popcount_only), so the
      tent bound applies DIRECTLY: distinct cofactors \<le> min(k+1, m+2). This is L1 of the additive width
      law -- the symmetric baseline; the "modulo one boundary" perturbation adds O(1) on top (network side).\<close>

definition symmetric_fn :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "symmetric_fn f = (\<forall>x y. count_true x = count_true y \<longrightarrow> length x = length y \<longrightarrow> f x = f y)"

text \<open>NON-VACUITY of the symmetric (a=0) class: every threshold function thr t is symmetric_fn. thr t x depends
      on x only through count_true x (thr t x = t \<le> count_true x), so equal-popcount inputs give equal output.
      This exhibits a build-verified, non-trivial (input-reading) member of the symmetric class -- the class the
      a=0 runtime bound applies to is inhabited, not empty. The sorted outputs of any sorting network are exactly
      these thresholds (the i-th output is thr (n-i)), so the class contains the wires we care about at the
      output.\<close>

lemma thr_is_symmetric_fn: "symmetric_fn (thr t)"
  unfolding symmetric_fn_def thr_def by simp

lemma symmetric_fn_nonvacuous: "\<exists>f. symmetric_fn f \<and> (\<exists>x y. f x \<noteq> f y)"
proof -
  have "symmetric_fn (thr 1)" by (rule thr_is_symmetric_fn)
  moreover have "thr 1 [True] \<noteq> thr 1 [False]" by (simp add: thr_def count_true_def)
  ultimately show ?thesis by blast
qed

text \<open>For a symmetric function, two prefixes of equal popcount give the same cofactor (the residual
      suffix-function), because f(p@w) depends on count_true(p@w) = count_true p + count_true w, hence on
      the prefix only through count_true p.\<close>

lemma symmetric_cofactor_popcount_only:
  assumes "symmetric_fn f"
      and "count_true p = count_true q" and "length p = length q"
  shows "(\<lambda>w. f (p @ w)) = (\<lambda>w. f (q @ w))"
proof
  fix w
  have "count_true (p @ w) = count_true (q @ w)"
    using assms(2) by (simp add: count_true_append)
  moreover have "length (p @ w) = length (q @ w)"
    using assms(3) by simp
  ultimately show "f (p @ w) = f (q @ w)"
    using assms(1) unfolding symmetric_fn_def by blast
qed

text \<open>Hence the cofactor set of a symmetric function over length-k prefixes injects into the popcount-
      indexed family over {0..k}, so it has at most k+1 elements -- the k+1 arm of the tent for symmetric
      wires, proved directly from symmetry (no threshold assumption, just popcount-invariance).\<close>

theorem symmetric_width_kplus1:
  fixes f :: "bool list \<Rightarrow> bool" and k :: nat
  assumes "symmetric_fn f"
  shows "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k})
           \<le> card ((\<lambda>j. \<lambda>w. f ((replicate j True @ replicate (k - j) False) @ w)) ` {..k})"
proof (rule card_mono)
  show "finite ((\<lambda>j. \<lambda>w. f ((replicate j True @ replicate (k - j) False) @ w)) ` {..k})" by simp
  show "(\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k}
          \<subseteq> (\<lambda>j. \<lambda>w. f ((replicate j True @ replicate (k - j) False) @ w)) ` {..k}"
  proof
    fix c assume "c \<in> (\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k}"
    then obtain p where p: "length p = k" and c: "c = (\<lambda>w. f (p @ w))" by auto
    let ?j = "count_true p"
    have jk: "?j \<le> k" using p count_true_le_length[of p] by simp
    let ?pj = "replicate ?j True @ replicate (k - ?j) False"
    have "count_true ?pj = ?j" using jk by (simp add: count_true_def)
    moreover have "length ?pj = k" using jk by simp
    ultimately have "(\<lambda>w. f (p @ w)) = (\<lambda>w. f (?pj @ w))"
      using symmetric_cofactor_popcount_only[OF assms, of p ?pj] p by simp
    hence "c = (\<lambda>w. f (?pj @ w))" using c by simp
    moreover have "?j \<in> {..k}" using jk by simp
    ultimately show "c \<in> (\<lambda>j. \<lambda>w. f ((replicate j True @ replicate (k - j) False) @ w)) ` {..k}"
      by auto
  qed
qed

corollary symmetric_width_le:
  assumes "symmetric_fn f"
  shows "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k}) \<le> k + 1"
proof -
  have "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k})
          \<le> card ((\<lambda>j. \<lambda>w. f ((replicate j True @ replicate (k - j) False) @ w)) ` {..k})"
    by (rule symmetric_width_kplus1[OF assms])
  also have "\<dots> \<le> card {..k}" by (rule card_image_le) simp
  also have "\<dots> = k + 1" by simp
  finally show ?thesis .
qed


subsection \<open>(The GRADED width theorem, Bocher) width \<le> \<Sum> over weight-levels of (per-level cofactors)\<close>

text \<open>The cofactor set over length-k prefixes is COVERED by the k+1 weight-levels: prefixes grouped by
      popcount j \<in> {0..k}. The width (card of the whole cofactor set) is at most the sum over levels of
      the per-level cofactor counts. Writing the per-level asymmetry a_j = (per-level cofactors) - 1
      (a_j = 0 iff level j is symmetric), width \<le> \<Sum>_j (a_j + 1) = (k+1) + A, A = \<Sum> a_j. This is
      exact by construction (card of a union \<le> sum of card of parts) and subsumes symmetric_width_le
      (the A = 0 case, every level a singleton). The content of the additive width law then moves entirely
      into bounding A per family -- Bocher's graded measure.\<close>

text \<open>Level j cofactor set: cofactors coming from prefixes of length k and popcount exactly j.\<close>

definition level_cofset :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool list \<Rightarrow> bool) set" where
  "level_cofset f k j = (\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k \<and> count_true p = j}"

text \<open>The whole cofactor set is the union of the level cofactor sets over j \<in> {0..k}: every length-k
      prefix has a popcount in {0..k}.\<close>

lemma cofset_eq_Union_levels:
  "(\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k}
     = (\<Union>j\<le>k. level_cofset f k j)"
proof -
  have "{p::bool list. length p = k} = (\<Union>j\<le>k. {p. length p = k \<and> count_true p = j})"
    using count_true_le_length by fastforce
  thus ?thesis by (auto simp: level_cofset_def)
qed

text \<open>Hence the width is at most the sum over levels of the per-level cofactor counts.\<close>

theorem width_le_sum_levels:
  "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k})
     \<le> (\<Sum>j\<le>k. card (level_cofset f k j))"
proof -
  have finpref: "finite {p::bool list. length p = k \<and> count_true p = j}" for j
  proof (rule finite_subset)
    show "{p::bool list. length p = k \<and> count_true p = j} \<subseteq> {xs. set xs \<subseteq> UNIV \<and> length xs = k}" by auto
    show "finite {xs::bool list. set xs \<subseteq> UNIV \<and> length xs = k}" by (rule finite_lists_length_eq) simp
  qed
  have fin: "\<And>j. finite (level_cofset f k j)"
    unfolding level_cofset_def using finpref by (rule finite_imageI)
  have "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k})
          = card (\<Union>j\<le>k. level_cofset f k j)"
    by (simp add: cofset_eq_Union_levels)
  also have "\<dots> \<le> (\<Sum>j\<le>k. card (level_cofset f k j))"
    by (rule card_UN_le) simp
  finally show ?thesis .
qed

text \<open>The symmetric case recovered: if f is symmetric then each level is a SINGLETON (all equal-popcount
      prefixes give the same cofactor), so each per-level count is \<le> 1, and the sum is \<le> k+1. This
      re-derives symmetric_width_le through the graded decomposition, confirming a_j = 0 for symmetric f.\<close>

lemma symmetric_level_singleton:
  assumes "symmetric_fn f" and "j \<le> k"
  shows "card (level_cofset f k j) \<le> 1"
proof -
  have "\<And>c c'. c \<in> level_cofset f k j \<Longrightarrow> c' \<in> level_cofset f k j \<Longrightarrow> c = c'"
  proof -
    fix c c' assume "c \<in> level_cofset f k j" and "c' \<in> level_cofset f k j"
    then obtain p q where p: "length p = k" "count_true p = j" "c = (\<lambda>w. f (p @ w))"
      and q: "length q = k" "count_true q = j" "c' = (\<lambda>w. f (q @ w))"
      by (auto simp: level_cofset_def)
    have "count_true p = count_true q" using p q by simp
    hence "(\<lambda>w. f (p @ w)) = (\<lambda>w. f (q @ w))"
      using symmetric_cofactor_popcount_only[OF assms(1)] p q by simp
    thus "c = c'" using p q by simp
  qed
  hence alleq: "\<forall>c \<in> level_cofset f k j. \<forall>c' \<in> level_cofset f k j. c = c'" by blast
  have finlev: "finite (level_cofset f k j)"
  proof (rule finite_subset)
    show "level_cofset f k j \<subseteq> (\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k}"
      by (auto simp: level_cofset_def)
    have "finite {p::bool list. length p = k}"
    proof (rule finite_subset)
      show "{p::bool list. length p = k} \<subseteq> {xs. set xs \<subseteq> UNIV \<and> length xs = k}" by auto
      show "finite {xs::bool list. set xs \<subseteq> UNIV \<and> length xs = k}" by (rule finite_lists_length_eq) simp
    qed
    thus "finite ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k})" by (rule finite_imageI)
  qed
  show ?thesis using finlev alleq by (simp add: card_le_Suc0_iff_eq)
qed

corollary symmetric_width_via_graded:
  assumes "symmetric_fn f"
  shows "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k}) \<le> k + 1"
proof -
  have "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k})
          \<le> (\<Sum>j\<le>k. card (level_cofset f k j))" by (rule width_le_sum_levels)
  also have "\<dots> \<le> (\<Sum>j\<le>k. 1)"
  proof (rule sum_mono)
    fix j assume "j \<in> {..k}" hence "j \<le> k" by simp
    thus "card (level_cofset f k j) \<le> 1" by (rule symmetric_level_singleton[OF assms])
  qed
  also have "\<dots> = k + 1" by simp
  finally show ?thesis .
qed


subsection \<open>(Task 2a, derived base bound) per-level cofactor count \<le> level size (no measurement)\<close>

text \<open>The first measurement-to-derivation conversion (Heath's directive). The per-level asymmetry a_j =
      (per-level cofactors) - 1 needs a DERIVED bound, not a measured one. The base derivable bound: the
      number of distinct cofactors at weight-level j cannot exceed the number of length-k prefixes with
      popcount j, because the cofactors are the IMAGE of those prefixes under the residual map. This is
      card(level_cofset) \<le> card{prefixes of popcount j} = C(k,j), derived by card_image_le, no measurement.
      (It sums to 2^k -- exponential, per check-the-iterate -- so it is the honest BASE, not the tight bound;
      the tight bound needs the shared-boundary correlation. But it converts "a_j is bounded" from an
      implicit assumption into a machine-checked theorem.)\<close>

lemma level_cofset_card_le_level_size:
  "card (level_cofset f k j) \<le> card {p::bool list. length p = k \<and> count_true p = j}"
proof -
  have "level_cofset f k j = (\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k \<and> count_true p = j}"
    by (simp add: level_cofset_def)
  moreover have "finite {p::bool list. length p = k \<and> count_true p = j}"
  proof (rule finite_subset)
    show "{p::bool list. length p = k \<and> count_true p = j} \<subseteq> {xs. set xs \<subseteq> UNIV \<and> length xs = k}" by auto
    show "finite {xs::bool list. set xs \<subseteq> UNIV \<and> length xs = k}" by (rule finite_lists_length_eq) simp
  qed
  ultimately show ?thesis by (simp add: card_image_le)
qed

text \<open>Consequently the per-level asymmetry a_j = card(level_cofset) - 1 is at most C(k,j) - 1, derived --
      the base bound on each additive-statistic term, with no measurement. The tight (polynomial/additive)
      bound requires the shared-boundary correlation across levels (the open L1 derivation, task 3).\<close>

lemma level_asymmetry_base_bound:
  "card (level_cofset f k j) - 1 \<le> card {p::bool list. length p = k \<and> count_true p = j} - 1"
  using level_cofset_card_le_level_size by (rule diff_le_mono)


subsection \<open>(The honest bridge, derived, no measurement) A \<ge> |V| - (k+1) -- the graded statistic is a SIZE quantity\<close>

text \<open>Bocher's decode: the graded statistic A = \<Sum>_j (level cofactors - 1) is a SIZE quantity (element-count
      excess of the cofactor family over the popcount chain), NOT a width. The DEFINITIONAL bridge to the family
      size |V| is an INEQUALITY, not an equality: because the k+1 weight-levels COVER the cofactor family (a
      cofactor may appear at several popcount levels), the sum of per-level counts \<ge> |V|, giving A \<ge>
      |V| - (k+1). Equality holds only when the levels are DISJOINT (a partition), which is wire-specific and NOT
      assumed. This is exactly why width_le_sum_levels is an inequality. Derived from the level cover, no
      measurement.\<close>

text \<open>Each weight-level 0 \<le> j \<le> k is nonempty: a prefix of length k with popcount exactly j exists
      (replicate j True @ replicate (k-j) False), so its cofactor is in level_cofset. Hence card \<ge> 1 per
      level and the nat subtraction in A does not underflow.\<close>

lemma level_cofset_nonempty:
  assumes "j \<le> k"
  shows "level_cofset f k j \<noteq> {}"
proof -
  let ?p = "replicate j True @ replicate (k - j) False"
  have "length ?p = k" using assms by simp
  moreover have "count_true ?p = j" using assms by (simp add: count_true_def)
  ultimately have "(\<lambda>w. f (?p @ w)) \<in> level_cofset f k j"
    unfolding level_cofset_def by blast
  thus ?thesis by blast
qed

lemma level_cofset_card_ge_1:
  assumes "j \<le> k"
  shows "card (level_cofset f k j) \<ge> 1"
proof -
  have fin: "finite (level_cofset f k j)"
    unfolding level_cofset_def
  proof (rule finite_imageI, rule finite_subset)
    show "{p::bool list. length p = k \<and> count_true p = j} \<subseteq> {xs. set xs \<subseteq> UNIV \<and> length xs = k}" by auto
    show "finite {xs::bool list. set xs \<subseteq> UNIV \<and> length xs = k}" by (rule finite_lists_length_eq) simp
  qed
  from level_cofset_nonempty[OF assms] fin show ?thesis
    by (simp add: card_gt_0_iff Suc_leI)
qed

text \<open>The graded statistic A over length-k prefixes: the summed per-level asymmetry.\<close>

definition grad_A :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat" where
  "grad_A f k = (\<Sum>j\<le>k. card (level_cofset f k j) - 1)"

text \<open>Since every level is nonempty (card \<ge> 1), the sum of (card - 1) equals (sum of card) - (k+1) with no
      nat underflow.\<close>

lemma sum_level_card_split:
  "(\<Sum>j\<le>k. card (level_cofset f k j)) = grad_A f k + (k + 1)"
proof -
  have "(\<Sum>j\<le>k. card (level_cofset f k j))
          = (\<Sum>j\<le>k. (card (level_cofset f k j) - 1) + 1)"
  proof (rule sum.cong)
    fix j assume "j \<in> {..k}" hence jk: "j \<le> k" by simp
    have "1 \<le> card (level_cofset f k j)" by (rule level_cofset_card_ge_1[OF jk])
    thus "card (level_cofset f k j) = (card (level_cofset f k j) - 1) + 1" by simp
  qed simp
  also have "\<dots> = (\<Sum>j\<le>k. card (level_cofset f k j) - 1) + (\<Sum>j\<le>k. (1::nat))"
    by (rule sum.distrib)
  also have "\<dots> = grad_A f k + (k + 1)"
    by (simp add: grad_A_def)
  finally show ?thesis .
qed

text \<open>THE BRIDGE: the family size |V| is at most A + (k+1), i.e. A \<ge> |V| - (k+1). A is a size quantity --
      it upper-bounds the family-size excess over the popcount chain, with equality iff the levels partition.\<close>

theorem grad_A_ge_size_minus:
  "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k}) \<le> grad_A f k + (k + 1)"
proof -
  have "card ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k})
          \<le> (\<Sum>j\<le>k. card (level_cofset f k j))"
    by (rule width_le_sum_levels)
  also have "\<dots> = grad_A f k + (k + 1)" by (rule sum_level_card_split)
  finally show ?thesis .
qed


end
