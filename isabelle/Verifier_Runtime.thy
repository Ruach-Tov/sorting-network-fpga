theory Verifier_Runtime
  imports BDD_Verifier_Cost Grid_Image
begin

text \<open>The end-to-end theorem, in its own theory importing the verifier-cost model (Verifier_Cost) and the grid
      bound (Grid_Image). The ROBDD verifier's cost -- its node count, which by canonicity equals the diagram
      mass (verifier_cost_is_diagram_mass) -- is bounded by the sum over wires and levels of the derived grid
      polynomial (dimB+2)^(dimA+1). The per-wire grid-embedding hook and finiteness are the premises; chaining
      card_MonoGridSet_le with verifier_cost_le_bound gives the bound. Every step proved, no measurement; the
      sole interface to the running verifier is ROBDD canonicity (node count = distinct cofactors).\<close>

text \<open>BRIDGE: the verifier's cofactor_family (BDD) IS Tent's cofactor set for f = wire (the prefix predicate
      set p \<subseteq> UNIV is trivially true over booleans). Hence Tent's GRADED level decomposition applies directly:
      the cofactor family decomposes over popcount levels, and its cardinality is at most the sum of the per-level
      cofactor counts. This is the unconditional algebraic spine on which grid_embed rides -- for a two-run
      (doubly-symmetric) wire the per-level counts collapse to the grid (p+1)(q+1) = card MonoGridSet.\<close>

lemma cofactor_family_eq_cofset:
  "cofactor_family wire n k = (\<lambda>p. \<lambda>w. wire (p @ w)) ` {p. length p = k}"
  unfolding cofactor_family_def wire_cofactor_def by simp

lemma cofactor_family_le_sum_levels:
  "card (cofactor_family wire n k) \<le> (\<Sum>j\<le>k. card (level_cofset wire k j))"
proof -
  have "cofactor_family wire n k = (\<Union>j\<le>k. level_cofset wire k j)"
    using cofactor_family_eq_cofset cofset_eq_Union_levels by simp
  also have "card (\<Union>j\<le>k. level_cofset wire k j) \<le> (\<Sum>j\<le>k. card (level_cofset wire k j))"
    by (rule card_UN_le) simp
  finally show ?thesis .
qed

text \<open>FACTORING: if a map g factors through h on a set S (equal h-values force equal g-values), then the
      g-image is no larger than the h-image. This is the abstract engine that discharges grid_embed: the
      verifier's suffix-cofactor (wire_cofactor) factors through the grid-restriction (grid_restrict f_wire)
      for a doubly-symmetric two-run wire (F1a), so its family is no larger than the grid-restriction family,
      which restrict_family_le_MonoGridSet bounds by card MonoGridSet.\<close>

lemma card_image_le_of_factors:
  assumes fin: "finite S"
      and fac: "\<And>x y. x \<in> S \<Longrightarrow> y \<in> S \<Longrightarrow> h x = h y \<Longrightarrow> g x = g y"
  shows "card (g ` S) \<le> card (h ` S)"
proof -
  have "g ` S = (\<lambda>u. g (inv_into S h u)) ` (h ` S)"
  proof
    show "g ` S \<subseteq> (\<lambda>u. g (inv_into S h u)) ` (h ` S)"
    proof
      fix v assume "v \<in> g ` S"
      then obtain x where x: "x \<in> S" "g x = v" by auto
      have hin: "h x \<in> h ` S" using x by auto
      have "inv_into S h (h x) \<in> S" by (rule inv_into_into[OF hin])
      moreover have "h (inv_into S h (h x)) = h x" by (rule f_inv_into_f[OF hin])
      ultimately have "g (inv_into S h (h x)) = g x" using fac x by blast
      hence "g (inv_into S h (h x)) = v" using x by simp
      thus "v \<in> (\<lambda>u. g (inv_into S h u)) ` (h ` S)" using hin by (auto simp: image_iff)
    qed
  next
    show "(\<lambda>u. g (inv_into S h u)) ` (h ` S) \<subseteq> g ` S"
    proof
      fix v assume "v \<in> (\<lambda>u. g (inv_into S h u)) ` (h ` S)"
      then obtain u where u: "u \<in> h ` S" "g (inv_into S h u) = v" by auto
      have "inv_into S h u \<in> S" by (rule inv_into_into[OF u(1)])
      thus "v \<in> g ` S" using u by auto
    qed
  qed
  hence "card (g ` S) = card ((\<lambda>u. g (inv_into S h u)) ` (h ` S))" by simp
  also have "\<dots> \<le> card (h ` S)" by (rule card_image_le) (rule finite_imageI[OF fin])
  finally show ?thesis .
qed

text \<open>SYMMETRIC-CASE DISCHARGE (the a=0 grid baseline, function-valued-image-free): for a symmetric wire the
      cofactor family has at most k+1 elements -- the tent bound. This is symmetric_width_le transported to the
      verifier cofactor_family, and it discharges the per-level cost for the symmetric baseline WITHOUT any
      function-valued image cardinality (symmetric_width_le goes through the popcount-level machinery, all
      nat-valued). The general grid case adds the two-run asymmetry on top of this baseline.\<close>

lemma cofactor_family_symmetric_le:
  assumes "symmetric_fn wire"
  shows "card (cofactor_family wire n k) \<le> k + 1"
proof -
  have "cofactor_family wire n k = (\<lambda>p. \<lambda>w. wire (p @ w)) ` {p. length p = k}"
    by (rule cofactor_family_eq_cofset)
  moreover have "card ((\<lambda>p. \<lambda>w. wire (p @ w)) ` {p. length p = k}) \<le> k + 1"
    by (rule symmetric_width_le[OF assms])
  ultimately show ?thesis by simp
qed

text \<open>Bocher per-level cap steps (2)+(3): within_run_symmetric wire (the cofactor depends on the prefix only
      through its residue-count vector -- positions in the same run are interchangeable), and the PER-LEVEL CAP:
      for a within-run-symmetric wire at gap 2, the popcount-j cofactors are indexed by the (cA,cB) split on the
      prefix diagonal, so their count is at most the diagonal size. The factoring cof = h o ix (ix p = (cA p, cB p))
      makes level_cofset the image over the nat-valued INDEX SET -- card_image_le_of_factors applies with h = ix,
      which is nat-pair-valued (NOT function-valued), so it routes through inv_into on ix and is fast. This is
      Bocher's function-valued-image-free move.\<close>

definition within_run_symmetric :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "within_run_symmetric wire k g \<longleftrightarrow>
     (\<forall>p p'. length p = k \<longrightarrow> length p' = k \<longrightarrow>
        (\<forall>r<g. count_res g r p = count_res g r p') \<longrightarrow>
        (\<lambda>w. wire (p @ w)) = (\<lambda>w. wire (p' @ w)))"

lemma within_run_level_cap_g2:
  fixes wire :: "bool list \<Rightarrow> bool" and k j :: nat
  defines "kA \<equiv> card {i. i < k \<and> i mod 2 = 0}"
      and "kB \<equiv> card {i. i < k \<and> i mod 2 = 1}"
  assumes wrs: "within_run_symmetric wire k 2"
  shows "card (level_cofset wire k j) \<le> card (grid_diagonal kA kB j)"
proof -
  let ?P = "{p::bool list. length p = k \<and> count_true p = j}"
  let ?g = "\<lambda>p. \<lambda>w. wire (p @ w)"
  let ?ix = "\<lambda>p. (count_res 2 0 p, count_res 2 1 p)"
  \<comment> \<open>P is finite (subset of length-k bool lists)\<close>
  have finP: "finite ?P"
  proof (rule finite_subset)
    show "?P \<subseteq> {p. set p \<subseteq> UNIV \<and> length p = k}" by auto
    show "finite {p::bool list. set p \<subseteq> UNIV \<and> length p = k}"
      by (rule finite_lists_length_eq) (rule finite_UNIV)
  qed
  \<comment> \<open>the cofactor map factors through ix: equal ix forces equal cofactor (within_run_symmetric, g=2)\<close>
  have fac: "\<And>p p'. p \<in> ?P \<Longrightarrow> p' \<in> ?P \<Longrightarrow> ?ix p = ?ix p' \<Longrightarrow> ?g p = ?g p'"
  proof -
    fix p p' assume "p \<in> ?P" "p' \<in> ?P" and ixeq: "?ix p = ?ix p'"
    hence lp: "length p = k" and lp': "length p' = k" by auto
    have "count_res 2 0 p = count_res 2 0 p'" and "count_res 2 1 p = count_res 2 1 p'"
      using ixeq by (auto simp: prod_eq_iff)
    hence "\<forall>r<2. count_res 2 r p = count_res 2 r p'"
      by (auto simp: less_2_cases_iff)
    thus "?g p = ?g p'" using wrs lp lp' unfolding within_run_symmetric_def by blast
  qed
  \<comment> \<open>level_cofset = g ` P, and card(g`P) <= card(ix`P) by the factoring engine (ix nat-valued)\<close>
  have lc: "level_cofset wire k j = ?g ` ?P" unfolding level_cofset_def by simp
  have "card (?g ` ?P) \<le> card (?ix ` ?P)"
    by (rule card_image_le_of_factors[where S="?P" and g="?g" and h="?ix", OF finP]) (use fac in blast)
  \<comment> \<open>ix ` P lies in the prefix diagonal j (partition fact + residue bounds)\<close>
  moreover have "?ix ` ?P \<subseteq> grid_diagonal kA kB j"
  proof
    fix q assume "q \<in> ?ix ` ?P"
    then obtain p where p: "p \<in> ?P" and q: "q = ?ix p" by auto
    have lp: "length p = k" and cp: "count_true p = j" using p by auto
    have sum: "count_res 2 0 p + count_res 2 1 p = j"
      using count_res_partition_g2[of p] cp by simp
    have a_le: "count_res 2 0 p \<le> kA"
      unfolding kA_def count_res_def using lp by (intro card_mono) auto
    have b_le: "count_res 2 1 p \<le> kB"
      unfolding kB_def count_res_def using lp by (intro card_mono) auto
    show "q \<in> grid_diagonal kA kB j"
      unfolding grid_diagonal_def using q sum a_le b_le by simp
  qed
  hence "card (?ix ` ?P) \<le> card (grid_diagonal kA kB j)"
    by (rule card_mono[OF finite_grid_diagonal])
  ultimately show ?thesis using lc by simp
qed

text \<open>THE WITHIN-RUN DISCHARGE (the bridge closes): composing the level decomposition (cofactor_family_le_sum_
      levels), the per-level cap (within_run_level_cap_g2: each level <= its prefix-diagonal), and the diagonal
      partition (sum_grid_diagonals_eq_grid: the diagonals sum to (kA+1)(kB+1)), a within-run-symmetric wire has
      at most (kA+1)(kB+1) distinct cofactors -- an explicit QUADRATIC bound in the two prefix-run counts, with
      NO grid_embed premise (grid_embed is DISCHARGED for the within-run class). This is Mavdil's characterised
      gap made into a proved conditional: the runtime bound for the within-run class, the general case above the
      threshold baseline.\<close>

theorem within_run_cofactor_family_le:
  fixes wire :: "bool list \<Rightarrow> bool" and n k :: nat
  defines "kA \<equiv> card {i. i < k \<and> i mod 2 = 0}"
      and "kB \<equiv> card {i. i < k \<and> i mod 2 = 1}"
  assumes wrs: "within_run_symmetric wire k 2"
  shows "card (cofactor_family wire n k) \<le> (kA + 1) * (kB + 1)"
proof -
  have "card (cofactor_family wire n k) \<le> (\<Sum>j\<le>k. card (level_cofset wire k j))"
    by (rule cofactor_family_le_sum_levels)
  also have "\<dots> \<le> (\<Sum>j\<le>k. card (grid_diagonal kA kB j))"
  proof (rule sum_mono)
    fix j assume "j \<in> {..k}"
    show "card (level_cofset wire k j) \<le> card (grid_diagonal kA kB j)"
      using within_run_level_cap_g2[OF wrs, of j] unfolding kA_def kB_def by simp
  qed
  also have "(\<Sum>j\<le>k. card (grid_diagonal kA kB j)) \<le> (\<Sum>j\<le>kA+kB. card (grid_diagonal kA kB j))"
  proof -
    have empty_hi: "\<And>j. kA + kB < j \<Longrightarrow> card (grid_diagonal kA kB j) = 0"
    proof -
      fix j assume "kA + kB < j"
      hence "grid_diagonal kA kB j = {}" unfolding grid_diagonal_def by auto
      thus "card (grid_diagonal kA kB j) = 0" by simp
    qed
    have "(\<Sum>j\<le>k. card (grid_diagonal kA kB j))
            \<le> (\<Sum>j\<in>{..k} \<union> {..kA+kB}. card (grid_diagonal kA kB j))"
      by (rule sum_mono2) auto
    also have "\<dots> = (\<Sum>j\<le>kA+kB. card (grid_diagonal kA kB j))"
    proof (rule sum.mono_neutral_right)
      show "finite ({..k} \<union> {..kA+kB})" by simp
      show "{..kA+kB} \<subseteq> {..k} \<union> {..kA+kB}" by auto
      show "\<forall>j\<in>({..k} \<union> {..kA+kB}) - {..kA+kB}. card (grid_diagonal kA kB j) = 0"
        using empty_hi by auto
    qed
    finally show ?thesis .
  qed
  also have "(\<Sum>j\<le>kA+kB. card (grid_diagonal kA kB j)) = (kA + 1) * (kB + 1)"
    by (rule sum_grid_diagonals_eq_grid)
  finally show ?thesis .
qed
text \<open>L2a (lattice-closure of within-run-symmetry -- the PRESERVATION core of Bocher's L2): within_run_symmetric
      is closed under any pointwise binary operation on wires, in particular the AND/OR that a comparator (cas)
      applies (min = AND, max = OR on booleans). This is the one-line lattice fact that drives L2's preservation
      step: applying a comparator whose two endpoint wires are within-run-symmetric leaves both outputs
      within-run-symmetric, because the cofactor of (wire1 op wire2) at a prefix is the pointwise op of the two
      cofactors, which agree on run-equivalent prefixes whenever the components do.\<close>

lemma within_run_symmetric_binop:
  assumes "within_run_symmetric wire1 k g" and "within_run_symmetric wire2 k g"
  shows "within_run_symmetric (\<lambda>x. F (wire1 x) (wire2 x)) k g"
  unfolding within_run_symmetric_def
proof (intro allI impI)
  fix p p' assume lp: "length p = k" and lp': "length p' = k"
    and req: "\<forall>r<g. count_res g r p = count_res g r p'"
  have c1: "(\<lambda>w. wire1 (p @ w)) = (\<lambda>w. wire1 (p' @ w))"
    using assms(1) lp lp' req unfolding within_run_symmetric_def by blast
  have c2: "(\<lambda>w. wire2 (p @ w)) = (\<lambda>w. wire2 (p' @ w))"
    using assms(2) lp lp' req unfolding within_run_symmetric_def by blast
  show "(\<lambda>w. F (wire1 (p @ w)) (wire2 (p @ w))) = (\<lambda>w. F (wire1 (p' @ w)) (wire2 (p' @ w)))"
  proof (rule ext)
    fix w
    have "wire1 (p @ w) = wire1 (p' @ w)" using c1 by (metis (mono_tags))
    moreover have "wire2 (p @ w) = wire2 (p' @ w)" using c2 by (metis (mono_tags))
    ultimately show "F (wire1 (p @ w)) (wire2 (p @ w)) = F (wire1 (p' @ w)) (wire2 (p' @ w))" by simp
  qed
qed

lemma within_run_symmetric_and:
  "within_run_symmetric wire1 k g \<Longrightarrow> within_run_symmetric wire2 k g
     \<Longrightarrow> within_run_symmetric (\<lambda>x. wire1 x \<and> wire2 x) k g"
  by (rule within_run_symmetric_binop)

lemma within_run_symmetric_or:
  "within_run_symmetric wire1 k g \<Longrightarrow> within_run_symmetric wire2 k g
     \<Longrightarrow> within_run_symmetric (\<lambda>x. wire1 x \<or> wire2 x) k g"
  by (rule within_run_symmetric_binop)

text \<open>A comparator cas(i,j) sends the pair of wires (w_i, w_j) to (w_i \<and> w_j, w_i \<or> w_j) (min,max as
      AND,OR) and leaves all other wires verbatim. within_run_symmetric_and/or give both new wires; the untouched
      wires keep their functions, so within-run-symmetry of the whole wire vector is preserved -- L2a.\<close>

theorem verifier_cost_le_grid_polynomials:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n :: nat
    and dimA dimB :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat"
  assumes finw: "finite wires"
      and grid_embed: "\<And>wire k. wire \<in> wires \<Longrightarrow> k < n \<Longrightarrow>
                        card (cofactor_family wire n k) \<le> card (MonoGridSet (dimA wire k) (dimB wire k))"
  shows "verifier_cost wires n
           \<le> (\<Sum>wire \<in> wires. \<Sum>k<n. (dimB wire k + 2) ^ (dimA wire k + 1))"
proof -
  have "\<And>wire k. wire \<in> wires \<Longrightarrow> k < n \<Longrightarrow>
          card (cofactor_family wire n k) \<le> (dimB wire k + 2) ^ (dimA wire k + 1)"
  proof -
    fix wire k assume w: "wire \<in> wires" and k: "k < n"
    from grid_embed[OF w k] card_MonoGridSet_le
    show "card (cofactor_family wire n k) \<le> (dimB wire k + 2) ^ (dimA wire k + 1)"
      by (rule le_trans)
  qed
  from verifier_cost_le_bound[OF finw this]
  show ?thesis .
qed


text \<open>F3 -- THE AGGREGATE (polynomial runtime from a uniform per-term bound). The capstone bounds the verifier
      cost by a sum over wires and levels of per-term grid polynomials. When the descending-gap structure keeps the
      straddled runs at a bounded width -- so each grid polynomial (dimB+2)^(dimA+1) is at most a uniform constant
      B -- the double sum collapses to card(wires) * n * B, POLYNOMIAL in n (and in card wires). This is the
      aggregate step: the per-wire grid bound (F2) summed over the network under the descending-gap uniformity
      (F3), giving the polynomial runtime. The uniform bound B is the algebraic content of "descending gaps keep
      straddled runs at width 2"; its derivation is the descending-gap loop invariant (Bocher L2).\<close>

theorem verifier_cost_poly_aggregate:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n B :: nat
  assumes finw: "finite wires"
      and uniform: "\<And>wire k. wire \<in> wires \<Longrightarrow> k < n \<Longrightarrow>
                      card (cofactor_family wire n k) \<le> B"
  shows "verifier_cost wires n \<le> card wires * n * B"
proof -
  have "verifier_cost wires n \<le> (\<Sum>wire \<in> wires. \<Sum>k<n. B)"
    by (rule verifier_cost_le_bound[OF finw]) (rule uniform)
  also have "(\<Sum>wire \<in> wires. \<Sum>k<n. B) = (\<Sum>wire \<in> wires. n * B)"
    by simp
  also have "\<dots> = card wires * (n * B)"
    by simp
  also have "\<dots> = card wires * n * B" by (simp add: mult.assoc)
  finally show ?thesis .
qed

text \<open>Composing F2 (per-wire grid bound) with F3 (aggregate): if each wire's grid polynomial at each level is at
      most the uniform B, the verifier cost is at most card(wires) * n * B -- an explicit polynomial. The grid_embed
      premise (per-wire cofactor family embeds in MonoGridSet) plus a uniform bound on the grid polynomial across
      the descending-gap phases yields the polynomial runtime. This is the end-to-end shape: F2 bounds each wire,
      F3 sums them under descending-gap uniformity.\<close>

corollary verifier_cost_poly_of_grid_uniform:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n B :: nat
    and dimA dimB :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat"
  assumes finw: "finite wires"
      and grid_embed: "\<And>wire k. wire \<in> wires \<Longrightarrow> k < n \<Longrightarrow>
                        card (cofactor_family wire n k) \<le> card (MonoGridSet (dimA wire k) (dimB wire k))"
      and grid_uniform: "\<And>wire k. wire \<in> wires \<Longrightarrow> k < n \<Longrightarrow>
                          card (MonoGridSet (dimA wire k) (dimB wire k)) \<le> B"
  shows "verifier_cost wires n \<le> card wires * n * B"
proof (rule verifier_cost_poly_aggregate[OF finw])
  fix wire k assume w: "wire \<in> wires" and k: "k < n"
  from grid_embed[OF w k] grid_uniform[OF w k]
  show "card (cofactor_family wire n k) \<le> B" by (rule le_trans)
qed


text \<open>SYMMETRIC-NETWORK RUNTIME (complete, unconditional, F2 a=0 + F3): for a finite set of SYMMETRIC wires, the
      verifier cost is at most card(wires) * n * n -- an explicit QUADRATIC-in-n (times wire-count) bound, with NO
      grid_embed premise. Each symmetric wire contributes at most k+1 <= n distinct cofactors per level
      (cofactor_family_symmetric_le), and F3's aggregate (verifier_cost_poly_aggregate) sums this to
      card(wires) * n * n. This is the fully-derived runtime for the symmetric (a=0) wire class -- no measurement,
      no hypothesis beyond symmetry, every step build-verified. The general class adds the two-run grid asymmetry
      (grid_embed) and the descending-gap uniformity on top of this baseline.\<close>

theorem verifier_cost_symmetric_poly:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n :: nat
  assumes finw: "finite wires"
      and sym: "\<And>wire. wire \<in> wires \<Longrightarrow> symmetric_fn wire"
  shows "verifier_cost wires n \<le> card wires * n * n"
proof (rule verifier_cost_poly_aggregate[OF finw])
  fix wire k assume w: "wire \<in> wires" and k: "k < n"
  have "card (cofactor_family wire n k) \<le> k + 1"
    by (rule cofactor_family_symmetric_le[OF sym[OF w]])
  also have "k + 1 \<le> n" using k by simp
  finally show "card (cofactor_family wire n k) \<le> n" .
qed


text \<open>WITHIN-RUN NETWORK RUNTIME (the general case, F2-within-run + F3): for a finite set of WITHIN-RUN-SYMMETRIC
      wires, the verifier cost is at most card(wires) * n * (n * n) -- polynomial, with NO grid_embed premise
      (grid_embed is discharged for this class via the per-level cap). Each within-run wire has at most
      (kA+1)(kB+1) <= n*n distinct cofactors per level (within_run_cofactor_family_le, since kA,kB <= k < n), and
      F3's aggregate (verifier_cost_poly_aggregate) sums this. This is the runtime for Mavdil's characterised gap
      class -- the general result above the threshold baseline, both now proved, the bridge between them closed.\<close>

theorem verifier_cost_within_run_poly:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n :: nat
  assumes finw: "finite wires"
      and wrs: "\<And>wire k. wire \<in> wires \<Longrightarrow> k < n \<Longrightarrow> within_run_symmetric wire k 2"
  shows "verifier_cost wires n \<le> card wires * n * (n * n)"
proof (rule verifier_cost_poly_aggregate[OF finw])
  fix wire k assume w: "wire \<in> wires" and k: "k < n"
  let ?kA = "card {i. i < k \<and> i mod 2 = 0}"
  let ?kB = "card {i. i < k \<and> i mod 2 = 1}"
  have "card (cofactor_family wire n k) \<le> (?kA + 1) * (?kB + 1)"
    by (rule within_run_cofactor_family_le[OF wrs[OF w k]])
  moreover have "?kA \<le> k" by (rule le_trans[OF card_mono[OF finite_Collect_less_nat]]) auto
  moreover have "?kB \<le> k" by (rule le_trans[OF card_mono[OF finite_Collect_less_nat]]) auto
  ultimately have "card (cofactor_family wire n k) \<le> (k + 1) * (k + 1)"
    by (meson add_le_mono1 le_trans mult_le_mono)
  also have "(k + 1) * (k + 1) \<le> n * n" using k by (intro mult_le_mono) auto
  finally show "card (cofactor_family wire n k) \<le> n * n" .
qed

end
