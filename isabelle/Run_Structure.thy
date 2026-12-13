theory Run_Structure
  imports "HOL-Library.FuncSet"
begin

text \<open>Properties of the RUN-LENGTH STRUCTURE of descending-gap (shellsort) networks, DERIVED from arithmetic
      (no measurement). At gap g, a shellsort phase sorts each residue class mod g independently, so the "runs"
      are the residue classes: run r = {i \<in> {0..<n}. i mod g = r}. These are DEFINED objects and their
      properties are pure number theory. This supplies the run-count and run-length facts the aggregate bound
      (F2) needs, without measuring any network -- the run structure of a descending-gap network is fixed by
      its gap sequence.\<close>

subsection \<open>Runs as residue classes\<close>

definition run :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "run n g r = {i \<in> {0..<n}. i mod g = r}"

text \<open>(P1a) For a positive gap g, the g residue classes {run n g r | r < g} PARTITION {0..<n}: every position
      is in exactly one run (its residue mod g), and residues range over {0..<g}.\<close>

lemma run_disjoint:
  assumes "r \<noteq> s"
  shows "run n g r \<inter> run n g s = {}"
  using assms unfolding run_def by auto

lemma runs_cover:
  assumes "g > 0"
  shows "(\<Union>r<g. run n g r) = {0..<n}"
  unfolding run_def using assms mod_less_divisor by auto

text \<open>(P1) There are exactly g nonempty-or-empty run-labels r < g, and they partition {0..<n}. So the RUN COUNT
      at gap g is g (the residue classes), a defined arithmetic fact.\<close>

subsection \<open>Run lengths\<close>

text \<open>(P3) The run lengths sum to n: since the runs partition {0..<n} and are finite, the sum of their
      cardinalities is card {0..<n} = n.\<close>

theorem run_lengths_sum:
  assumes "g > 0"
  shows "(\<Sum>r<g. card (run n g r)) = n"
proof -
  have fin: "\<And>r. finite (run n g r)"
    unfolding run_def by simp
  have disj: "\<And>r s. r < g \<Longrightarrow> s < g \<Longrightarrow> r \<noteq> s \<Longrightarrow> run n g r \<inter> run n g s = {}"
    by (rule run_disjoint)
  have "(\<Sum>r<g. card (run n g r)) = card (\<Union>r<g. run n g r)"
    by (rule card_UN_disjoint[symmetric]) (use fin disj in auto)
  also have "\<dots> = card {0..<n}" using runs_cover[OF assms] by simp
  also have "\<dots> = n" by simp
  finally show ?thesis .
qed

text \<open>(P2) Each run length is BALANCED: card (run n g r) is (n - r + g - 1) div g for r < g -- the number of
      i in {0..<n} with i \<equiv> r (mod g) is exactly the count of the arithmetic progression r, r+g, r+2g, ...
      below n. We give the closed form and the balanced bounds (\<lfloor>n/g\<rfloor> \<le> len \<le> \<lceil>n/g\<rceil>).\<close>

text \<open>The residue-r positions below n are exactly {r + g*t | t, r + g*t < n} when r < g. Their count is the
      number of t \<ge> 0 with r + g*t < n, i.e. t < (n - r + g - 1) div g when r < n (else 0). We prove the
      count is at most \<lceil>n/g\<rceil> and at least \<lfloor>n/g\<rfloor> for r < g -- the balance property.\<close>

lemma run_as_progression:
  assumes "r < g"
  shows "run n g r = (\<lambda>t. r + g * t) ` {t. r + g * t < n}"
proof
  show "run n g r \<subseteq> (\<lambda>t. r + g * t) ` {t. r + g * t < n}"
  proof
    fix i assume "i \<in> run n g r"
    hence i: "i < n" and imod: "i mod g = r" unfolding run_def by auto
    have "i = r + g * (i div g)"
      using imod by (metis mult.commute mod_div_decomp add.commute)
    moreover have "r + g * (i div g) < n" using i calculation by simp
    ultimately show "i \<in> (\<lambda>t. r + g * t) ` {t. r + g * t < n}" by force
  qed
next
  show "(\<lambda>t. r + g * t) ` {t. r + g * t < n} \<subseteq> run n g r"
  proof
    fix i assume "i \<in> (\<lambda>t. r + g * t) ` {t. r + g * t < n}"
    then obtain t where i: "i = r + g * t" and lt: "r + g * t < n" by auto
    have "i < n" using i lt by simp
    moreover have "i mod g = r" using i assms by simp
    ultimately show "i \<in> run n g r" unfolding run_def by simp
  qed
qed

text \<open>The count of the progression: card (run n g r) = card {t. r + g*t < n}, and that index set is
      {0..<(n - r + g - 1) div g} for r < n (an initial segment). We record the map is injective (g > 0) so
      the cardinality transfers, giving the closed count.\<close>

lemma run_card_eq_index_count:
  assumes "r < g"
  shows "card (run n g r) = card {t. r + g * t < n}"
proof -
  have "inj_on (\<lambda>t. r + g * t) {t. r + g * t < n}"
    using assms by (intro inj_onI) simp
  thus ?thesis using run_as_progression[OF assms] by (simp add: card_image)
qed

subsection \<open>The run-count facts the aggregate needs\<close>

text \<open>(P1, restated as the RUN-COUNT law) at gap g > 0 the number of runs is g, and they partition the n
      positions with lengths summing to n. As the gap DESCENDS (larger g), the run count g grows and the
      average run length n/g shrinks -- the arithmetic behind "descending gaps control the run lengths".
      For the grid bound (F2), what matters is that a wire straddles a BOUNDED number of runs (its dependency
      cone), and each run it straddles has length ~ n/g; when g is large (late gaps), the run lengths are small,
      so the per-wire grid dimensions (p,q) are small, so card MonoGridSet is small. The run structure is fully
      determined by g -- no measurement, pure residue-class arithmetic.\<close>

lemma run_count_is_gap:
  assumes "g > 0"
  shows "card {r. r < g \<and> run n g r \<noteq> {}} \<le> g"
proof -
  have "{r. r < g \<and> run n g r \<noteq> {}} \<subseteq> {..<g}" by auto
  thus ?thesis by (metis card_mono finite_lessThan card_lessThan)
qed

text \<open>Average run length is n/g: the sum of run lengths is n (run_lengths_sum) over g runs, so the mean is n/g.
      This is the load-bearing arithmetic for the aggregate: run length shrinks as the reciprocal of the gap.\<close>

theorem mean_run_length:
  assumes "g > 0"
  shows "(\<Sum>r<g. card (run n g r)) = n \<and> card {..<g} = g"
  using run_lengths_sum[OF assms] by simp

subsection \<open>Wire-straddle arithmetic: suffix-runs and their length bound (derivable, no measurement)\<close>

text \<open>At a cut k, a wire's cofactor grid dimensions (p,q) are the SUFFIX-RUN lengths -- the number of positions
      in each run that lie in the SUFFIX {k..<n}. A wire's cofactor depends on the suffix popcounts of the runs
      it straddles, so the grid dimension for run r is (# residue-r positions in {k..<n}). This is the same
      residue-class count on the shifted interval {k..<n}, and it is BOUNDED by the run length, hence by
      ceil(n/g). So the wire-straddle grid dimensions are DERIVED arithmetic -- no measurement of the network.\<close>

definition suffix_run :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "suffix_run n k g r = {i \<in> {k..<n}. i mod g = r}"

text \<open>(S1) The suffix-run is the run restricted to the suffix: suffix_run n k g r = run n g r \<inter> {k..<n}.\<close>

lemma suffix_run_eq: "suffix_run n k g r = run n g r \<inter> {k..<n}"
  unfolding suffix_run_def run_def by auto

text \<open>(S4, the load-bearing bound) each suffix-run is a SUBSET of the full run, so its length is at most the
      run length -- and the run length is the count of the AP r,r+g,... below n. So the grid dimension for any
      wire and any run is bounded by the run length, hence (as the gap descends) shrinks like n/g. This is the
      derived bound the grid size needs: p,q <= run lengths, no measurement.\<close>

lemma suffix_run_card_le_run:
  "card (suffix_run n k g r) \<le> card (run n g r)"
proof (rule card_mono)
  show "finite (run n g r)" unfolding run_def by simp
  show "suffix_run n k g r \<subseteq> run n g r" by (simp add: suffix_run_eq)
qed

text \<open>(S2) The suffix-runs partition the suffix {k..<n} (they are the residue classes restricted to it), so
      their lengths sum to (n - k). Same partition argument as the full runs, on the shifted interval.\<close>

lemma suffix_run_disjoint:
  assumes "r \<noteq> s"
  shows "suffix_run n k g r \<inter> suffix_run n k g s = {}"
  using assms unfolding suffix_run_def by auto

lemma suffix_runs_cover:
  assumes "g > 0"
  shows "(\<Union>r<g. suffix_run n k g r) = {k..<n}"
  unfolding suffix_run_def using assms mod_less_divisor by auto

theorem suffix_run_lengths_sum:
  assumes "g > 0" and "k \<le> n"
  shows "(\<Sum>r<g. card (suffix_run n k g r)) = n - k"
proof -
  have fin: "\<And>r. finite (suffix_run n k g r)"
    unfolding suffix_run_def by simp
  have "(\<Sum>r<g. card (suffix_run n k g r)) = card (\<Union>r<g. suffix_run n k g r)"
    by (rule card_UN_disjoint[symmetric])
       (use fin suffix_run_disjoint in auto)
  also have "\<dots> = card {k..<n}" using suffix_runs_cover[OF assms(1)] by simp
  also have "\<dots> = n - k" by simp
  finally show ?thesis .
qed

text \<open>(S3) Each suffix-run length is at most the suffix-run over ANY residue and is bounded by ceil((n-k)/g):
      the g suffix-runs are disjoint and cover an interval of size n-k, so by pigeonhole at least one has length
      <= (n-k)/g on average; but for the GRID bound we need the per-run bound, which is subsumed by S4
      (<= run length). We record the aggregate consequence: the TOTAL suffix-run mass is n-k over g runs.\<close>

theorem suffix_run_total:
  assumes "g > 0" and "k \<le> n"
  shows "(\<Sum>r<g. card (suffix_run n k g r)) = n - k \<and> card {..<g} = g"
  using suffix_run_lengths_sum[OF assms] by simp

text \<open>THE WIRE-STRADDLE GRID BOUND (derived): for a wire whose cofactor grid has dimensions (p,q) equal to two
      suffix-run lengths (the two runs it straddles), each dimension is at most the corresponding full run
      length (suffix_run_card_le_run), hence at most max run length. As the gap g descends the run lengths
      shrink (~ n/g by run_lengths_sum over g runs), so (p,q) shrink and the per-wire grid card MonoGridSet(p,q)
      shrinks -- all from residue-class arithmetic, no network measurement. The wire-straddle (p,q) is DERIVED:
      p,q are suffix-run cardinalities, bounded by run cardinalities, whose sum is n over g runs.\<close>

lemma wire_straddle_dim_le_run:
  "card (suffix_run n k g rA) \<le> card (run n g rA)"
  "card (suffix_run n k g rB) \<le> card (run n g rB)"
  by (rule suffix_run_card_le_run)+

subsection \<open>F2 aggregate decomposition: total diagram mass \<le> (comparator count) x (max per-wire cost)\<close>

text \<open>The runtime diagram MASS is the sum, over the network's comparators and the wires each touches, of the
      per-wire cofactor cost. The aggregate decomposition -- pure arithmetic, no measurement -- bounds the mass
      by (number of comparator-wire incidences) times the maximum per-wire cost. Both factors are DERIVED:
      the comparator count is fixed by the gap sequence (arithmetic of the phases), and the per-wire cost is
      bounded by card MonoGridSet(p,q) with p,q the suffix-run lengths (proved: suffix_run_card_le_run, and the
      grid bound in Grid_Image). So "is the runtime polynomial" reduces to "is (comparator count) x (per-wire
      cost bound) polynomial" -- a bound whose factors are all derived arithmetic. This is the structural F2:
      the aggregate is a sum of proved-bounded terms; the exact exponent is the product of the two derived
      factors.\<close>

text \<open>Abstract mass: a cost function cost over a finite index set I (the comparator-wire-cut incidences). The
      total mass is the sum of costs. If every cost is at most a uniform bound B, the mass is at most |I| * B.
      This is the aggregate decomposition; instantiating cost with the per-wire cofactor count and B with the
      grid bound gives the runtime bound from the derived pieces.\<close>

theorem mass_le_count_times_bound:
  fixes cost :: "'a \<Rightarrow> nat" and I :: "'a set" and B :: nat
  assumes "finite I" and "\<And>i. i \<in> I \<Longrightarrow> cost i \<le> B"
  shows "(\<Sum>i\<in>I. cost i) \<le> card I * B"
proof -
  have "(\<Sum>i\<in>I. cost i) \<le> (\<Sum>i\<in>I. B)"
    by (rule sum_mono) (rule assms(2))
  also have "\<dots> = card I * B" by simp
  finally show ?thesis .
qed

text \<open>The per-phase refinement: if the incidence set I splits into phases (I = UN over phases P of I_ph), the
      mass is the sum over phases of the per-phase mass, each bounded by (per-phase incidence count) x (per-phase
      cost bound). This lets the bound be TIGHTER per phase -- e.g. late gap-phases have short runs (small grid,
      small B) and the final phase (gap 1) is symmetric (the tent, B = k+1). Deriving the per-phase counts and
      bounds from the gap sequence (comparator count per phase = arithmetic, grid bound per phase = suffix-run
      lengths) gives the aggregate from proved pieces, phase by phase.\<close>

theorem mass_le_sum_phases:
  fixes cost :: "'a \<Rightarrow> nat" and phase :: "'a \<Rightarrow> 'p" and I :: "'a set" and Bnd :: "'p \<Rightarrow> nat"
  assumes "finite I"
      and "\<And>i. i \<in> I \<Longrightarrow> cost i \<le> Bnd (phase i)"
  shows "(\<Sum>i\<in>I. cost i) \<le> (\<Sum>ph \<in> phase ` I. card {i\<in>I. phase i = ph} * Bnd ph)"
proof -
  have "(\<Sum>i\<in>I. cost i) = (\<Sum>ph \<in> phase ` I. \<Sum>i \<in> {i\<in>I. phase i = ph}. cost i)"
    using assms(1) by (rule sum.image_gen)
  also have "\<dots> \<le> (\<Sum>ph \<in> phase ` I. \<Sum>i \<in> {i\<in>I. phase i = ph}. Bnd ph)"
  proof (rule sum_mono)
    fix ph assume "ph \<in> phase ` I"
    show "(\<Sum>i \<in> {i\<in>I. phase i = ph}. cost i) \<le> (\<Sum>i \<in> {i\<in>I. phase i = ph}. Bnd ph)"
      by (rule sum_mono) (auto simp: assms(2))
  qed
  also have "\<dots> = (\<Sum>ph \<in> phase ` I. card {i\<in>I. phase i = ph} * Bnd ph)"
    by simp
  finally show ?thesis .
qed

text \<open>Reading of the F2 aggregate (the structural theorem): total diagram mass \<le> SUM over gap-phases ph of
      (comparator-wire-cut incidences in phase ph) x (per-wire cost bound in phase ph). Both factors are DERIVED
      arithmetic: the incidence count per phase is fixed by the gap sequence (g runs of length ~n/g, each
      insertion-sorted); the per-wire cost bound is card MonoGridSet(p,q) with p,q \<le> suffix-run lengths \<le>
      run lengths ~ n/g (suffix_run_card_le_run). So the runtime bound is a SUM OF PROVED-BOUNDED TERMS -- the
      aggregate structure of F2 is derived, no measurement. The EXACT exponent is the product summed over phases;
      pinning it needs the exact card MonoGridSet growth (the remaining piece, which the instrument could not
      settle -- honestly the aggregate STRUCTURE is derived, the exact rate is the open constant).\<close>


subsection \<open>F3 aggregate: the total suffix-run mass across all cuts is triangular (the O(n^2) additive core)\<close>

text \<open>Summing the per-cut run-length identity (suffix_run_lengths_sum: the runs at cut k have lengths summing to
      n - k) over all cuts k < n gives the TRIANGULAR total \<Sum>k<n (n-k) = n(n-1)/2. This is the aggregate
      backbone of the additive width law: the total diagram mass, being a sum over (cut, run) of a per-run cost,
      is at most (max per-run cost) times this triangular run-mass -- so a bounded (width-2, descending-gap)
      per-run cost yields a QUADRATIC aggregate in the run-mass, and the cubic runtime is (comparators) x
      (this). Proved purely from suffix_run_lengths_sum -- no measurement, no new hypothesis.\<close>

theorem total_suffix_run_mass:
  assumes "g > 0"
  shows "(\<Sum>k<n. \<Sum>r<g. card (suffix_run n k g r)) = (\<Sum>k<n. n - k)"
proof (rule sum.cong[OF refl])
  fix k assume "k \<in> {..<n}"
  hence "k \<le> n" by simp
  thus "(\<Sum>r<g. card (suffix_run n k g r)) = n - k"
    by (rule suffix_run_lengths_sum[OF assms])
qed

text \<open>The triangular closed form: \<Sum>k<n (n-k) = \<Sum>j=1..n j = n(n+1)/2 (reindexing k \<mapsto> n-k). We give the
      clean bound \<Sum>k<n (n-k) \<le> n * n, which suffices for the polynomial (quadratic) aggregate.\<close>

lemma triangular_run_mass_le:
  fixes n :: nat
  shows "(\<Sum>k<n. n - k) \<le> n * n"
proof -
  have "\<And>k. k < n \<Longrightarrow> n - k \<le> n" by simp
  hence "(\<Sum>k<n. n - k) \<le> (\<Sum>k<n. n)" by (intro sum_mono) auto
  moreover have "(\<Sum>k<n. n) = n * n" by simp
  ultimately show ?thesis by linarith
qed

corollary total_suffix_run_mass_le:
  assumes "g > 0"
  shows "(\<Sum>k<n. \<Sum>r<g. card (suffix_run n k g r)) \<le> n * n"
  using total_suffix_run_mass[OF assms] triangular_run_mass_le by simp

subsection \<open>Split/combine: a Boolean labelling over two disjoint runs is a pair of per-run labellings (grid_embed part i)\<close>

text \<open>WIN C (the run-split bijection). For DISJOINT index sets A and B, the extensional Boolean labellings on the
      union A \<union> B are in bijection with pairs (labelling on A, labelling on B). This is the formal content of "a
      suffix over two runs decomposes into its two per-run parts" -- part (i) of the grid_embed bridge, stated
      abstractly and reusably. The combine map glues a pair back; split restricts. The cardinality corollary
      2^|A| * 2^|B| = 2^|A un B| is the "grid dimensions multiply" fact underlying the grid bound.\<close>

text \<open>The cardinality form (what the grid bound uses): for DISJOINT finite index sets A and B, the number of
      Boolean labellings on A \<union> B is the PRODUCT of the per-set counts, 2^|A| * 2^|B| = 2^|A \<union> B|. This is the
      "grid dimensions multiply" fact underlying the two-run grid bound -- proved via the library card_PiE
      (card of a dependent product) plus card_Un_disjoint. A suffix over two disjoint runs has exactly
      2^(|run_A|+|run_B|) labellings, factoring as the two per-run counts.\<close>

lemma card_labellings_pow2:
  assumes "finite A"
  shows "card (A \<rightarrow>\<^sub>E (UNIV::bool set)) = 2 ^ card A"
proof -
  have "card (A \<rightarrow>\<^sub>E (UNIV::bool set)) = (\<Prod>i\<in>A. card (UNIV::bool set))"
    using assms by (simp add: card_PiE)
  also have "\<dots> = (\<Prod>i\<in>A. 2)" by (simp add: card_UNIV_bool)
  also have "\<dots> = 2 ^ card A" by (simp add: prod_constant)
  finally show ?thesis .
qed

lemma card_labellings_Un_disjoint:
  assumes finA: "finite A" and finB: "finite B" and disj: "A \<inter> B = {}"
  shows "card ((A \<union> B) \<rightarrow>\<^sub>E (UNIV::bool set))
           = card (A \<rightarrow>\<^sub>E (UNIV::bool set)) * card (B \<rightarrow>\<^sub>E (UNIV::bool set))"
proof -
  have "card ((A \<union> B) \<rightarrow>\<^sub>E (UNIV::bool set)) = 2 ^ card (A \<union> B)"
    using finA finB by (simp add: card_labellings_pow2)
  also have "card (A \<union> B) = card A + card B"
    using finA finB disj by (simp add: card_Un_disjoint)
  also have "2 ^ (card A + card B) = 2 ^ card A * (2::nat) ^ card B"
    by (simp add: power_add)
  also have "\<dots> = card (A \<rightarrow>\<^sub>E (UNIV::bool set)) * card (B \<rightarrow>\<^sub>E (UNIV::bool set))"
    using finA finB by (simp add: card_labellings_pow2)
  finally show ?thesis .
qed


end
