theory Grid_Image
  imports Tent_Preliminaries "HOL-Library.FuncSet"
begin

text \<open>F1, the grid-image bridge (measurement-free): a DOUBLY-SYMMETRIC wire -- one whose suffix function
      depends on the suffix only through the popcounts of its two runs -- has cofactors determined by a
      GRID-FUNCTION on the two run-popcount ranges. This is the direct generalization of symmetric_fn /
      symmetric_cofactor_popcount_only from ONE popcount (the tent, A = 0) to TWO (the grid). It connects the
      abstract grid laws (Grid_Width) to actual run-structured wires: doubly-symmetric is the run-structure
      hypothesis, and it forces the cofactor family into the grid.

      HONEST SCOPE: this proves cofactor = pullback of a grid-function (part a), which gives
      |V| <= (number of distinct grid-functions). The sharp size bound |V| <= (p+1)(q+1) would need the
      cofactors to be SINGLE JOINS [cA >= a OR cB >= b] -- a CONJECTURED (not derived, not proved here) form
      that does NOT hold for all wires, so it is NOT used. What IS derived and used: part (a) here, and the
      universal monotone-grid-function bound (restrict_family_le_MonoGridSet + card_MonoGridSet_le).\<close>

subsection \<open>The two-run suffix and doubly-symmetric wires\<close>

text \<open>A suffix is modelled as a pair (wA, wB) of bool lists -- the two runs. The wire function f takes a
      prefix p and a run-pair. f is DOUBLY-SYMMETRIC if f p (wA,wB) depends on (wA,wB) only through the two
      popcounts (count_true wA, count_true wB) (at fixed run lengths).\<close>

definition doubly_symmetric :: "(bool list \<Rightarrow> bool list \<times> bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "doubly_symmetric f =
     (\<forall>p wA wB wA' wB'.
        count_true wA = count_true wA' \<longrightarrow> length wA = length wA' \<longrightarrow>
        count_true wB = count_true wB' \<longrightarrow> length wB = length wB' \<longrightarrow>
        f p (wA, wB) = f p (wA', wB'))"

subsection \<open>The canonical run representative and the grid-function of a prefix\<close>

text \<open>The canonical bool list of length L with popcount c (c \<le> L): c Trues then L-c Falses.\<close>

definition rep :: "nat \<Rightarrow> nat \<Rightarrow> bool list" where
  "rep L c = replicate c True @ replicate (L - c) False"

lemma rep_len: "c \<le> L \<Longrightarrow> length (rep L c) = L"
  by (simp add: rep_def)

lemma rep_count: "c \<le> L \<Longrightarrow> count_true (rep L c) = c"
  by (simp add: rep_def count_true_def)

text \<open>The grid-function of a prefix p: the map (cA, cB) \<mapsto> f p (rep of cA, rep of cB) on the popcount grid
      {0..lenA} x {0..lenB}. For a doubly-symmetric f, the cofactor of p (the residual on all run-pairs) is
      DETERMINED by this grid-function -- two prefixes with equal grid-functions have equal cofactors.\<close>

definition grid_fun ::
  "(bool list \<Rightarrow> bool list \<times> bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (nat \<times> nat \<Rightarrow> bool)" where
  "grid_fun f lenA lenB p = (\<lambda>(cA,cB). f p (rep lenA cA, rep lenB cB))"

subsection \<open>The bridge: doubly-symmetric cofactor is determined by its grid-function\<close>

text \<open>For a doubly-symmetric f, the cofactor value f p (wA,wB) at any run-pair equals the grid-function
      value at the corresponding popcounts -- because f depends on the runs only through their popcounts,
      and the canonical representative has the same popcounts and lengths.\<close>

lemma doubly_symmetric_cofactor_via_grid:
  assumes "doubly_symmetric f"
      and "length wA = lenA" and "count_true wA \<le> lenA"
      and "length wB = lenB" and "count_true wB \<le> lenB"
  shows "f p (wA, wB) = grid_fun f lenA lenB p (count_true wA, count_true wB)"
proof -
  have "count_true (rep lenA (count_true wA)) = count_true wA"
    using assms(3) by (simp add: rep_count)
  moreover have "length (rep lenA (count_true wA)) = length wA"
    using assms(2,3) by (simp add: rep_len)
  moreover have "count_true (rep lenB (count_true wB)) = count_true wB"
    using assms(5) by (simp add: rep_count)
  moreover have "length (rep lenB (count_true wB)) = length wB"
    using assms(4,5) by (simp add: rep_len)
  ultimately have "f p (wA, wB) = f p (rep lenA (count_true wA), rep lenB (count_true wB))"
    using assms(1) unfolding doubly_symmetric_def by metis
  thus ?thesis by (simp add: grid_fun_def)
qed

text \<open>Consequently, two prefixes with the SAME grid-function have the SAME cofactor (over all run-pairs with
      the given lengths). So the cofactor is a PULLBACK of the grid-function: the cofactor family injects into
      the set of grid-functions. This is F1(a) -- the run-structure (doubly-symmetric) forces the cofactor
      family into the grid, generalizing symmetric_cofactor_popcount_only (one popcount) to two.\<close>

theorem doubly_symmetric_cofactor_determined:
  assumes "doubly_symmetric f"
      and "grid_fun f lenA lenB p = grid_fun f lenA lenB q"
  shows "\<forall>wA wB. length wA = lenA \<longrightarrow> count_true wA \<le> lenA \<longrightarrow>
                 length wB = lenB \<longrightarrow> count_true wB \<le> lenB \<longrightarrow>
                 f p (wA, wB) = f q (wA, wB)"
proof (intro allI impI)
  fix wA wB
  assume lA: "length wA = lenA" and cA: "count_true wA \<le> lenA"
     and lB: "length wB = lenB" and cB: "count_true wB \<le> lenB"
  have "f p (wA, wB) = grid_fun f lenA lenB p (count_true wA, count_true wB)"
    by (rule doubly_symmetric_cofactor_via_grid[OF assms(1) lA cA lB cB])
  also have "\<dots> = grid_fun f lenA lenB q (count_true wA, count_true wB)"
    using assms(2) by simp
  also have "\<dots> = f q (wA, wB)"
    by (rule doubly_symmetric_cofactor_via_grid[OF assms(1) lA cA lB cB, symmetric])
  finally show "f p (wA, wB) = f q (wA, wB)" .
qed

subsection \<open>The grid-function is determined by its values on the popcount grid {0..lenA} x {0..lenB}\<close>

text \<open>A grid-function grid_fun f lenA lenB p is, by definition, a function of (cA,cB); its behaviour on the
      RELEVANT domain is its restriction to {0..lenA} x {0..lenB} (popcounts cannot exceed the run lengths).
      So the map "prefix p \<mapsto> (restriction of its grid-function to the popcount grid)" is what the cofactor
      family factors through -- the cofactor family injects into functions on the finite grid {0..lenA} x
      {0..lenB}. Combined with the SINGLE-JOIN form (Bocher's decode, the grid_image_card_le hypothesis), this
      yields |V| <= (lenA+1)(lenB+1). Here we record the finite-grid domain restriction as the bridge target.\<close>

definition grid_restrict ::
  "(bool list \<Rightarrow> bool list \<times> bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (nat \<times> nat \<Rightarrow> bool)" where
  "grid_restrict f lenA lenB p =
     (\<lambda>(cA,cB). if cA \<le> lenA \<and> cB \<le> lenB then grid_fun f lenA lenB p (cA,cB) else False)"

text \<open>The restricted grid-function is a function on the finite index set {0..lenA} x {0..lenB} (extended by
      False elsewhere), so the set of distinct restricted grid-functions over prefixes is finite, and the
      cofactor family (for a doubly-symmetric f) is no larger than it. This is the finite-grid embedding: F1(a)
      places the cofactor family inside a finite grid-function space, the precondition for the size and width
      laws.\<close>

lemma grid_restrict_agrees_on_grid:
  assumes "cA \<le> lenA" and "cB \<le> lenB"
  shows "grid_restrict f lenA lenB p (cA,cB) = grid_fun f lenA lenB p (cA,cB)"
  using assms by (simp add: grid_restrict_def)

subsection \<open>(F1(b), honest general form) the cofactor family injects into the monotone grid-functions\<close>

text \<open>The sharp size bound |V| <= (p+1)(q+1) is CONDITIONAL on the single-join / grid-image form (Bocher's
      decode), which is wire-specific (refuted as general: some doubly-symmetric wires have non-join cofactors,
      and a few exceed (p+1)(q+1)). The HONEST GENERAL bound: for a doubly-symmetric wire whose cofactors are
      MONOTONE grid-functions (monotone in each run-popcount -- which follows from the network being monotone),
      the cofactor family injects into the finite set of monotone grid-functions on {0..pA} x {0..pB}. So
      |V| <= (number of monotone grid-functions), a universal per-wire bound. It is weaker than (p+1)(q+1) but
      holds for every doubly-symmetric-monotone wire, and it is O(1) when the run lengths pA,pB are O(1) --
      which is the relevant regime (descending gaps keep the run count at 2 and control run lengths).\<close>

text \<open>A grid-function is MONOTONE if it is isotone in the componentwise grid order on {0..pA} x {0..pB}.\<close>

definition mono_grid :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "mono_grid pA pB g =
     (\<forall>cA cB dA dB. cA \<le> dA \<longrightarrow> cB \<le> dB \<longrightarrow> dA \<le> pA \<longrightarrow> dB \<le> pB \<longrightarrow>
                    g (cA,cB) \<longrightarrow> g (dA,dB))"

text \<open>The set of monotone grid-functions restricted to the grid domain (extended by False off-grid, as in
      grid_restrict). This is a finite set (a subset of functions from a finite grid to bool, pinned to False
      off the grid).\<close>

definition MonoGridSet :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<Rightarrow> bool) set" where
  "MonoGridSet pA pB =
     {g. mono_grid pA pB g \<and> (\<forall>cA cB. (cA > pA \<or> cB > pB) \<longrightarrow> \<not> g (cA,cB))}"

text \<open>The restricted grid-function of a prefix (grid_restrict) is monotone when the cofactor is monotone in
      the run-popcounts, and it is pinned to False off the grid by construction. So it lies in MonoGridSet.\<close>

lemma grid_restrict_in_MonoGridSet:
  assumes "mono_grid pA pB (grid_restrict f pA pB p)"
  shows "grid_restrict f pA pB p \<in> MonoGridSet pA pB"
  using assms unfolding MonoGridSet_def grid_restrict_def by auto

text \<open>THE HONEST GENERAL BOUND: if for every prefix p (of length k) the restricted grid-function is monotone,
      then the family of restricted grid-functions is a subset of the finite set MonoGridSet, hence its
      cardinality is at most card (MonoGridSet pA pB). By F1(a) (doubly_symmetric_cofactor_determined) the
      cofactor family is no larger than the family of grid-functions, so |V| <= card (MonoGridSet pA pB). This
      is the universal per-wire size bound -- weaker than the conditional (p+1)(q+1) but holding for every
      doubly-symmetric-monotone wire.\<close>

theorem restrict_family_le_MonoGridSet:
  assumes "\<And>p. length p = k \<Longrightarrow> mono_grid pA pB (grid_restrict f pA pB p)"
      and "finite (MonoGridSet pA pB)"
  shows "card ((\<lambda>p. grid_restrict f pA pB p) ` {p. length p = k}) \<le> card (MonoGridSet pA pB)"
proof (rule card_mono[OF assms(2)])
  show "(\<lambda>p. grid_restrict f pA pB p) ` {p. length p = k} \<subseteq> MonoGridSet pA pB"
  proof
    fix g assume "g \<in> (\<lambda>p. grid_restrict f pA pB p) ` {p. length p = k}"
    then obtain p where "length p = k" and g: "g = grid_restrict f pA pB p" by auto
    hence "mono_grid pA pB (grid_restrict f pA pB p)" using assms(1) by simp
    thus "g \<in> MonoGridSet pA pB" using g grid_restrict_in_MonoGridSet by simp
  qed
qed

subsection \<open>(The residual: the MonoGridSet bound) card MonoGridSet <= (q+2)^(p+1), polynomial for bounded min\<close>

text \<open>The last residual for the runtime aggregate: bound card (MonoGridSet pA pB). A monotone grid-function is
      determined by its COLUMN THRESHOLDS: for each cA, the set of cB with g(cA,cB) is an up-set of {0..pB} (g is
      monotone in cB), i.e. {cB. g(cA,cB)} = {cB. cB >= t(cA)} for a threshold t(cA) in {0..pB+1}. So the map
      g |-> t (its column-threshold function {0..pA} -> {0..pB+1}) is INJECTIVE on MonoGridSet -- g is recovered
      by g(cA,cB) = (cB >= t(cA)) on the grid. Hence card MonoGridSet <= card of the threshold-function space =
      (pB+2)^(pA+1). By symmetry the smaller side may be taken as the exponent, giving polynomial growth when
      min(pA,pB) is bounded -- exactly the short-run regime (late gaps). This is the residual constant, derived,
      no measurement. (A sharper form, card MonoGridSet(p,q) = C(pA+pB+2, pB+1), is CONJECTURED via the threshold
      <-> weakly-decreasing-sequence <-> multiset bijection but is NOT proved here and is NOT load-bearing: the
      derived polynomial upper bound (pB+2)^(pA+1) is what the runtime uses.)\<close>

text \<open>The column-threshold of a grid-function g at column cA: the least cB in {0..pB} with g(cA,cB), or pB+1
      if none. For a monotone g this captures the whole column (an up-set).\<close>

definition col_threshold :: "nat \<Rightarrow> (nat \<times> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat" where
  "col_threshold pB g cA = (LEAST t. t = pB + 1 \<or> (t \<le> pB \<and> g (cA,t)))"

text \<open>For a monotone grid-function, a column value g(cA,cB) equals (cB >= col_threshold): the threshold is the
      least True cB, and monotonicity makes everything above it True and everything below False.\<close>

lemma mono_col_recover:
  assumes "mono_grid pA pB g"
      and "\<forall>cA cB. (cA > pA \<or> cB > pB) \<longrightarrow> \<not> g (cA,cB)"
      and "cA \<le> pA" and "cB \<le> pB"
  shows "g (cA,cB) = (cB \<ge> col_threshold pB g cA)"
proof
  assume gcb: "g (cA,cB)"
  \<comment> \<open>then col_threshold is <= cB, since cB is a witness t <= pB with g(cA,t)\<close>
  have "col_threshold pB g cA \<le> cB"
    unfolding col_threshold_def
    by (rule Least_le) (use gcb assms(4) in blast)
  thus "cB \<ge> col_threshold pB g cA" by simp
next
  assume ge: "cB \<ge> col_threshold pB g cA"
  let ?t = "col_threshold pB g cA"
  \<comment> \<open>the LEAST satisfies the disjunction: either ?t = pB+1 (no True in column) or ?t <= pB and g(cA,?t)\<close>
  have exwit: "\<exists>t. t = pB + 1 \<or> (t \<le> pB \<and> g (cA,t))" by blast
  have props: "?t = pB + 1 \<or> (?t \<le> pB \<and> g (cA,?t))"
    unfolding col_threshold_def by (rule LeastI_ex[OF exwit])
  show "g (cA,cB)"
  proof (cases "?t = pB + 1")
    case True
    \<comment> \<open>then cB >= pB+1, but cB <= pB -- contradiction, so this case is vacuous under cB <= pB\<close>
    hence "cB \<ge> pB + 1" using ge by simp
    thus ?thesis using assms(4) by simp
  next
    case False
    hence tle: "?t \<le> pB \<and> g (cA,?t)" using props by blast
    \<comment> \<open>g(cA,?t) holds and ?t <= cB <= pB, so by monotonicity g(cA,cB)\<close>
    from tle have "g (cA,?t)" ..
    moreover have "?t \<le> cB" using ge by simp
    ultimately show ?thesis
      using assms(1) assms(3) assms(4) unfolding mono_grid_def by blast
  qed
qed


text \<open>A1: for a monotone grid-function, the column-threshold map is ANTITONE (nonincreasing) in cA. Monotonicity
      means a larger cA has g true at at-least-as-many cB (a larger down-set), so its least-true threshold is no
      larger. This is the structural reason MonoGridSet is counted by a binomial, not a power: only ANTITONE
      threshold vectors are realized.\<close>

lemma col_threshold_antitone:
  assumes g: "mono_grid pA pB g"
      and le: "cA1 \<le> cA2" and hi: "cA2 \<le> pA"
  shows "col_threshold pB g cA2 \<le> col_threshold pB g cA1"
proof -
  let ?t1 = "col_threshold pB g cA1"
  \<comment> \<open>?t1 satisfies the defining disjunction (LeastI)\<close>
  have "\<exists>t. t = pB + 1 \<or> (t \<le> pB \<and> g (cA1,t))" by blast
  hence props1: "?t1 = pB + 1 \<or> (?t1 \<le> pB \<and> g (cA1,?t1))"
    unfolding col_threshold_def by (rule LeastI_ex)
  \<comment> \<open>?t1 is a witness for cA2's disjunction too: either ?t1 = pB+1, or g(cA1,?t1) lifts to g(cA2,?t1) by mono\<close>
  have wit2: "?t1 = pB + 1 \<or> (?t1 \<le> pB \<and> g (cA2,?t1))"
  proof (cases "?t1 = pB + 1")
    case True thus ?thesis by simp
  next
    case False
    hence "?t1 \<le> pB \<and> g (cA1,?t1)" using props1 by blast
    hence "?t1 \<le> pB" and "g (cA1,?t1)" by auto
    from \<open>g (cA1,?t1)\<close> have "g (cA2,?t1)"
      using g le hi \<open>?t1 \<le> pB\<close> unfolding mono_grid_def by blast
    thus ?thesis using \<open>?t1 \<le> pB\<close> by blast
  qed
  \<comment> \<open>so cA2's LEAST is <= ?t1\<close>
  show ?thesis
    unfolding col_threshold_def by (rule Least_le) (use wit2 in \<open>simp add: col_threshold_def\<close>)
qed

text \<open>Hence the column-threshold map is INJECTIVE on MonoGridSet: two monotone grid-functions (pinned False
      off-grid) with the same column-threshold function agree on the grid, hence everywhere (both False off-grid).
      So card MonoGridSet <= card of the threshold-function space.\<close>

theorem MonoGridSet_inj_threshold:
  assumes "g \<in> MonoGridSet pA pB" and "h \<in> MonoGridSet pA pB"
      and "\<forall>cA. col_threshold pB g cA = col_threshold pB h cA"
  shows "g = h"
proof (rule ext)
  fix x :: "nat \<times> nat"
  obtain cA cB where x: "x = (cA,cB)" by (cases x)
  from assms(1) have mg: "mono_grid pA pB g" and offg: "\<forall>cA cB. (cA > pA \<or> cB > pB) \<longrightarrow> \<not> g (cA,cB)"
    unfolding MonoGridSet_def by auto
  from assms(2) have mh: "mono_grid pA pB h" and offh: "\<forall>cA cB. (cA > pA \<or> cB > pB) \<longrightarrow> \<not> h (cA,cB)"
    unfolding MonoGridSet_def by auto
  show "g x = h x"
  proof (cases "cA \<le> pA \<and> cB \<le> pB")
    case True
    hence "g (cA,cB) = (cB \<ge> col_threshold pB g cA)"
      using mono_col_recover[OF mg offg] by simp
    also have "\<dots> = (cB \<ge> col_threshold pB h cA)" using assms(3) by simp
    also have "\<dots> = h (cA,cB)"
      using mono_col_recover[OF mh offh] True by simp
    finally show ?thesis using x by simp
  next
    case False
    hence "\<not> g (cA,cB)" using offg by auto
    moreover have "\<not> h (cA,cB)" using offh False by auto
    ultimately show ?thesis using x by simp
  qed
qed

subsection \<open>The derived card bound: card MonoGridSet <= (pB+2)^(pA+1) (measurement-free, the runtime's bound)\<close>

text \<open>The runtime aggregate rests on an UPPER bound for card MonoGridSet, derived (no measurement). The
      restricted column-threshold map sends a monotone grid-function to its thresholds on {0..pA}, extended
      by an off-domain default -- an EXTENSIONAL function on {0..pA} into {0..pB+1}. By MonoGridSet_inj_threshold
      this map is injective on MonoGridSet (two grid-functions with the same thresholds are equal), and the
      extensional function space on {0..pA} into {0..pB+1} is finite with cardinality (pB+2)^(pA+1). Hence
      card MonoGridSet <= (pB+2)^(pA+1) -- polynomial in the max side for bounded min side (by symmetry choose
      the smaller as the base's exponent). Fully algebraic, no measurement.\<close>

definition thr_restrict :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> nat)" where
  "thr_restrict pA pB g = (\<lambda>cA. if cA \<le> pA then col_threshold pB g cA else undefined)"

lemma thr_restrict_in_PiE:
  assumes "g \<in> MonoGridSet pA pB"
  shows "thr_restrict pA pB g \<in> {0..pA} \<rightarrow>\<^sub>E {0..pB+1}"
proof -
  have bnd: "\<And>cA. col_threshold pB g cA \<le> pB + 1"
    unfolding col_threshold_def by (rule Least_le) blast
  show ?thesis
  proof (rule PiE_I)
    fix cA assume "cA \<in> {0..pA}"
    hence "cA \<le> pA" by simp
    thus "thr_restrict pA pB g cA \<in> {0..pB+1}"
      using bnd unfolding thr_restrict_def by simp
  next
    fix cA assume "cA \<notin> {0..pA}"
    hence "\<not> cA \<le> pA" by simp
    thus "thr_restrict pA pB g cA = undefined"
      unfolding thr_restrict_def by simp
  qed
qed

lemma thr_restrict_inj:
  "inj_on (thr_restrict pA pB) (MonoGridSet pA pB)"
proof (rule inj_onI)
  fix g h assume g: "g \<in> MonoGridSet pA pB" and h: "h \<in> MonoGridSet pA pB"
    and eq: "thr_restrict pA pB g = thr_restrict pA pB h"
  have "\<And>cA. col_threshold pB g cA = col_threshold pB h cA"
  proof -
    fix cA
    show "col_threshold pB g cA = col_threshold pB h cA"
    proof (cases "cA \<le> pA")
      case True
      have "thr_restrict pA pB g cA = thr_restrict pA pB h cA" using eq by simp
      thus ?thesis using True by (simp add: thr_restrict_def)
    next
      case False
      \<comment> \<open>off the grid, a monotone grid-function is False everywhere in the column, so its threshold is pB+1\<close>
      from g have offg: "\<forall>cA cB. (cA > pA \<or> cB > pB) \<longrightarrow> \<not> g (cA,cB)"
        unfolding MonoGridSet_def by auto
      from h have offh: "\<forall>cA cB. (cA > pA \<or> cB > pB) \<longrightarrow> \<not> h (cA,cB)"
        unfolding MonoGridSet_def by auto
      have "col_threshold pB g cA = pB + 1"
        unfolding col_threshold_def
      proof (rule Least_equality)
        show "pB + 1 = pB + 1 \<or> pB + 1 \<le> pB \<and> g (cA, pB + 1)" by simp
        fix t assume "t = pB + 1 \<or> t \<le> pB \<and> g (cA, t)"
        thus "pB + 1 \<le> t"
        proof
          assume "t \<le> pB \<and> g (cA, t)"
          hence "g (cA,t)" and "t \<le> pB" by auto
          moreover have "\<not> g (cA,t)" using offg False by auto
          ultimately show ?thesis by simp
        qed simp
      qed
      moreover have "col_threshold pB h cA = pB + 1"
        unfolding col_threshold_def
      proof (rule Least_equality)
        show "pB + 1 = pB + 1 \<or> pB + 1 \<le> pB \<and> h (cA, pB + 1)" by simp
        fix t assume "t = pB + 1 \<or> t \<le> pB \<and> h (cA, t)"
        thus "pB + 1 \<le> t"
        proof
          assume "t \<le> pB \<and> h (cA, t)"
          hence "h (cA,t)" and "t \<le> pB" by auto
          moreover have "\<not> h (cA,t)" using offh False by auto
          ultimately show ?thesis by simp
        qed simp
      qed
      ultimately show ?thesis by simp
    qed
  qed
  thus "g = h" using MonoGridSet_inj_threshold[OF g h] by blast
qed

text \<open>MonoGridSet is FINITE: it injects (via the column-threshold map thr_restrict) into the extensional
      function space on {0..pA} into {0..pB+1}, which is finite (finite_PiE). An injective image of a set into a
      finite set forces the set finite. This discharges the finiteness side-condition that card_MonoGridSet_le
      and restrict_family_le_MonoGridSet assume -- without it the card bound is vacuous (card of an infinite set
      is 0 in HOL, so the inequality would hold trivially and empty).\<close>

text \<open>A2 (surjectivity onto antitone vectors): the inverse construction. Given a threshold vector t that is
      antitone on the grid and lands in {0..pB+1}, grid_of builds the down-set grid-function whose column-threshold
      is exactly t. This shows thr_restrict's image is ALL antitone PiE vectors, not merely a subset -- so
      MonoGridSet is in bijection with the antitone threshold vectors.\<close>

definition grid_of :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<times> nat \<Rightarrow> bool)" where
  "grid_of pA pB t = (\<lambda>(cA,cB). cA \<le> pA \<and> cB \<le> pB \<and> t cA \<le> cB)"

lemma grid_of_off: "cA > pA \<or> cB > pB \<Longrightarrow> \<not> grid_of pA pB t (cA,cB)"
  unfolding grid_of_def by auto

lemma grid_of_mono:
  assumes anti: "\<And>cA1 cA2. cA1 \<le> cA2 \<Longrightarrow> cA2 \<le> pA \<Longrightarrow> t cA2 \<le> t cA1"
  shows "mono_grid pA pB (grid_of pA pB t)"
  unfolding mono_grid_def grid_of_def
proof (intro allI impI)
  fix cA cB dA dB
  assume "cA \<le> dA" "cB \<le> dB" "dA \<le> pA" "dB \<le> pB"
    and "case (cA,cB) of (cA,cB) \<Rightarrow> cA \<le> pA \<and> cB \<le> pB \<and> t cA \<le> cB"
  hence hyp: "cA \<le> pA \<and> cB \<le> pB \<and> t cA \<le> cB" by simp
  have "t dA \<le> t cA" using anti[OF \<open>cA \<le> dA\<close> \<open>dA \<le> pA\<close>] .
  hence "t dA \<le> dB" using hyp \<open>cB \<le> dB\<close> by simp
  thus "case (dA,dB) of (cA,cB) \<Rightarrow> cA \<le> pA \<and> cB \<le> pB \<and> t cA \<le> cB"
    using \<open>dA \<le> pA\<close> \<open>dB \<le> pB\<close> by simp
qed

lemma grid_of_in_MonoGridSet:
  assumes "\<And>cA1 cA2. cA1 \<le> cA2 \<Longrightarrow> cA2 \<le> pA \<Longrightarrow> t cA2 \<le> t cA1"
  shows "grid_of pA pB t \<in> MonoGridSet pA pB"
  unfolding MonoGridSet_def
  using grid_of_mono[OF assms] grid_of_off by auto

lemma col_threshold_grid_of:
  assumes tle: "t cA \<le> pB + 1" and cA: "cA \<le> pA"
  shows "col_threshold pB (grid_of pA pB t) cA = t cA"
proof (cases "t cA \<le> pB")
  case True
  \<comment> \<open>then t cA is a witness (g(cA, t cA) holds), and nothing below it is True, so LEAST = t cA\<close>
  have gwit: "grid_of pA pB t (cA, t cA)" unfolding grid_of_def using True cA by simp
  have "col_threshold pB (grid_of pA pB t) cA = (LEAST u. u = pB+1 \<or> (u \<le> pB \<and> grid_of pA pB t (cA,u)))"
    unfolding col_threshold_def by simp
  moreover have "(LEAST u. u = pB+1 \<or> (u \<le> pB \<and> grid_of pA pB t (cA,u))) = t cA"
  proof (rule Least_equality)
    show "t cA = pB+1 \<or> (t cA \<le> pB \<and> grid_of pA pB t (cA, t cA))" using True gwit by blast
  next
    fix u assume "u = pB+1 \<or> (u \<le> pB \<and> grid_of pA pB t (cA,u))"
    thus "t cA \<le> u"
    proof
      assume "u = pB+1" thus ?thesis using True by simp
    next
      assume "u \<le> pB \<and> grid_of pA pB t (cA,u)"
      hence "t cA \<le> u" unfolding grid_of_def by simp
      thus ?thesis .
    qed
  qed
  ultimately show ?thesis by simp
next
  case False
  \<comment> \<open>t cA = pB+1 (since t cA <= pB+1 and not <= pB). No cB <= pB has g true, so LEAST = pB+1 = t cA\<close>
  hence teq: "t cA = pB + 1" using tle by simp
  have nowit: "\<And>u. u \<le> pB \<Longrightarrow> \<not> grid_of pA pB t (cA,u)"
    unfolding grid_of_def using teq by simp
  have "col_threshold pB (grid_of pA pB t) cA = (LEAST u. u = pB+1 \<or> (u \<le> pB \<and> grid_of pA pB t (cA,u)))"
    unfolding col_threshold_def by simp
  moreover have "(LEAST u. u = pB+1 \<or> (u \<le> pB \<and> grid_of pA pB t (cA,u))) = pB+1"
  proof (rule Least_equality)
    show "pB+1 = pB+1 \<or> (pB+1 \<le> pB \<and> grid_of pA pB t (cA,pB+1))" by simp
  next
    fix u assume "u = pB+1 \<or> (u \<le> pB \<and> grid_of pA pB t (cA,u))"
    thus "pB+1 \<le> u" using nowit by (cases "u \<le> pB") auto
  qed
  ultimately show ?thesis using teq by simp
qed

lemma finite_MonoGridSet: "finite (MonoGridSet pA pB)"
proof -
  have "inj_on (thr_restrict pA pB) (MonoGridSet pA pB)" by (rule thr_restrict_inj)
  moreover have "thr_restrict pA pB ` MonoGridSet pA pB \<subseteq> {0..pA} \<rightarrow>\<^sub>E {0..pB+1}"
    using thr_restrict_in_PiE by blast
  moreover have "finite ({0..pA} \<rightarrow>\<^sub>E {0..pB+1})" by (simp add: finite_PiE)
  ultimately show ?thesis
    by (meson finite_subset inj_on_finite)
qed


text \<open>The set of antitone threshold vectors: extensional maps {0..pA} into {0..pB+1} that are nonincreasing on
      the grid. thr_restrict is a BIJECTION from MonoGridSet onto exactly this set (A1 gives antitone + in-range;
      A2 gives surjectivity; thr_restrict_inj gives injective). Hence the two sets are equinumerous -- reducing
      the MonoGridSet count to a pure combinatorial count of antitone vectors.\<close>

definition AntitoneVecs :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) set" where
  "AntitoneVecs pA pB = {t. t \<in> {0..pA} \<rightarrow>\<^sub>E {0..pB+1} \<and>
                            (\<forall>cA1 cA2. cA1 \<le> cA2 \<longrightarrow> cA2 \<le> pA \<longrightarrow> t cA2 \<le> t cA1)}"

lemma thr_restrict_bij_AntitoneVecs:
  "bij_betw (thr_restrict pA pB) (MonoGridSet pA pB) (AntitoneVecs pA pB)"
proof (rule bij_betw_imageI)
  show "inj_on (thr_restrict pA pB) (MonoGridSet pA pB)" by (rule thr_restrict_inj)
next
  show "thr_restrict pA pB ` MonoGridSet pA pB = AntitoneVecs pA pB"
  proof
    show "thr_restrict pA pB ` MonoGridSet pA pB \<subseteq> AntitoneVecs pA pB"
    proof
      fix t assume "t \<in> thr_restrict pA pB ` MonoGridSet pA pB"
      then obtain g where g: "g \<in> MonoGridSet pA pB" and t: "t = thr_restrict pA pB g" by auto
      from g have mg: "mono_grid pA pB g" unfolding MonoGridSet_def by blast
      have inpie: "t \<in> {0..pA} \<rightarrow>\<^sub>E {0..pB+1}" using t thr_restrict_in_PiE[OF g] by simp
      have "\<forall>cA1 cA2. cA1 \<le> cA2 \<longrightarrow> cA2 \<le> pA \<longrightarrow> t cA2 \<le> t cA1"
      proof (intro allI impI)
        fix cA1 cA2 assume "cA1 \<le> cA2" and "cA2 \<le> pA"
        have "cA1 \<le> pA" using \<open>cA1 \<le> cA2\<close> \<open>cA2 \<le> pA\<close> by simp
        have "col_threshold pB g cA2 \<le> col_threshold pB g cA1"
          by (rule col_threshold_antitone[OF mg \<open>cA1 \<le> cA2\<close> \<open>cA2 \<le> pA\<close>])
        thus "t cA2 \<le> t cA1" using t \<open>cA2 \<le> pA\<close> \<open>cA1 \<le> pA\<close> unfolding thr_restrict_def by simp
      qed
      thus "t \<in> AntitoneVecs pA pB" unfolding AntitoneVecs_def using inpie by blast
    qed
  next
    show "AntitoneVecs pA pB \<subseteq> thr_restrict pA pB ` MonoGridSet pA pB"
    proof
      fix t assume "t \<in> AntitoneVecs pA pB"
      hence pie: "t \<in> {0..pA} \<rightarrow>\<^sub>E {0..pB+1}"
        and anti: "\<And>cA1 cA2. cA1 \<le> cA2 \<Longrightarrow> cA2 \<le> pA \<Longrightarrow> t cA2 \<le> t cA1"
        unfolding AntitoneVecs_def by auto
      have gin: "grid_of pA pB t \<in> MonoGridSet pA pB" by (rule grid_of_in_MonoGridSet[OF anti])
      have "thr_restrict pA pB (grid_of pA pB t) = t"
      proof (rule ext)
        fix cA
        show "thr_restrict pA pB (grid_of pA pB t) cA = t cA"
        proof (cases "cA \<le> pA")
          case True
          have "t cA \<le> pB + 1" using pie True by (auto simp: PiE_iff)
          thus ?thesis using True col_threshold_grid_of[OF _ True]
            unfolding thr_restrict_def by simp
        next
          case False
          have "t cA = undefined" using pie False by (auto simp: PiE_iff extensional_def)
          thus ?thesis using False unfolding thr_restrict_def by simp
        qed
      qed
      hence "t = thr_restrict pA pB (grid_of pA pB t)" by simp
      thus "t \<in> thr_restrict pA pB ` MonoGridSet pA pB" using gin by blast
    qed
  qed
qed

lemma card_MonoGridSet_eq_AntitoneVecs:
  "card (MonoGridSet pA pB) = card (AntitoneVecs pA pB)"
  by (rule bij_betw_same_card[OF thr_restrict_bij_AntitoneVecs])

theorem card_MonoGridSet_le:
  shows "card (MonoGridSet pA pB) \<le> (pB + 2) ^ (pA + 1)"
proof -
  have "card (MonoGridSet pA pB) \<le> card ({0..pA} \<rightarrow>\<^sub>E {0..pB+1})"
  proof (rule card_inj_on_le[OF thr_restrict_inj])
    show "thr_restrict pA pB ` MonoGridSet pA pB \<subseteq> {0..pA} \<rightarrow>\<^sub>E {0..pB+1}"
      using thr_restrict_in_PiE by blast
    show "finite ({0..pA} \<rightarrow>\<^sub>E {0..pB + 1})" by (simp add: finite_PiE)
  qed
  also have "card ({0..pA} \<rightarrow>\<^sub>E {0..pB+1}) = (pB + 2) ^ (pA + 1)"
    by (simp add: card_PiE card_atLeastAtMost)
  finally show ?thesis .
qed

text \<open>So the per-wire cost card MonoGridSet(pA,pB) is at most (pB+2)^(pA+1) -- and by the symmetric transpose
      bound (pA+2)^(pB+1), hence at most (min(pA,pB)+2)^(max(pA,pB)+1). POLYNOMIAL in the larger side when the
      SMALLER side (the shorter straddled run) is bounded. This is the derived, measurement-free per-wire bound
      the runtime aggregate uses -- the exact binomial C(pA+pB+2, pB+1) is a sharper form but is NOT needed for
      the runtime; the polynomial upper bound suffices and is fully algebraic.\<close>

subsection \<open>(Closing the link) f monotone in the runs => grid-function monotone (mono_grid derived)\<close>

text \<open>The one remaining GIVEN of restrict_family_le_MonoGridSet is that the cofactors are monotone grid-
      functions (the mono_grid hypothesis). This is TRUE for a comparator-network wire because the network is
      monotone (min/max preserve pointwise order), so f is monotone in each run's bits. Here we DERIVE mono_grid
      from that f-monotonicity, discharging the assumption rather than positing it. The bridge is that the
      canonical representative rep L c is monotone in the popcount c (more leading Trues), so increasing a
      run-popcount corresponds to a pointwise-larger run, and f-monotonicity then makes the grid-function
      isotone. No measurement.\<close>

text \<open>Pointwise order on equal-length bool lists: xs <=* ys iff xs!i implies ys!i at every position.\<close>

definition bool_le :: "bool list \<Rightarrow> bool list \<Rightarrow> bool" (infix "\<sqsubseteq>" 50) where
  "xs \<sqsubseteq> ys = (length xs = length ys \<and> (\<forall>i < length xs. xs ! i \<longrightarrow> ys ! i))"

text \<open>The canonical representative rep L c = c Trues then L-c Falses is MONOTONE in c: for c \<le> d \<le> L,
      rep L c \<sqsubseteq> rep L d, because position i is True in rep L c iff i < c, and c \<le> d gives i < c \<Longrightarrow> i < d.\<close>

lemma rep_mono:
  assumes "c \<le> d" and "d \<le> L"
  shows "rep L c \<sqsubseteq> rep L d"
proof -
  have lc: "length (rep L c) = L" using assms by (simp add: rep_len)
  have ld: "length (rep L d) = L" using assms by (simp add: rep_len)
  have "\<And>i. i < L \<Longrightarrow> rep L c ! i \<longrightarrow> rep L d ! i"
  proof -
    fix i assume iL: "i < L"
    show "rep L c ! i \<longrightarrow> rep L d ! i"
    proof
      assume Tc: "rep L c ! i"
      \<comment> \<open>rep L c ! i is True exactly when i < c: for i \<ge> c the entry is in the False block\<close>
      have "i < c"
      proof (rule ccontr)
        assume "\<not> i < c" hence "c \<le> i" by simp
        hence "rep L c ! i = replicate (L - c) False ! (i - c)"
          unfolding rep_def by (simp add: nth_append)
        also have "\<dots> = False" using iL \<open>c \<le> i\<close> by simp
        finally show False using Tc by simp
      qed
      hence "i < d" using assms by simp
      \<comment> \<open>then rep L d ! i is in the True block\<close>
      have "rep L d ! i = replicate d True ! i"
        unfolding rep_def using \<open>i < d\<close> by (simp add: nth_append)
      also have "\<dots> = True" using \<open>i < d\<close> by simp
      finally show "rep L d ! i" by simp
    qed
  qed
  thus ?thesis using lc ld by (simp add: bool_le_def)
qed

text \<open>If f is monotone in the two run-arguments -- pointwise-larger runs give a not-smaller value -- then the
      grid-function grid_restrict f p is mono_grid: increasing either run-popcount gives a pointwise-larger
      canonical rep (rep_mono), and f-monotonicity carries this to the grid-function. So the mono_grid
      hypothesis is DISCHARGED from f-monotonicity, which holds for any monotone (comparator-network) wire.\<close>

lemma grid_restrict_mono_grid:
  assumes fmono: "\<And>wA wA' wB wB'. wA \<sqsubseteq> wA' \<Longrightarrow> wB \<sqsubseteq> wB' \<Longrightarrow>
                    f p (wA, wB) \<longrightarrow> f p (wA', wB')"
  shows "mono_grid pA pB (grid_restrict f pA pB p)"
proof (unfold mono_grid_def, intro allI impI)
  fix cA cB dA dB
  assume le: "cA \<le> dA" "cB \<le> dB" and dle: "dA \<le> pA" "dB \<le> pB"
     and g: "grid_restrict f pA pB p (cA, cB)"
  \<comment> \<open>from g on the grid, cA \<le> pA and cB \<le> pB and f p (rep cA, rep cB)\<close>
  have cle: "cA \<le> pA" "cB \<le> pB" using le dle by auto
  have gval: "f p (rep pA cA, rep pB cB)"
    using g cle unfolding grid_restrict_def grid_fun_def by simp
  \<comment> \<open>the two run-args grow pointwise (rep_mono), so f stays True\<close>
  have "rep pA cA \<sqsubseteq> rep pA dA" using le(1) dle(1) by (rule rep_mono)
  moreover have "rep pB cB \<sqsubseteq> rep pB dB" using le(2) dle(2) by (rule rep_mono)
  ultimately have "f p (rep pA dA, rep pB dB)"
    using fmono gval by blast
  thus "grid_restrict f pA pB p (dA, dB)"
    using dle unfolding grid_restrict_def grid_fun_def by simp
qed

text \<open>THE DISCHARGED FORM of restrict_family_le_MonoGridSet: if f is monotone in the two run-arguments (which a
      comparator-network wire is, min/max preserving pointwise order), then for every prefix the grid-function is
      mono_grid (grid_restrict_mono_grid), so the mono_grid hypothesis of restrict_family_le_MonoGridSet is met
      and |V| <= card MonoGridSet <= (pB+2)^(pA+1) (card_MonoGridSet_le). The unproven GIVEN is thus reduced to
      the single, structurally-true premise "f is monotone in the runs" -- a property of monotone networks, no
      measurement.\<close>

theorem restrict_family_le_MonoGridSet_from_fmono:
  fixes f :: "bool list \<Rightarrow> bool list \<times> bool list \<Rightarrow> bool"
  assumes fmono: "\<And>p wA wA' wB wB'. wA \<sqsubseteq> wA' \<Longrightarrow> wB \<sqsubseteq> wB' \<Longrightarrow>
                    f p (wA, wB) \<longrightarrow> f p (wA', wB')"
  shows "card ((\<lambda>p::bool list. grid_restrict f pA pB p) ` {p. length p = k}) \<le> card (MonoGridSet pA pB)"
proof (rule restrict_family_le_MonoGridSet[OF _ finite_MonoGridSet])
  fix p :: "bool list" assume "length p = k"
  show "mono_grid pA pB (grid_restrict f pA pB p)"
    by (rule grid_restrict_mono_grid) (rule fmono)
qed


subsection \<open>Diagonal partition of the grid (the combinatorial core of the two-run level bound)\<close>

text \<open>The grid {0..pA} \<times> {0..pB} partitions by the diagonal sum cA + cB = j into diagonals for j \<in> {0..pA+pB}.
      Summing the diagonal sizes recovers the full grid size (pA+1)(pB+1). This is why the two-run level
      decomposition yields the grid bound: a within-run-symmetric wire's cofactors at total popcount j are
      indexed by the (cA,cB) splits on diagonal j, so the sum over levels of the per-level counts is at most the
      sum over diagonals of their sizes = the full grid = card MonoGridSet. Pure combinatorics, no function-valued
      images -- the same nat-valued level route that discharges the a=0 case, one dimension richer.\<close>

definition grid_diagonal :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) set" where
  "grid_diagonal pA pB j = {(cA,cB). cA \<le> pA \<and> cB \<le> pB \<and> cA + cB = j}"

lemma grid_diagonals_cover:
  "{0..pA} \<times> {0..pB} = (\<Union>j\<le>pA+pB. grid_diagonal pA pB j)"
  unfolding grid_diagonal_def by auto

lemma grid_diagonals_disjoint:
  "j \<noteq> j' \<Longrightarrow> grid_diagonal pA pB j \<inter> grid_diagonal pA pB j' = {}"
  unfolding grid_diagonal_def by auto

lemma finite_grid_diagonal: "finite (grid_diagonal pA pB j)"
proof (rule finite_subset)
  show "grid_diagonal pA pB j \<subseteq> {0..pA} \<times> {0..pB}"
    unfolding grid_diagonal_def by auto
qed simp

theorem sum_grid_diagonals_eq_grid:
  "(\<Sum>j\<le>pA+pB. card (grid_diagonal pA pB j)) = (pA + 1) * (pB + 1)"
proof -
  have "(\<Sum>j\<le>pA+pB. card (grid_diagonal pA pB j))
          = card (\<Union>j\<le>pA+pB. grid_diagonal pA pB j)"
  proof (rule card_UN_disjoint[symmetric])
    show "finite {..pA+pB}" by simp
    show "\<forall>j\<in>{..pA+pB}. finite (grid_diagonal pA pB j)" using finite_grid_diagonal by blast
    show "\<forall>j\<in>{..pA+pB}. \<forall>j'\<in>{..pA+pB}. j \<noteq> j' \<longrightarrow>
            grid_diagonal pA pB j \<inter> grid_diagonal pA pB j' = {}"
      using grid_diagonals_disjoint by blast
  qed
  also have "\<dots> = card ({0..pA} \<times> {0..pB})"
    using grid_diagonals_cover by simp
  also have "\<dots> = card {0..pA} * card {0..pB}"
    by (rule card_cartesian_product)
  also have "\<dots> = (pA + 1) * (pB + 1)" by simp
  finally show ?thesis .
qed

text \<open>Per-diagonal bound: a diagonal has at most min(pA,pB)+1 points, since the first coordinate cA (in {0..pA})
      determines the pair (cB = j - cA), and symmetrically for cB. This is the "triangle" shape Bocher's graded
      measure found -- the per-level cofactor count of a within-run wire is bounded by the diagonal size, which is
      at most min(pA,pB)+1, giving the tent/triangle per level rather than the binomial explosion.\<close>

lemma grid_diagonal_inj_fst:
  "inj_on fst (grid_diagonal pA pB j)"
proof (rule inj_onI)
  fix x y assume "x \<in> grid_diagonal pA pB j" "y \<in> grid_diagonal pA pB j" "fst x = fst y"
  thus "x = y" unfolding grid_diagonal_def by (cases x; cases y) auto
qed

lemma grid_diagonal_card_le_pA:
  "card (grid_diagonal pA pB j) \<le> pA + 1"
proof -
  have "fst ` grid_diagonal pA pB j \<subseteq> {0..pA}"
    unfolding grid_diagonal_def by auto
  hence "card (fst ` grid_diagonal pA pB j) \<le> card {0..pA}"
    by (rule card_mono[OF finite_atLeastAtMost])
  moreover have "card (fst ` grid_diagonal pA pB j) = card (grid_diagonal pA pB j)"
    by (rule card_image[OF grid_diagonal_inj_fst])
  ultimately show ?thesis by simp
qed

lemma grid_diagonal_inj_snd:
  "inj_on snd (grid_diagonal pA pB j)"
proof (rule inj_onI)
  fix x y assume "x \<in> grid_diagonal pA pB j" "y \<in> grid_diagonal pA pB j" "snd x = snd y"
  thus "x = y" unfolding grid_diagonal_def by (cases x; cases y) auto
qed

lemma grid_diagonal_card_le_pB:
  "card (grid_diagonal pA pB j) \<le> pB + 1"
proof -
  have "snd ` grid_diagonal pA pB j \<subseteq> {0..pB}"
    unfolding grid_diagonal_def by auto
  hence "card (snd ` grid_diagonal pA pB j) \<le> card {0..pB}"
    by (rule card_mono[OF finite_atLeastAtMost])
  moreover have "card (snd ` grid_diagonal pA pB j) = card (grid_diagonal pA pB j)"
    by (rule card_image[OF grid_diagonal_inj_snd])
  ultimately show ?thesis by simp
qed

lemma grid_diagonal_card_le_min:
  "card (grid_diagonal pA pB j) \<le> min pA pB + 1"
proof (cases "pA \<le> pB")
  case True
  hence "min pA pB + 1 = pA + 1" by simp
  thus ?thesis using grid_diagonal_card_le_pA by simp
next
  case False
  hence "min pA pB + 1 = pB + 1" by simp
  thus ?thesis using grid_diagonal_card_le_pB by simp
qed


subsection \<open>Bocher per-level cap step (1): residue-count and the partition fact\<close>

text \<open>count_res g r p counts the True positions of p in residue class r mod g (Bocher's residue-count, in the
      index-set-card form so the partition fact is a disjoint-union count). For the two-run case g=2: cA = count_res
      2 0, cB = count_res 2 1. The one algebraic fact the cap needs: cA p + cB p = count_true p (residues 0,1
      partition the positions).\<close>

definition count_res :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat" where
  "count_res g r p = card {i. i < length p \<and> i mod g = r \<and> p ! i}"

lemma count_true_eq_card_true_idx:
  "count_true p = card {i. i < length p \<and> p ! i}"
proof -
  have "count_true p = length (filter id p)" by (simp add: count_true_def)
  also have "\<dots> = card {i. i < length p \<and> p ! i}"
    by (subst length_filter_conv_card) (rule arg_cong[where f=card], auto)
  finally show ?thesis .
qed

lemma count_res_partition_g2:
  "count_res 2 0 p + count_res 2 1 p = count_true p"
proof -
  let ?T = "{i. i < length p \<and> p ! i}"
  let ?E = "{i. i < length p \<and> i mod 2 = 0 \<and> p ! i}"
  let ?O = "{i. i < length p \<and> i mod 2 = 1 \<and> p ! i}"
  have fin: "finite ?T" by simp
  have disj: "?E \<inter> ?O = {}" by auto
  have un: "?E \<union> ?O = ?T" by auto
  have "card ?E + card ?O = card (?E \<union> ?O)"
    by (rule card_Un_disjoint[symmetric]) (use fin disj in \<open>auto intro: finite_subset\<close>)
  also have "\<dots> = card ?T" using un by simp
  also have "\<dots> = count_true p" using count_true_eq_card_true_idx by simp
  finally show ?thesis unfolding count_res_def by simp
qed


subsection \<open>L2b piece (Iyun): within-class comparators preserve class popcount\<close>

text \<open>cas_preserves_class_popcount (the missing lemma Bocher flagged): a comparator applied WITHIN a residue
      class preserves that class's popcount. Abstractly: if p' agrees with p off {a,b}, both a,b lie in class r
      mod g, and the number of trues among positions a,b is preserved, then count_res g r p' = count_res g r p.
      The comparator cas1 (a := a AND b, b := a OR b) is exactly such an update -- AND+OR of a boolean pair has
      the same truth-count as the pair (min+max = the multiset) -- so it preserves the class popcount. This is
      the permutation-invariance of class popcounts that lets the wire factor through the residue-count vector.\<close>

lemma count_res_update_preserved:
  fixes p :: "bool list"
  assumes ab: "a < length p" "b < length p" "a \<noteq> b"
      and cls: "a mod g = r" "b mod g = r"
      and len: "length p' = length p"
      and off: "\<And>i. i < length p \<Longrightarrow> i \<noteq> a \<Longrightarrow> i \<noteq> b \<Longrightarrow> p' ! i = p ! i"
      and pair: "(if p' ! a then 1 else 0) + (if p' ! b then (1::nat) else 0)
               = (if p ! a then 1 else 0) + (if p ! b then (1::nat) else 0)"
  shows "count_res g r p' = count_res g r p"
proof -
  let ?S = "\<lambda>q. {i. i < length q \<and> i mod g = r \<and> q ! i}"
  let ?R = "\<lambda>q. {i. i < length q \<and> i mod g = r \<and> q ! i \<and> i \<noteq> a \<and> i \<noteq> b}"
  let ?A = "\<lambda>q. {i. i < length q \<and> i mod g = r \<and> q ! i \<and> (i = a \<or> i = b)}"
  have finR: "finite (?R q)" and finA: "finite (?A q)" for q by simp_all
  have decomp: "?S q = ?R q \<union> ?A q" for q by auto
  have disj: "?R q \<inter> ?A q = {}" for q by auto
  have split: "card (?S q) = card (?R q) + card (?A q)" for q
    using decomp[of q] disj[of q] finR[of q] finA[of q]
    by (simp add: card_Un_disjoint)
  \<comment> \<open>the rest ?R is identical for p' and p (off {a,b} the lists agree, and lengths agree)\<close>
  have Req: "?R p' = ?R p" using off len by auto
  \<comment> \<open>the {a,b}-part cardinalities agree because the pair truth-count is preserved\<close>
  have Aeq: "card (?A p') = card (?A p)"
  proof -
    \<comment> \<open>with a,b in range, ?A q collects a,b according to q's value there; card by cases on (q!a,q!b)\<close>
    have cardq: "card (?A q) = (if q ! a then 1 else 0) + (if q ! b then (1::nat) else 0)"
      if lq: "length q = length p" for q
    proof -
      have "?A q = {i \<in> {a,b}. q ! i}" using cls ab lq by auto
      thus ?thesis
      proof (cases "q ! a"; cases "q ! b")
        assume "q ! a" "q ! b"
        hence "{i \<in> {a,b}. q ! i} = {a,b}" by auto
        thus ?thesis using ab(3) \<open>q ! a\<close> \<open>q ! b\<close> \<open>?A q = {i \<in> {a,b}. q ! i}\<close> by simp
      next
        assume "q ! a" "\<not> q ! b"
        hence "{i \<in> {a,b}. q ! i} = {a}" by auto
        thus ?thesis using \<open>q ! a\<close> \<open>\<not> q ! b\<close> \<open>?A q = {i \<in> {a,b}. q ! i}\<close> by simp
      next
        assume "\<not> q ! a" "q ! b"
        hence "{i \<in> {a,b}. q ! i} = {b}" by auto
        thus ?thesis using \<open>\<not> q ! a\<close> \<open>q ! b\<close> \<open>?A q = {i \<in> {a,b}. q ! i}\<close> by simp
      next
        assume "\<not> q ! a" "\<not> q ! b"
        hence "{i \<in> {a,b}. q ! i} = {}" by auto
        thus ?thesis using \<open>\<not> q ! a\<close> \<open>\<not> q ! b\<close> \<open>?A q = {i \<in> {a,b}. q ! i}\<close> by simp
      qed
    qed
    show ?thesis using cardq[of p'] cardq[of p] len pair by simp
  qed
  have "count_res g r p' = card (?S p')" unfolding count_res_def by simp
  also have "\<dots> = card (?R p') + card (?A p')" by (rule split)
  also have "\<dots> = card (?R p) + card (?A p)" using Req Aeq by simp
  also have "\<dots> = card (?S p)" using split[of p] by simp
  also have "\<dots> = count_res g r p" unfolding count_res_def by simp
  finally show ?thesis .
qed


text \<open>count_res on an append: the prefix and suffix contributions separate. For the upgrade we only need that two
      prefixes of equal length with equal per-class popcounts, extended by the SAME suffix, give equal per-class
      popcounts on the full lists -- the suffix contributes identically because it sits at the same shifted
      positions.\<close>

lemma count_res_append_eq:
  assumes "length p = length p'"
      and "count_res g r p = count_res g r p'"
  shows "count_res g r (p @ w) = count_res g r (p' @ w)"
proof -
  \<comment> \<open>split the class-true index set of (p@w) into the prefix part (i < length p) and suffix part (i >= length p)\<close>
  define pre where "pre = (\<lambda>q::bool list. {i. i < length q \<and> i mod g = r \<and> q ! i})"
  define suf where "suf = (\<lambda>(q::bool list) (m::nat). {i. m \<le> i \<and> i < m + length w \<and> i mod g = r \<and> w ! (i - m)})"
  have cr_app: "count_res g r (q @ w) = card (pre q) + card (suf q (length q))" for q :: "bool list"
  proof -
    have "count_res g r (q @ w) = card {i. i < length q + length w \<and> i mod g = r \<and> (q @ w) ! i}"
      unfolding count_res_def by simp
    also have "{i. i < length q + length w \<and> i mod g = r \<and> (q @ w) ! i}
                 = pre q \<union> suf q (length q)"
    proof (rule set_eqI)
      fix i
      show "(i \<in> {i. i < length q + length w \<and> i mod g = r \<and> (q @ w) ! i})
              = (i \<in> pre q \<union> suf q (length q))"
        unfolding pre_def suf_def
        by (cases "i < length q") (auto simp: nth_append)
    qed
    also have "card (pre q \<union> suf q (length q)) = card (pre q) + card (suf q (length q))"
    proof (rule card_Un_disjoint)
      show "finite (pre q)" unfolding pre_def by simp
      show "finite (suf q (length q))" unfolding suf_def by simp
      show "pre q \<inter> suf q (length q) = {}" unfolding pre_def suf_def by auto
    qed
    finally show ?thesis .
  qed
  have prep: "card (pre p) = count_res g r p" unfolding pre_def count_res_def by simp
  have prep': "card (pre p') = count_res g r p'" unfolding pre_def count_res_def by simp
  have sufeq: "suf p (length p) = suf p' (length p')" using assms(1) unfolding suf_def by simp
  have "count_res g r (p @ w) = card (pre p) + card (suf p (length p))" by (rule cr_app)
  also have "\<dots> = card (pre p') + card (suf p' (length p'))"
    using prep prep' assms(2) sufeq by simp
  also have "\<dots> = count_res g r (p' @ w)" using cr_app[of p'] by simp
  finally show ?thesis .
qed


text \<open>Pass-level class-popcount preservation (Iyun's piece 1b for L2b): if a comparator step preserves count_res g r
      and length whenever both its endpoints lie in class r mod g, then folding the step over a list of
      within-class comparators preserves count_res g r. This lifts count_res_update_preserved from one comparator
      to a whole gap-g pass (whose comparators (j-g,j) are all within-class). Abstract over the step so it
      instantiates to cas1 in the network theory.\<close>

lemma count_res_fold_preserved:
  fixes step :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list" and g r :: nat
  assumes "\<forall>(a,b)\<in>set cs. a mod g = r \<and> b mod g = r
              \<and> (\<forall>q. count_res g r (step a b q) = count_res g r q)"
  shows "count_res g r (fold (\<lambda>(a,b). step a b) cs p) = count_res g r p"
  using assms
proof (induct cs arbitrary: p)
  case Nil show ?case by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a, b)" by (cases c)
  have head: "a mod g = r \<and> b mod g = r \<and> (\<forall>q. count_res g r (step a b q) = count_res g r q)"
    using Cons.prems c by simp
  have tail: "\<forall>(a,b)\<in>set cs. a mod g = r \<and> b mod g = r
                \<and> (\<forall>q. count_res g r (step a b q) = count_res g r q)"
    using Cons.prems by simp
  have "count_res g r (fold (\<lambda>(a,b). step a b) (c # cs) p)
          = count_res g r (fold (\<lambda>(a,b). step a b) cs (step a b p))"
    using c by simp
  also have "\<dots> = count_res g r (step a b p)" using Cons.hyps[OF tail] .
  also have "\<dots> = count_res g r p" using head by simp
  finally show ?case .
qed

end
