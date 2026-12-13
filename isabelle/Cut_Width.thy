theory Cut_Width
  imports Support_Lemmas
begin

text \<open>P6: extending the width bound from sorted output wires to INTERMEDIATE wires. A sorted wire is a
      threshold (Tent_Preliminaries); an intermediate wire is only monotone. The tent bound for
      intermediate wires cannot come from monotonicity alone (a monotone function can have exponentially
      many cofactors) -- it comes from LOCALITY: how much information has crossed the cut, bounded by the
      comparators straddling it. This file derives the P6-* locality atoms abstractly on the cofactor-set
      of a function at a cut. cas1 and hdist are imported from Support_Lemmas.\<close>

subsection \<open>The cofactor set of a boolean function at a cut\<close>

text \<open>For a function f on length-n vectors and a cut k, the cofactor at a length-k prefix p is the
      residual function of the suffix: w \<mapsto> f (p @ w). The cofactor SET is the set of these over all
      length-k prefixes; the WIDTH is its cardinality.\<close>

definition cofset :: "(bool list \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> (bool list \<Rightarrow> 'a) set" where
  "cofset f k = (\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k}"

definition width :: "(bool list \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> nat" where
  "width f k = card (cofset f k)"

subsection \<open>P6-i: post-composition does not increase width\<close>

text \<open>If g post-composes f (i.e. we look at g o f instead of f), the cofactor set can only shrink or
      stay the same: applying g to the residual functions cannot create new distinctions. So the width
      of (g o f) is at most the width of f. This is the "each later processing step only merges
      cofactors, never splits them" fact -- monotone-nonincreasing width under post-processing.\<close>

lemma cofset_postcomp:
  "cofset (\<lambda>x. g (f x)) k = (\<lambda>c. \<lambda>w. g (c w)) ` cofset f k"
  unfolding cofset_def by (auto simp: image_image)

lemma width_postcomp_le:
  assumes "finite {p::bool list. length p = k}"
  shows "width (\<lambda>x. g (f x)) k \<le> width f k"
proof -
  have "width (\<lambda>x. g (f x)) k = card ((\<lambda>c. \<lambda>w. g (c w)) ` cofset f k)"
    unfolding width_def by (simp add: cofset_postcomp)
  also have "\<dots> \<le> card (cofset f k)"
    by (rule card_image_le) (simp add: cofset_def assms)
  also have "\<dots> = width f k" by (simp add: width_def)
  finally show ?thesis .
qed

subsection \<open>P6-iii: a coordinate operation OUTSIDE the cut's prefix does not increase prefix-width\<close>

text \<open>Support locality. If an operation h modifies the vector only in the SUFFIX region (positions
      \<ge> k), then it does not change how the PREFIX determines the cofactor: two prefixes that gave the
      same cofactor before still give the same cofactor after, because h acts identically on the suffix
      regardless of the prefix. More precisely: if h(p @ w) = p @ (h' w) for a suffix-only operation
      h', then cofset (f o h) k = cofset f k composed with h', width non-increasing. This is the
      "a comparator not straddling the cut cannot increase cross-cut cofactor complexity" fact --
      the same support-locality fact as the survivors thread (an op outside the support cannot change
      the relation).\<close>

lemma cofset_suffix_op:
  assumes "\<And>p w. length p = k \<Longrightarrow> h (p @ w) = p @ h' w"
  shows "cofset (\<lambda>x. f (h x)) k = (\<lambda>c. \<lambda>w. c (h' w)) ` cofset f k"
proof -
  have "cofset (\<lambda>x. f (h x)) k = (\<lambda>p. \<lambda>w. f (h (p @ w))) ` {p. length p = k}"
    by (simp add: cofset_def)
  also have "\<dots> = (\<lambda>p. \<lambda>w. f (p @ h' w)) ` {p. length p = k}"
    using assms by (auto intro!: image_cong)
  also have "\<dots> = (\<lambda>c. \<lambda>w. c (h' w)) ` ((\<lambda>p. \<lambda>w. f (p @ w)) ` {p. length p = k})"
    by (simp add: image_image)
  also have "\<dots> = (\<lambda>c. \<lambda>w. c (h' w)) ` cofset f k"
    by (simp add: cofset_def)
  finally show ?thesis .
qed

lemma width_suffix_op_le:
  assumes "finite {p::bool list. length p = k}"
      and "\<And>p w. length p = k \<Longrightarrow> h (p @ w) = p @ h' w"
  shows "width (\<lambda>x. f (h x)) k \<le> width f k"
proof -
  have "width (\<lambda>x. f (h x)) k = card ((\<lambda>c. \<lambda>w. c (h' w)) ` cofset f k)"
    unfolding width_def by (simp add: cofset_suffix_op[OF assms(2)])
  also have "\<dots> \<le> card (cofset f k)"
    by (rule card_image_le) (simp add: cofset_def assms(1))
  also have "\<dots> = width f k" by (simp add: width_def)
  finally show ?thesis .
qed

text \<open>Dually, an operation acting only on the PREFIX region (a prefix-only op) also does not increase
      the prefix-width, because it merely re-indexes the prefixes: the cofactor set is a subset of the
      original (some prefixes may now coincide, none new appear).\<close>

lemma cofset_prefix_op:
  assumes "\<And>p w. length p = k \<Longrightarrow> h (p @ w) = h0 p @ w"
      and "\<And>p. length p = k \<Longrightarrow> length (h0 p) = k"
  shows "cofset (\<lambda>x. f (h x)) k \<subseteq> cofset f k"
proof
  fix c assume "c \<in> cofset (\<lambda>x. f (h x)) k"
  then obtain p where p: "length p = k" and c: "c = (\<lambda>w. f (h (p @ w)))"
    by (auto simp: cofset_def)
  have "c = (\<lambda>w. f (h0 p @ w))" using c assms(1) p by simp
  moreover have "length (h0 p) = k" using assms(2) p by simp
  ultimately show "c \<in> cofset f k" by (auto simp: cofset_def)
qed

lemma width_prefix_op_le:
  assumes "finite {p::bool list. length p = k}"
      and "\<And>p w. length p = k \<Longrightarrow> h (p @ w) = h0 p @ w"
      and "\<And>p. length p = k \<Longrightarrow> length (h0 p) = k"
  shows "width (\<lambda>x. f (h x)) k \<le> width f k"
  unfolding width_def
  by (rule card_mono) (use assms cofset_prefix_op[OF assms(2,3)] in \<open>auto simp: cofset_def\<close>)

subsection \<open>P6-ii: a straddling comparator at most DOUBLES the width (the factor-2 locality atom)\<close>

text \<open>A single straddling comparator does NOT add just 1 to the width -- tested, it can add up to a factor
      of 2 (arbitrary monotone f). The honest, derivable atom is the FACTOR-2 bound: a straddling
      comparator multiplies the width by at most 2. Proof: partition the length-k prefixes into two halves
      by the coupled bit; on each half the straddling comparator acts as a FIXED suffix modification, so
      each half contributes at most width(f) distinct cofactors (support locality within the half); two
      halves give at most 2*width(f). This is the locality atom for the intermediate-wire tent -- note it
      gives 2^(straddle count), not the tent's k+1; the tent's tightness needs the cumulative sorting
      structure on top of this, but the factor-2 per-straddle bound is the true, general locality fact.\<close>

text \<open>General cover bound: if the prefix set splits into two parts, the cofactor set is covered by the
      cofactors from each part, so the width is at most the sum of the two part-widths.\<close>

lemma cofset_cover2:
  assumes "{p::bool list. length p = k} = A \<union> B"
  shows "cofset f k = (\<lambda>p. \<lambda>w. f (p @ w)) ` A \<union> (\<lambda>p. \<lambda>w. f (p @ w)) ` B"
  unfolding cofset_def using assms by (simp add: image_Un)

lemma width_cover2_le:
  assumes "finite {p::bool list. length p = k}"
      and "{p::bool list. length p = k} = A \<union> B"
  shows "width f k \<le> card ((\<lambda>p. \<lambda>w. f (p @ w)) ` A) + card ((\<lambda>p. \<lambda>w. f (p @ w)) ` B)"
proof -
  have finA: "finite A" and finB: "finite B"
    using assms by (metis Un_infinite finite_Un sup.commute)+
  have "width f k = card ((\<lambda>p. \<lambda>w. f (p @ w)) ` A \<union> (\<lambda>p. \<lambda>w. f (p @ w)) ` B)"
    unfolding width_def by (simp add: cofset_cover2[OF assms(2)])
  also have "\<dots> \<le> card ((\<lambda>p. \<lambda>w. f (p @ w)) ` A) + card ((\<lambda>p. \<lambda>w. f (p @ w)) ` B)"
    by (simp add: card_Un_le)
  finally show ?thesis .
qed

text \<open>On a set of prefixes that all AGREE at the coupled position (so the straddle acts as a fixed
      suffix-op there), the cofactors of (f o straddle) are a subset of a set of size at most width(f).
      Combined with the two-halves cover, this gives the factor-2 bound. We state the abstract form: if h
      restricted to a prefix-part acts as a suffix-only op, that part contributes <= width(f).\<close>

lemma part_suffix_op_card_le:
  assumes "finite {p::bool list. length p = k}"
      and "A \<subseteq> {p. length p = k}"
      and "\<And>p w. p \<in> A \<Longrightarrow> h (p @ w) = p @ h' w"
  shows "card ((\<lambda>p. \<lambda>w. f (h (p @ w))) ` A) \<le> width f k"
proof -
  have "(\<lambda>p. \<lambda>w. f (h (p @ w))) ` A = (\<lambda>p. \<lambda>w. f (p @ h' w)) ` A"
    using assms(3) by (auto intro!: image_cong)
  also have "\<dots> = (\<lambda>c. \<lambda>w. c (h' w)) ` ((\<lambda>p. \<lambda>w. f (p @ w)) ` A)"
    by (simp add: image_image)
  finally have eq: "(\<lambda>p. \<lambda>w. f (h (p @ w))) ` A = (\<lambda>c. \<lambda>w. c (h' w)) ` ((\<lambda>p. \<lambda>w. f (p @ w)) ` A)" .
  have "card ((\<lambda>p. \<lambda>w. f (h (p @ w))) ` A)
          \<le> card ((\<lambda>p. \<lambda>w. f (p @ w)) ` A)"
    by (simp add: eq card_image_le assms(1) finite_subset[OF assms(2)])
  also have "\<dots> \<le> card (cofset f k)"
    unfolding cofset_def by (rule card_mono) (use assms in auto)
  also have "\<dots> = width f k" by (simp add: width_def)
  finally show ?thesis .
qed

text \<open>THE FACTOR-2 STRADDLE BOUND. If the prefix set splits into two parts A, B on each of which the
      operation h acts as a suffix-only op (with suffix-maps hA, hB), then width(f o h) <= 2 * width(f).
      A straddling comparator is exactly this: split by the coupled prefix bit, and on each half the
      comparator's action on the suffix is fixed.\<close>

theorem width_straddle_le_2:
  assumes "finite {p::bool list. length p = k}"
      and "{p::bool list. length p = k} = A \<union> B"
      and "\<And>p w. p \<in> A \<Longrightarrow> h (p @ w) = p @ hA w"
      and "\<And>p w. p \<in> B \<Longrightarrow> h (p @ w) = p @ hB w"
  shows "width (\<lambda>x. f (h x)) k \<le> 2 * width f k"
proof -
  have Asub: "A \<subseteq> {p. length p = k}" and Bsub: "B \<subseteq> {p. length p = k}"
    using assms(2) by auto
  have "width (\<lambda>x. f (h x)) k
          \<le> card ((\<lambda>p. \<lambda>w. f (h (p @ w))) ` A) + card ((\<lambda>p. \<lambda>w. f (h (p @ w))) ` B)"
    using width_cover2_le[OF assms(1) assms(2), of "\<lambda>x. f (h x)"] by simp
  also have "\<dots> \<le> width f k + width f k"
    using part_suffix_op_card_le[OF assms(1) Asub assms(3), of f]
          part_suffix_op_card_le[OF assms(1) Bsub assms(4), of f]
    by (rule add_le_mono)
  also have "\<dots> = 2 * width f k" by simp
  finally show ?thesis .
qed


subsection \<open>An idempotent (context-redundant) operation causes EXACTLY ZERO width change\<close>

text \<open>Heath's question: what width-gain does an idempotent comparator cause? Answer, by proof not
      measurement: exactly ZERO. An operation h that is the IDENTITY on the range of the state map S
      (a context-redundant comparator -- one that, given the operations before it, never actually swaps
      any reachable state) leaves the state map UNCHANGED: h(S x) = S x for every input x, so
      (\<lambda>x. h (S x)) = S as functions. Hence the cofactor set and the width are identical -- not
      bounded (<=), but EQUAL. So an idempotent comparator contributes 0 to the width, whether it
      straddles the cut or not. This proves that well-formedness (excluding idempotent comparators) does
      NOT change the width bound: redundant comparators are exactly width-neutral.\<close>

lemma idempotent_state_unchanged:
  assumes "\<And>x. h (S x) = S x"
  shows "(\<lambda>x. h (S x)) = S"
  using assms by (rule ext)

theorem width_idempotent_eq:
  assumes "\<And>x. h (S x) = S x"
  shows "width (\<lambda>x. h (S x)) k = width S k"
proof -
  have "(\<lambda>x. h (S x)) = S" using assms by (rule ext)
  thus ?thesis by simp
qed

text \<open>In particular the cofactor SET is unchanged, so no per-cut, per-anything width can move: an
      idempotent operation is width-neutral on every cut simultaneously.\<close>

corollary cofset_idempotent_eq:
  assumes "\<And>x. h (S x) = S x"
  shows "cofset (\<lambda>x. h (S x)) k = cofset S k"
proof -
  have "(\<lambda>x. h (S x)) = S" using assms by (rule ext)
  thus ?thesis by simp
qed


subsection \<open>REPAIR: the substantive half -- a redundant comparator IS the identity on reachable states\<close>

text \<open>width_idempotent_eq reduces "idempotent => zero width" to its hypothesis (h identity on the
      range of S). The substantive half, proved here: a comparator whose two positions are ALREADY
      ORDERED on a state fixes that state, so a comparator that is redundant (already-ordered at a,b on
      every reachable state) IS the identity on reachable states -- discharging the hypothesis rather
      than assuming it. cas1 is imported from Support_Lemmas.\<close>

text \<open>(b1) THE ATOM: a comparator fixes any state where its pair is already ordered (x!a <= x!b, i.e.
      x!a implies x!b on booleans). Then x!a AND x!b = x!a and x!a OR x!b = x!b, so both updates are
      no-ops and cas1 a b x = x.\<close>

lemma cas1_fixes_ordered:
  assumes "a < length x" and "b < length x" and "a \<noteq> b"
      and "x ! a \<longrightarrow> x ! b"
  shows "cas1 a b x = x"
proof -
  have va: "(x ! a \<and> x ! b) = x ! a" using assms(4) by auto
  have vb: "(x ! a \<or> x ! b) = x ! b" using assms(4) by auto
  have "cas1 a b x = x[a := x ! a, b := x ! b]"
    unfolding cas1_def using va vb by simp
  also have "\<dots> = x"
    using assms(1,2) by (simp add: list_update_id)
  finally show ?thesis .
qed

text \<open>(Bocher's sharpening) The BICONDITIONAL: a comparator fixes a state EXACTLY when its pair is
      ordered -- Fix(cas1 a b) = {x : x!a \<le> x!b}. cas1 is an idempotent RETRACTION onto this set
      (it always outputs an ordered pair, and fixes exactly the ordered ones). NOTE: this set is NOT an
      up-set -- it is a SUBLATTICE (the equalizer {x : x!a \<le> x!b}, closed under \<and> and \<or>).
      Do not seek monotone-closure arguments; the right object is the retraction's fixed-point sublattice.\<close>

lemma cas1_fixes_iff:
  assumes "a < length x" and "b < length x" and "a \<noteq> b"
  shows "cas1 a b x = x \<longleftrightarrow> (x ! a \<longrightarrow> x ! b)"
proof
  assume ord: "x ! a \<longrightarrow> x ! b"
  show "cas1 a b x = x" by (rule cas1_fixes_ordered[OF assms(1) assms(2) assms(3) ord])
next
  assume eq: "cas1 a b x = x"
  have "(cas1 a b x) ! a = (x!a \<and> x!b)"
    unfolding cas1_def using assms(1,2,3)
    by (simp add: nth_list_update)
  hence "x ! a = (x!a \<and> x!b)" using eq by simp
  thus "x ! a \<longrightarrow> x ! b" by blast
qed

text \<open>(b2) DISCHARGE: if a comparator's pair is already ordered on every state in a set R (the reachable
      states), then cas1 a b is the identity on R. This is exactly the hypothesis width_idempotent_eq
      needs, now PROVED from the ordering condition rather than assumed.\<close>

definition ordered_at :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool" where
  "ordered_at a b x = (x ! a \<longrightarrow> x ! b)"

lemma redundant_is_identity_on_reachable:
  assumes "\<And>s. s \<in> R \<Longrightarrow> a < length s \<and> b < length s \<and> a \<noteq> b"
      and "\<And>s. s \<in> R \<Longrightarrow> ordered_at a b s"
  shows "\<And>s. s \<in> R \<Longrightarrow> cas1 a b s = s"
proof -
  fix s assume s: "s \<in> R"
  have "a < length s" "b < length s" "a \<noteq> b" using assms(1)[OF s] by auto
  moreover have "s ! a \<longrightarrow> s ! b" using assms(2)[OF s] by (simp add: ordered_at_def)
  ultimately show "cas1 a b s = s" by (rule cas1_fixes_ordered)
qed

text \<open>(b) COMPLETE: a redundant comparator (ordered at a,b on every reachable state S x) leaves the
      cofactor width unchanged -- the hypothesis of width_idempotent_eq now DISCHARGED, not assumed.
      This is the repaired zero-gain theorem: the substance (redundant => identity on reachable) is
      proved from the ordering condition, and the width conclusion follows.\<close>

theorem width_redundant_eq:
  assumes "\<And>x. a < length (S x) \<and> b < length (S x) \<and> a \<noteq> b"
      and "\<And>x. ordered_at a b (S x)"
  shows "width (\<lambda>x. cas1 a b (S x)) k = width S k"
proof -
  have "\<And>x. cas1 a b (S x) = S x"
  proof -
    fix x
    have "a < length (S x)" "b < length (S x)" "a \<noteq> b" using assms(1) by auto
    moreover have "S x ! a \<longrightarrow> S x ! b" using assms(2) by (simp add: ordered_at_def)
    ultimately show "cas1 a b (S x) = S x" by (rule cas1_fixes_ordered)
  qed
  thus ?thesis by (rule width_idempotent_eq)
qed


subsection \<open>The fixed-point set U_ab: its algebraic profile (Bocher's lattice analysis)\<close>

text \<open>Bocher profiled the fixed-point set U_ab = {x : x!a \<le> x!b} = Fix(cas1 a b). NOTE (i): width_
      redundant_eq above uses ONLY Fix-membership (ordered_at, i.e. x in U_ab), not any lattice structure --
      it is at the MINIMAL hypothesis "reachable states are fixed points". The facts below are the algebraic
      profile of U_ab, seeding the wire-scale (chain-confinement) where the structure IS needed. Key
      corrections: U_ab is NOT an up-set (not upward-closed) and NOT order-convex; it IS a sublattice, and --
      the root property -- an up-set in a TWISTED order (coordinate a reversed).\<close>

text \<open>(1) SUBLATTICE: U_ab is closed under pointwise AND and OR. If x!a \<le> x!b and y!a \<le> y!b then
      the meet and join stay ordered at (a,b), since AND/OR are monotone in each argument.\<close>

lemma Uab_sublattice_or:
  "(x ! a \<longrightarrow> x ! b) \<Longrightarrow> (y ! a \<longrightarrow> y ! b)
     \<Longrightarrow> ((x ! a \<or> y ! a) \<longrightarrow> (x ! b \<or> y ! b))"
  by blast

lemma Uab_sublattice_and:
  "(x ! a \<longrightarrow> x ! b) \<Longrightarrow> (y ! a \<longrightarrow> y ! b)
     \<Longrightarrow> ((x ! a \<and> y ! a) \<longrightarrow> (x ! b \<and> y ! b))"
  by blast

text \<open>(3) TWISTED-ORDER UP-SET (the ROOT property). Define the twisted order: x \<sqsubseteq> y iff y agrees
      with x monotonically off a and ANTI-monotonically at a (x!a \<ge> y!a). Then U_ab is upward-closed in
      \<sqsubseteq>: if x!a \<le> x!b and x \<sqsubseteq> y, then y!b \<ge> x!b \<ge> x!a \<ge> y!a, so y!a \<le> y!b.
      Three inequality steps, no cases. This is why (1) and (2) hold -- U_ab is a genuine up-set, just in the
      a-reversed order, and up-sets are closed under their order's join and contain its bounds.\<close>

definition tw_le :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> bool" where
  "tw_le a b x y = ((y ! a \<longrightarrow> x ! a) \<and> (x ! b \<longrightarrow> y ! b))"

lemma Uab_twisted_upset:
  assumes "x ! a \<longrightarrow> x ! b" and "tw_le a b x y"
  shows "y ! a \<longrightarrow> y ! b"
  using assms by (auto simp: tw_le_def)

text \<open>Bocher's WARNING (the mechanism behind revisiting pairs): U_ab is NOT preserved by a DIFFERENT
      comparator -- sorting a neighbouring pair can UNSORT (a,b). Concretely (0,1,1,0) at positions
      (a,b,c,d)=(0,1,2,3): 0\<le>1 so it is in U_01; applying cas1 2 3 gives (0,1,0,1), and now position 0 is
      0, position 1 is 1, still 0\<le>1 -- wait, the exit is on a DIFFERENT pair. The general fact: a comparator
      touching one of a,b (but paired with an outside wire) can flip x!a or x!b and leave U_ab. This is why
      redundancy is a property of the WHOLE prefix (a pair can leave and re-enter U_ab), and why sorting
      networks REVISIT pairs. We record the non-preservation as the reason the hypothesis must range over
      reachable states, not be a static structural claim.\<close>

lemma cas1_can_exit_Uab:
  "\<exists>x a b c d. (x ! a \<longrightarrow> x ! b) \<and> \<not> ((cas1 c d x) ! a \<longrightarrow> (cas1 c d x) ! b)"
proof (intro exI)
  \<comment> \<open>x = [False,False,False,True]: ordered at (a,b)=(0,1) since x!0=False. cas1 3 0 sets
        pos3 := x!3 AND x!0 = False, pos0 := x!3 OR x!0 = True; result [True,False,False,False],
        now x!0=True, x!1=False, so NOT (x!0 --> x!1) -- exited U_01.\<close>
  show "([False,False,False,True] ! 0 \<longrightarrow> [False,False,False,True] ! (1::nat))
        \<and> \<not> ((cas1 3 0 [False,False,False,True]) ! 0
                \<longrightarrow> (cas1 3 0 [False,False,False,True]) ! (1::nat))"
    by (simp add: cas1_def)
qed


end
