theory Pair_Symmetric_Cap
  imports Verifier_Runtime
begin

text \<open>F2: the BOX cap for pair-symmetric wires. A wire is pair-symmetric at (G, r, r2) if its cofactor factors
      through the two class counts (count_res G r p, count_res G r2 p) -- two coordinates, not the full G-tuple.
      Then the per-level cofactor image lies in an (n_r+1)*(n_r2+1) BOX, so the total distinct cofactors per wire is
      polynomial (O(n^2)) -- the SAME as the g=2 bound, via a SIMPLER argument (no diagonal/partition needed).\<close>

definition pair_within_run_symmetric ::
  "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "pair_within_run_symmetric wire k G r r2 \<longleftrightarrow>
     (\<forall>p p'. length p = k \<longrightarrow> length p' = k \<longrightarrow>
        count_res G r p = count_res G r p' \<longrightarrow> count_res G r2 p = count_res G r2 p' \<longrightarrow>
        (\<lambda>w. wire (p @ w)) = (\<lambda>w. wire (p' @ w)))"

text \<open>The per-level box cap: distinct level-j cofactors \<le> (kr+1)*(kr2+1), where kr,kr2 bound the two class counts.\<close>
lemma pair_level_cap:
  fixes wire :: "bool list \<Rightarrow> bool" and k j G r r2 :: nat
  assumes ps: "pair_within_run_symmetric wire k G r r2"
  shows "card (level_cofset wire k j)
           \<le> card ((\<lambda>p. (count_res G r p, count_res G r2 p)) ` {p. length p = k \<and> count_true p = j})"
proof -
  let ?P = "{p::bool list. length p = k \<and> count_true p = j}"
  let ?g = "\<lambda>p. \<lambda>w. wire (p @ w)"
  let ?ix = "\<lambda>p. (count_res G r p, count_res G r2 p)"
  have finP: "finite ?P"
  proof (rule finite_subset)
    show "?P \<subseteq> {p. set p \<subseteq> UNIV \<and> length p = k}" by auto
    show "finite {p::bool list. set p \<subseteq> UNIV \<and> length p = k}"
      by (rule finite_lists_length_eq) (rule finite_UNIV)
  qed
  have fac: "\<And>p p'. p \<in> ?P \<Longrightarrow> p' \<in> ?P \<Longrightarrow> ?ix p = ?ix p' \<Longrightarrow> ?g p = ?g p'"
  proof -
    fix p p' assume pP: "p \<in> ?P" and p'P: "p' \<in> ?P" and ixeq: "?ix p = ?ix p'"
    have lp: "length p = k" and lp': "length p' = k" using pP p'P by auto
    have "count_res G r p = count_res G r p'" and "count_res G r2 p = count_res G r2 p'"
      using ixeq by (auto simp: prod_eq_iff)
    thus "?g p = ?g p'" using ps lp lp' unfolding pair_within_run_symmetric_def by blast
  qed
  have lc: "level_cofset wire k j = ?g ` ?P" unfolding level_cofset_def by simp
  have "card (?g ` ?P) \<le> card (?ix ` ?P)"
    by (rule card_image_le_of_factors[where S="?P" and g="?g" and h="?ix", OF finP]) (use fac in blast)
  thus ?thesis using lc by simp
qed

text \<open>The 2-coordinate index image is contained in an (n+1)x(n+1) box (each count \<le> the prefix length \<le> n),
      so its cardinality is \<le> (n+1)^2 -- polynomial, INDEPENDENT of G. No diagonal/partition needed.\<close>
lemma pair_index_image_box:
  fixes wire :: "bool list \<Rightarrow> bool" and k G r r2 :: nat
  assumes kn: "k \<le> n"
  shows "card ((\<lambda>p. (count_res G r p, count_res G r2 p)) ` {p. length p = k \<and> count_true p = j})
           \<le> (n + 1) * (n + 1)"
proof -
  let ?P = "{p::bool list. length p = k \<and> count_true p = j}"
  let ?ix = "\<lambda>p. (count_res G r p, count_res G r2 p)"
  have sub: "?ix ` ?P \<subseteq> {0..n} \<times> {0..n}"
  proof
    fix z assume "z \<in> ?ix ` ?P"
    then obtain p where p: "p \<in> ?P" and z: "z = ?ix p" by auto
    have lp: "length p = k" using p by auto
    have b1: "count_res G r p \<le> length p"
    proof -
      have "{i. i < length p \<and> i mod G = r \<and> p ! i} \<subseteq> {..<length p}" by auto
      hence "card {i. i < length p \<and> i mod G = r \<and> p ! i} \<le> card {..<length p}"
        by (rule card_mono[OF finite_lessThan])
      thus ?thesis unfolding count_res_def by simp
    qed
    have b2: "count_res G r2 p \<le> length p"
    proof -
      have "{i. i < length p \<and> i mod G = r2 \<and> p ! i} \<subseteq> {..<length p}" by auto
      hence "card {i. i < length p \<and> i mod G = r2 \<and> p ! i} \<le> card {..<length p}"
        by (rule card_mono[OF finite_lessThan])
      thus ?thesis unfolding count_res_def by simp
    qed
    have "count_res G r p \<le> n" "count_res G r2 p \<le> n" using b1 b2 lp kn by auto
    thus "z \<in> {0..n} \<times> {0..n}" using z by auto
  qed
  have "card (?ix ` ?P) \<le> card ({0..n} \<times> {0..n} :: (nat \<times> nat) set)"
    by (rule card_mono[OF _ sub]) simp
  also have "\<dots> = (n+1)*(n+1)" by (simp add: card_cartesian_product)
  finally show ?thesis .
qed

text \<open>Per-level box cap: distinct level-j cofactors of a pair-symmetric wire \<le> (n+1)^2.\<close>
lemma pair_level_cap_box:
  assumes ps: "pair_within_run_symmetric wire k G r r2" and kn: "k \<le> n"
  shows "card (level_cofset wire k j) \<le> (n + 1) * (n + 1)"
  using pair_level_cap[OF ps] pair_index_image_box[OF kn] by (rule le_trans)

subsection \<open>F3a/F3b: pair-symmetric wires have polynomial verifier cost\<close>


text \<open>TIGHT (direct) box cap: a pair-symmetric wire's WHOLE cofactor_family at cut k factors through the 2-coordinate
      index over ALL length-k prefixes, so card(cofactor_family wire n k) \<le> (n+1)^2 DIRECTLY -- no level
      decomposition, matching the capstone's per-cut O(n^2) shape (network card*n*(n+1)^2 ~ card*n^3). Simpler AND
      tighter than the per-level route (Bocher's correction: cofactors at different cuts have different suffix lengths
      and are never equal across cuts, so the family is bounded per-cut, not collapsed across cuts).\<close>
lemma pair_cofactor_family_le_tight:
  fixes wire :: "bool list \<Rightarrow> bool" and n k G r r2 :: nat
  assumes ps: "pair_within_run_symmetric wire k G r r2" and k: "k \<le> n"
  shows "card (cofactor_family wire n k) \<le> (n + 1) * (n + 1)"
proof -
  let ?P = "{p::bool list. length p = k \<and> set p \<subseteq> UNIV}"
  let ?g = "wire_cofactor wire k"
  let ?ix = "\<lambda>p. (count_res G r p, count_res G r2 p)"
  have finP: "finite ?P"
  proof (rule finite_subset)
    show "?P \<subseteq> {p. set p \<subseteq> UNIV \<and> length p = k}" by auto
    show "finite {p::bool list. set p \<subseteq> UNIV \<and> length p = k}"
      by (rule finite_lists_length_eq) (rule finite_UNIV)
  qed
  have fac: "\<And>p p'. p \<in> ?P \<Longrightarrow> p' \<in> ?P \<Longrightarrow> ?ix p = ?ix p' \<Longrightarrow> ?g p = ?g p'"
  proof -
    fix p p' assume pP: "p \<in> ?P" and p'P: "p' \<in> ?P" and ixeq: "?ix p = ?ix p'"
    have lp: "length p = k" and lp': "length p' = k" using pP p'P by auto
    have "count_res G r p = count_res G r p'" and "count_res G r2 p = count_res G r2 p'"
      using ixeq by (auto simp: prod_eq_iff)
    hence "(\<lambda>w. wire (p @ w)) = (\<lambda>w. wire (p' @ w))" using ps lp lp' unfolding pair_within_run_symmetric_def by blast
    thus "?g p = ?g p'" unfolding wire_cofactor_def .
  qed
  have cf: "cofactor_family wire n k = ?g ` ?P" unfolding cofactor_family_def by simp
  have "card (?g ` ?P) \<le> card (?ix ` ?P)"
    by (rule card_image_le_of_factors[where S="?P" and g="?g" and h="?ix", OF finP]) (use fac in blast)
  also have "card (?ix ` ?P) \<le> (n + 1) * (n + 1)"
  proof -
    have "?ix ` ?P \<subseteq> {0..n} \<times> {0..n}"
    proof
      fix z assume "z \<in> ?ix ` ?P"
      then obtain p where p: "p \<in> ?P" and z: "z = ?ix p" by auto
      have lp: "length p = k" using p by auto
      have "count_res G r p \<le> length p"
      proof -
        have "{i. i < length p \<and> i mod G = r \<and> p ! i} \<subseteq> {..<length p}" by auto
        hence "card {i. i < length p \<and> i mod G = r \<and> p ! i} \<le> card {..<length p}" by (rule card_mono[OF finite_lessThan])
        thus ?thesis unfolding count_res_def by simp
      qed
      moreover have "count_res G r2 p \<le> length p"
      proof -
        have "{i. i < length p \<and> i mod G = r2 \<and> p ! i} \<subseteq> {..<length p}" by auto
        hence "card {i. i < length p \<and> i mod G = r2 \<and> p ! i} \<le> card {..<length p}" by (rule card_mono[OF finite_lessThan])
        thus ?thesis unfolding count_res_def by simp
      qed
      ultimately show "z \<in> {0..n} \<times> {0..n}" using z lp k by auto
    qed
    hence sub: "?ix ` ?P \<subseteq> {0..n} \<times> {0..n}" .
    have "card (?ix ` ?P) \<le> card ({0..n} \<times> {0..n} :: (nat \<times> nat) set)"
      by (rule card_mono[OF _ sub]) simp
    thus ?thesis by (simp add: card_cartesian_product)
  qed
  finally show ?thesis using cf by simp
qed

text \<open>F3b: a wire SET all of whose wires are pair-symmetric (at G,r,r2) has verifier cost \<le> card wires * n * (n+1)^3
      -- polynomial, INDEPENDENT of G. The deep-chain runtime bound, via the box cap + the aggregate.\<close>
theorem pair_verifier_cost_poly:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n G r r2 :: nat
  assumes finw: "finite wires"
      and ps: "\<And>wire k. wire \<in> wires \<Longrightarrow> k \<le> n \<Longrightarrow> pair_within_run_symmetric wire k G r r2"
  shows "verifier_cost wires n \<le> card wires * n * ((n + 1) * (n + 1))"
proof (rule verifier_cost_poly_aggregate[OF finw])
  fix wire k assume w: "wire \<in> wires" and k: "k < n"
  show "card (cofactor_family wire n k) \<le> (n + 1) * (n + 1)"
    by (rule pair_cofactor_family_le_tight[OF ps[OF w less_imp_le[OF k]] less_imp_le[OF k]])
qed

subsection \<open>F3c: per-wire-indexed cost bound (each wire pair-symmetric at its OWN pair) + the composition interface\<close>

text \<open>Mid-phase wires live in different merge-classes, so each is pair-symmetric at ITS OWN pair (G, r_wire, r2_wire).
      The cost bound is oblivious to WHICH pair -- every pair-symmetric wire has \<le> (n+1)^2 cofactors per cut -- so the
      aggregate holds with a per-wire choice of (r, r2), witnessed by a function rG assigning each wire its (G,r,r2).\<close>
theorem pair_verifier_cost_poly_indexed:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n :: nat
    and rG :: "(bool list \<Rightarrow> bool) \<Rightarrow> (nat \<times> nat \<times> nat)"
  assumes finw: "finite wires"
      and ps: "\<And>wire k. wire \<in> wires \<Longrightarrow> k \<le> n \<Longrightarrow>
                 pair_within_run_symmetric wire k (fst (rG wire)) (fst (snd (rG wire))) (snd (snd (rG wire)))"
  shows "verifier_cost wires n \<le> card wires * n * ((n + 1) * (n + 1))"
proof (rule verifier_cost_poly_aggregate[OF finw])
  fix wire k assume w: "wire \<in> wires" and k: "k < n"
  show "card (cofactor_family wire n k) \<le> (n + 1) * (n + 1)"
    by (rule pair_cofactor_family_le_tight[OF ps[OF w less_imp_le[OF k]] less_imp_le[OF k]])
qed

text \<open>F3c (the composition interface, L2b-style 'assumes pair_inv'): given F1's guarantee that every wire of a
      mid-phase state is pair-symmetric at its own pair (pair_inv), the mid-state's verifier cost is \<le> card * n^3.
      When Bocher's F1 (phase_fold_preserves_pair) lands, it discharges pair_inv and this yields the per-phase peak
      bound directly. Interface locked: pair_inv = "each wire pair-symmetric at rG wire".\<close>
theorem midphase_verifier_cost_poly:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n :: nat
    and rG :: "(bool list \<Rightarrow> bool) \<Rightarrow> (nat \<times> nat \<times> nat)"
  assumes finw: "finite wires"
      and pair_inv: "\<And>wire k. wire \<in> wires \<Longrightarrow> k \<le> n \<Longrightarrow>
                       pair_within_run_symmetric wire k (fst (rG wire)) (fst (snd (rG wire))) (snd (snd (rG wire)))"
  shows "verifier_cost wires n \<le> card wires * n * ((n + 1) * (n + 1))"
  by (rule pair_verifier_cost_poly_indexed[OF finw pair_inv])

text \<open>Existential form (the cleanest interface for F1's per-index conclusion): if EVERY wire in the set is
      pair-symmetric at SOME (G, r, r2) -- not a fixed one, and no witness function needed -- the verifier cost is
      still \<le> card * n * (n+1)^2. This is what phase_fold_preserves_pair delivers (each wire_of..n i is
      pair-symmetric at (2g, i mod g, i mod g + g), a per-wire existential).\<close>
theorem pair_verifier_cost_poly_ex:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n :: nat
  assumes finw: "finite wires"
      and ps: "\<And>wire k. wire \<in> wires \<Longrightarrow> k \<le> n \<Longrightarrow>
                 \<exists>G r r2. pair_within_run_symmetric wire k G r r2"
  shows "verifier_cost wires n \<le> card wires * n * ((n + 1) * (n + 1))"
proof (rule verifier_cost_poly_aggregate[OF finw])
  fix wire k assume w: "wire \<in> wires" and k: "k < n"
  from ps[OF w less_imp_le[OF k]] obtain G r r2 where "pair_within_run_symmetric wire k G r r2" by blast
  thus "card (cofactor_family wire n k) \<le> (n + 1) * (n + 1)"
    by (rule pair_cofactor_family_le_tight[OF _ less_imp_le[OF k]])
qed

end
