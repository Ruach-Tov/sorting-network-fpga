theory Verifier_Faithfulness
  imports Gap_Network
begin

text \<open>THE MODEL-CODE LINK (Bocher, conv 125, Aug 30 2026; Heath's directive).

      The Isabelle cost model (BDD_Verifier_Cost) counts ALL distinct
      cofactors per level: bdd_level_nodes = card (cofactor_family).
      The actual verifier (bdd_verifier.py) builds a REDUCED ordered BDD:
      its mk() elides nodes whose two branches coincide, so a level-k
      node exists ONLY for cofactors that DEPEND on variable k (their
      var-k restrictions differ). Measured exhaustively (n=4,6,8, all
      wires of the shellsort network): the code's per-wire
      reachable_count equals EXACTLY the dependent-cofactor count summed
      over levels, and is \<le> the model count everywhere (the difference
      being precisely the elided pass-through nodes).

      This theory formalizes the code-faithful cost (dependent cofactors
      only) and proves it \<le> the model cost — so every polynomial bound
      proved for the model TRANSFERS to the code-faithful cost. The
      remaining, separately-documented correspondence — that the Python
      reachable_count computes card(dependent_cofactor_family) — is the
      textbook ROBDD canonicity theorem, held here as a measured bridge
      (exact on all tested instances) with its formal statement recorded
      for a future ROBDD-datatype formalization.\<close>

subsection \<open>The dependent (non-elided) cofactor family\<close>

text \<open>A cofactor at cut k DEPENDS on variable k iff its two var-k
      restrictions differ. Restriction = prepending the bit to the
      suffix: cof-with-var-k-set-to-b = (\<lambda>s. cof (b # s)).\<close>

text \<open>Dependence at the RELEVANT length only (instance #4 of the
      faithfulness hunt — the total-function fallacy): the code's wires
      are n-bit, and build's elision compares cofactors on length-
      (n-k-1) suffixes only. The full-function comparison
      ((\<lambda>s. cof (False # s)) \<noteq> (\<lambda>s. cof (True # s))) over-counts
      dependence for wires with arbitrary off-length values (measured:
      678/1844 mismatches vs build-Node for random total wires; ZERO
      mismatches with the length guard, 984884 cases). The executable
      bridge test measured the GUARDED semantics all along (truth-table
      slices). Guarded definition:\<close>

definition depends_on_next_at :: "nat \<Rightarrow> nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "depends_on_next_at n k cof =
     (\<exists>s. length s = n - k - 1 \<and> cof (False # s) \<noteq> cof (True # s))"

definition dependent_cofactor_family :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool list \<Rightarrow> bool) set" where
  "dependent_cofactor_family wire n k = {cof \<in> cofactor_family wire n k. depends_on_next_at n k cof}"

definition code_level_nodes :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "code_level_nodes wire n k = card (dependent_cofactor_family wire n k)"

definition code_wire_cost :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat" where
  "code_wire_cost wire n = (\<Sum>k<n. code_level_nodes wire n k)"

definition code_verifier_cost :: "((bool list \<Rightarrow> bool) set) \<Rightarrow> nat \<Rightarrow> nat" where
  "code_verifier_cost wires n = (\<Sum>wire \<in> wires. code_wire_cost wire n)"

subsection \<open>The faithfulness inequality: code cost \<le> model cost\<close>

lemma dependent_subset: "dependent_cofactor_family wire n k \<subseteq> cofactor_family wire n k"
  unfolding dependent_cofactor_family_def by auto

lemma cofactor_family_finite: "finite (cofactor_family wire n k)"
proof -
  have fin: "finite {xs::bool list. set xs \<subseteq> UNIV \<and> length xs = k}"
    by (rule finite_lists_length_eq) (rule finite_UNIV)
  have eq: "{p::bool list. length p = k \<and> set p \<subseteq> UNIV}
          = {xs::bool list. set xs \<subseteq> UNIV \<and> length xs = k}" by auto
  have "cofactor_family wire n k = (wire_cofactor wire k) ` {p. length p = k \<and> set p \<subseteq> UNIV}"
    unfolding cofactor_family_def by simp
  with fin eq show ?thesis by simp
qed

lemma code_level_le_model: "code_level_nodes wire n k \<le> bdd_level_nodes wire n k"
  unfolding code_level_nodes_def bdd_level_nodes_def
  by (rule card_mono[OF cofactor_family_finite dependent_subset])

theorem code_wire_cost_le_model: "code_wire_cost wire n \<le> wire_cost wire n"
  unfolding code_wire_cost_def wire_cost_def
  by (rule sum_mono) (rule code_level_le_model)

theorem code_verifier_cost_le_model:
  "code_verifier_cost wires n \<le> verifier_cost wires n"
  unfolding code_verifier_cost_def verifier_cost_def
  by (rule sum_mono) (rule code_wire_cost_le_model)


subsection \<open>The bound transfers: code-faithful cost is polynomial for the proved class\<close>

theorem code_verifier_cost_within_run_poly:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n :: nat
  assumes finw: "finite wires"
      and wrs: "\<And>wire k. wire \<in> wires \<Longrightarrow> k < n \<Longrightarrow> within_run_symmetric wire k 2"
  shows "code_verifier_cost wires n \<le> card wires * n * (n * n)"
proof -
  have "code_verifier_cost wires n \<le> verifier_cost wires n"
    by (rule code_verifier_cost_le_model)
  also have "\<dots> \<le> card wires * n * (n * n)"
    by (rule verifier_cost_within_run_poly[OF finw wrs])
  finally show ?thesis .
qed


subsection \<open>The shared (cross-wire, distinct-node) cost is bounded by the model\<close>

text \<open>The verifier interns nodes, so the true final memory is the count of DISTINCT nodes across the whole wire
      set (shared_end): card of the UNION of all per-wire per-level cofactor sets. Since a union's cardinality is at
      most the sum of the parts' cardinalities, shared_end \<le> verifier_cost -- the model's summed bound covers the
      shared count too. (Measured: shared_end 36/78/136 \<le> sum_per_wire_end 120/364/816 at n=8/12/16.)\<close>

definition shared_verifier_cost :: "((bool list \<Rightarrow> bool) set) \<Rightarrow> nat \<Rightarrow> nat" where
  "shared_verifier_cost wires n = card (\<Union>wire\<in>wires. \<Union>k<n. cofactor_family wire n k)"

lemma shared_le_verifier_cost:
  assumes "finite wires"
  shows "shared_verifier_cost wires n \<le> verifier_cost wires n"
proof -
  have finu: "\<And>wire. finite (\<Union>k<n. cofactor_family wire n k)"
    by (simp add: cofactor_family_finite)
  have "shared_verifier_cost wires n \<le> (\<Sum>wire\<in>wires. card (\<Union>k<n. cofactor_family wire n k))"
    unfolding shared_verifier_cost_def by (rule card_UN_le[OF assms])
  also have "\<dots> \<le> (\<Sum>wire\<in>wires. \<Sum>k<n. card (cofactor_family wire n k))"
    by (rule sum_mono) (simp add: card_UN_le cofactor_family_finite)
  also have "\<dots> = verifier_cost wires n"
    unfolding verifier_cost_def wire_cost_def bdd_level_nodes_def by simp
  finally show ?thesis .
qed

text \<open>[prose: RUNTIME-FAITHFULNESS-PROOF.md \<section>2 (cost bound)]
      MODEL-side network bound (stated as a theorem, not left in a comment): the MODEL verifier cost of the
      divisibility-chain-through-2 network's length-guarded wire set is polynomial -- composing the membership
      capstone network_within_run_symmetric_final with verifier_cost_within_run_poly directly.\<close>

theorem verifier_cost_network_poly:
  fixes gs pre :: "nat list" and n :: nat
  assumes chain: "div_chain gs" and shape: "gs = pre @ [2, 1]"
  shows "verifier_cost ((\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}) n
           \<le> card ((\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}) * n * (n * n)"
proof (rule verifier_cost_within_run_poly)
  show "finite ((\<lambda>i. wire_of (net_run gs n) n i) ` {..<n})" by simp
next
  fix wire k assume w: "wire \<in> (\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}" and k: "k < n"
  from w obtain i where i: "i < n" and weq: "wire = wire_of (net_run gs n) n i" by auto
  show "within_run_symmetric wire k 2"
    unfolding weq by (rule network_within_run_symmetric_final[OF chain shape]) (use k in simp)
qed

text \<open>[prose: RUNTIME-FAITHFULNESS-PROOF.md \<section>3 (code-faithful cost)]
      END TO END for the ACTUAL network: the code-faithful verifier cost
      of the divisibility-chain-through-2 network's wire set is
      polynomial — composing the membership capstone
      (network_within_run_symmetric_final) with the faithfulness
      inequality and the model bound. The wire set is the network's
      length-guarded wires wire_of (net_run gs n) n i for i < n.\<close>

theorem code_verifier_cost_network_poly:
  fixes gs pre :: "nat list" and n :: nat
  assumes chain: "div_chain gs" and shape: "gs = pre @ [2, 1]"
  shows "code_verifier_cost ((\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}) n
           \<le> card ((\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}) * n * (n * n)"
proof (rule code_verifier_cost_within_run_poly)
  show "finite ((\<lambda>i. wire_of (net_run gs n) n i) ` {..<n})" by simp
next
  fix wire k assume w: "wire \<in> (\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}" and k: "k < n"
  from w obtain i where i: "i < n" and weq: "wire = wire_of (net_run gs n) n i" by auto
  show "within_run_symmetric wire k 2"
    unfolding weq
    by (rule network_within_run_symmetric_final[OF chain shape]) (use k in simp)
qed

end