theory Runtime_Capstone_Conditional
  imports Pair_Symmetric_Invariant Verifier_Faithfulness
begin

text \<open>CONDITIONAL RUNTIME CAPSTONE (L2b pattern): given F1's fold guarantee -- that every wire of a mid-phase state
      is pair-symmetric at its own (G, r, r2) pair (phase_fold_preserves_pair, Bocher's F1(5), the one open piece) --
      the mid-phase MODEL shared cost (the analogue of peak_live's reachable_count) is <= card * n^3. Composes
      midphase_shared_cost_poly (shared <= sum <= card.n^3, mine) with the pair_inv the fold provides. Becomes
      UNCONDITIONAL the moment F1(3)+(5) land and discharge the assumption.\<close>
theorem midphase_peak_model_poly_conditional:
  fixes wires :: "(bool list \<Rightarrow> bool) set" and n :: nat
    and rG :: "(bool list \<Rightarrow> bool) \<Rightarrow> (nat \<times> nat \<times> nat)"
  assumes finw: "finite wires"
      and phase_fold_preserves_pair:
        "\<And>wire k. wire \<in> wires \<Longrightarrow> k \<le> n \<Longrightarrow>
           pair_within_run_symmetric wire k (fst (rG wire)) (fst (snd (rG wire))) (snd (snd (rG wire)))"
  shows "shared_verifier_cost wires n \<le> card wires * n * ((n + 1) * (n + 1))"
proof -
  have "shared_verifier_cost wires n \<le> verifier_cost wires n"
    by (rule shared_le_verifier_cost[OF finw])
  also have "\<dots> \<le> card wires * n * ((n + 1) * (n + 1))"
    by (rule pair_verifier_cost_poly_indexed[OF finw phase_fold_preserves_pair])
  finally show ?thesis .
qed

end
