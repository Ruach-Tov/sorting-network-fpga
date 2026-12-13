theory Apply_Count_Compose
  imports Apply_Count Base_Discharge
begin

section \<open>Claim 2 composition: total apply-work over a divisibility chain is polynomial\<close>

text \<open>The network's comparator list = concat of the phase schedules (net_run folds phase_run over the gaps). The
      total number of comparators is therefore the sum of the phase-schedule lengths, each \<le> g*n^2 by
      phase_schedule_length_le. Hence \<le> (sum of gaps)*n^2 -- polynomial when the gap-sum is polynomial (true for
      divisibility chains: gaps are \<le> n and there are \<le> n of them, so sum \<le> n^2, total comparators \<le> n^4).\<close>

lemma chain_comparator_count_le:
  "(\<Sum>g \<leftarrow> gs. length (phase_schedule g n)) \<le> (\<Sum>g \<leftarrow> gs. g * (n * n))"
  by (rule sum_list_mono) (rule phase_schedule_length_le)

lemma chain_comparator_count_le_sumgaps:
  "(\<Sum>g \<leftarrow> gs. length (phase_schedule g n)) \<le> (\<Sum>g \<leftarrow> gs. g) * (n * n)"
proof -
  have "(\<Sum>g \<leftarrow> gs. length (phase_schedule g n)) \<le> (\<Sum>g \<leftarrow> gs. g * (n * n))"
    by (rule chain_comparator_count_le)
  also have "\<dots> = (\<Sum>g \<leftarrow> gs. g) * (n * n)"
    by (induct gs) (auto simp: distrib_right)
  finally show ?thesis .
qed

text \<open>THE CLAIM-2 COMPOSITION (abstract over the run + size bound B): if the verifier's apply-run has L top-level
      applies, and every operand ROBDD in the run has \<le> B subtrees (nodes), then the total apply-work \<le> L * B^2
      -- polynomial once L (comparator-driven, \<le> chain-gap-sum * n^2) and B (per-BDD peak size, \<le> n*(n+1)^2 for the
      ratio-2 class via the swap + T4 model->actual) are polynomial. This is Apply_Count.total_apply_work_le, stated
      with L and B as the concrete parameters the network supplies.\<close>
theorem claim2_total_apply_poly:
  fixes run :: "(robdd \<times> robdd) list" and B :: nat
  assumes sz: "\<And>a b. (a, b) \<in> set run \<Longrightarrow> card (subtrees a) \<le> B \<and> card (subtrees b) \<le> B"
  shows "(\<Sum>(a, b) \<leftarrow> run. card (apply_keys a b)) \<le> length run * (B * B)"
  by (rule total_apply_work_le[OF sz])

text \<open>Instantiated shape for the network: with L = total comparators (\<le> gap-sum * n^2) and each comparator driving a
      bounded number of applies with operands of size \<le> B, the total apply-work is polynomial in n. The FULLY concrete
      form (run = the actual apply sequence, B from the peak theorem) awaits the Layer-2 _apply-fidelity identification
      that `apply_keys` = the real _apply's visited set; this theorem is the polynomial bound modulo that identification.\<close>
corollary claim2_poly_in_L_B:
  fixes run :: "(robdd \<times> robdd) list" and B L :: nat
  assumes sz: "\<And>a b. (a, b) \<in> set run \<Longrightarrow> card (subtrees a) \<le> B \<and> card (subtrees b) \<le> B"
      and lenL: "length run \<le> L"
  shows "(\<Sum>(a, b) \<leftarrow> run. card (apply_keys a b)) \<le> L * (B * B)"
proof -
  have "(\<Sum>(a, b) \<leftarrow> run. card (apply_keys a b)) \<le> length run * (B * B)"
    by (rule claim2_total_apply_poly[OF sz])
  also have "\<dots> \<le> L * (B * B)" using lenL by (rule mult_le_mono1)
  finally show ?thesis .
qed

end
