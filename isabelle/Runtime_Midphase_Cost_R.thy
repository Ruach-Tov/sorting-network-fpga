theory Runtime_Midphase_Cost_R
  imports Tuple_Symmetric_Cap Tuple_Symmetric_Invariant Verifier_Faithfulness
begin

text \<open>THE R-SWAP (bounded-ratio generalization of midphase_shared_cost_poly_final): compose Bocher's R-fold
      phase_fold_preserves_tuple with the R-cost aggregate to bound the mid-phase MODEL shared cost by card*n*(n+1)^R,
      where R bounds the adjacent ratio G div g. Loosest hypothesis (the base `factor`); the ratio only parameterizes
      the cap's degree, not the theorem's logic.\<close>
theorem midphase_shared_cost_poly_R:
  fixes F :: "bool list \<Rightarrow> bool list" and cs :: "(nat \<times> nat) list" and n g G R :: nat
  assumes g0: "g > 0" and gdvd: "g dvd G" and G0: "G > 0"
      and Rle: "G div g \<le> R"
      and sub: "set cs \<subseteq> set (phase_schedule g n)"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and guard: "\<And>i x. i < n \<Longrightarrow> length x \<noteq> n \<Longrightarrow> \<not> wire_of F n i x"
      and factor: "\<And>i x y. i < n \<Longrightarrow> length x = n \<Longrightarrow> length y = n \<Longrightarrow>
                    count_res G (i mod G) x = count_res G (i mod G) y \<Longrightarrow>
                    wire_of F n i x = wire_of F n i y"
  shows "shared_verifier_cost ((\<lambda>i. wire_of (\<lambda>x. run_pass cs (F x)) n i) ` {..<n}) n
           \<le> card ((\<lambda>i. wire_of (\<lambda>x. run_pass cs (F x)) n i) ` {..<n}) * n * ((n + 1) ^ R)"
proof -
  let ?H = "\<lambda>x. run_pass cs (F x)"
  let ?W = "(\<lambda>i. wire_of ?H n i) ` {..<n}"
  have fold: "\<And>k. \<forall>i < n. tuple_within_run_symmetric (wire_of ?H n i) k G g (i mod g)"
    by (rule phase_fold_preserves_tuple[OF g0 gdvd G0 sub Flen guard factor])
  have ts: "\<And>wire k. wire \<in> ?W \<Longrightarrow> k \<le> n \<Longrightarrow>
              \<exists>G' g' r'. G' div g' \<le> R \<and> tuple_within_run_symmetric wire k G' g' r'"
  proof -
    fix wire k assume w: "wire \<in> ?W"
    from w obtain i where i: "i < n" and weq: "wire = wire_of ?H n i" by auto
    have "tuple_within_run_symmetric wire k G g (i mod g)"
      using fold[of k] i weq by blast
    thus "\<exists>G' g' r'. G' div g' \<le> R \<and> tuple_within_run_symmetric wire k G' g' r'"
      using Rle by blast
  qed
  have finW: "finite ?W" by simp
  have "shared_verifier_cost ?W n \<le> verifier_cost ?W n" by (rule shared_le_verifier_cost[OF finW])
  also have "\<dots> \<le> card ?W * n * ((n + 1) ^ R)"
    by (rule tuple_verifier_cost_poly[OF finW ts])
  finally show ?thesis .
qed

end
