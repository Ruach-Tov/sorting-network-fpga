theory Runtime_Peak_Actual_R
  imports Tuple_Symmetric_Cap Tuple_Symmetric_Invariant Verifier_Faithfulness Robdd_Level_Count
begin

text \<open>ITEM (1), R-general: the mid-phase ACTUAL ROBDD node count is polynomial. Mirrors the final capstone
      network_robdd_node_count_poly, but for a mid-phase wire set (tuple-symmetric via phase_fold_preserves_tuple) and
      at the R-general degree (n+1)^R. Composes T4 (proper_subtree_count = code_wire_cost, per guarded wire) +
      code_verifier_cost_le_model (code <= model) + tuple_verifier_cost_poly (model <= card*n*(n+1)^R). The result is
      about the ACTUAL reduced-ROBDD reachable node count, not the model abstraction.\<close>
theorem midphase_robdd_node_count_poly_R:
  fixes F :: "bool list \<Rightarrow> bool list" and cs :: "(nat \<times> nat) list" and n g G R :: nat
  assumes g0: "g > 0" and gdvd: "g dvd G" and G0: "G > 0"
      and Rle: "G div g \<le> R"
      and sub: "set cs \<subseteq> set (phase_schedule g n)"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and guard0: "\<And>i x. i < n \<Longrightarrow> length x \<noteq> n \<Longrightarrow> \<not> wire_of F n i x"
      and factor: "\<And>i x y. i < n \<Longrightarrow> length x = n \<Longrightarrow> length y = n \<Longrightarrow>
                    count_res G (i mod G) x = count_res G (i mod G) y \<Longrightarrow>
                    wire_of F n i x = wire_of F n i y"
  shows "(\<Sum>wire \<in> (\<lambda>i. wire_of (\<lambda>x. run_pass cs (F x)) n i) ` {..<n}.
            card {t \<in> subtrees (build n 0 wire). \<not>(\<exists>b. t = Leaf b)})
          \<le> card ((\<lambda>i. wire_of (\<lambda>x. run_pass cs (F x)) n i) ` {..<n}) * n * ((n + 1) ^ R)"
proof -
  let ?H = "\<lambda>x. run_pass cs (F x)"
  let ?W = "(\<lambda>i. wire_of ?H n i) ` {..<n}"
  \<comment> \<open>every mid-phase wire is a wire_of, hence length-guarded (free)\<close>
  have guard: "\<And>wire. wire \<in> ?W \<Longrightarrow> wire_guard wire n"
    by (auto simp: wire_of_guarded)
  \<comment> \<open>F1: every mid-phase wire is tuple-symmetric at its own pair-set (Bocher's R-fold)\<close>
  have fold: "\<And>k. \<forall>i < n. tuple_within_run_symmetric (wire_of ?H n i) k G g (i mod g)"
    by (rule phase_fold_preserves_tuple[OF g0 gdvd G0 sub Flen guard0 factor])
  have ts: "\<And>wire k. wire \<in> ?W \<Longrightarrow> k \<le> n \<Longrightarrow>
              \<exists>G' g' r'. G' div g' \<le> R \<and> tuple_within_run_symmetric wire k G' g' r'"
  proof -
    fix wire k assume w: "wire \<in> ?W"
    from w obtain i where i: "i < n" and weq: "wire = wire_of ?H n i" by auto
    have "tuple_within_run_symmetric wire k G g (i mod g)" using fold[of k] i weq by blast
    thus "\<exists>G' g' r'. G' div g' \<le> R \<and> tuple_within_run_symmetric wire k G' g' r'"
      using Rle by blast
  qed
  have finW: "finite ?W" by simp
  \<comment> \<open>per wire: the ROBDD proper-subtree count IS code_wire_cost (T4, datatype canonicity)\<close>
  have "(\<Sum>wire \<in> ?W. card {t \<in> subtrees (build n 0 wire). \<not>(\<exists>b. t = Leaf b)})
          = (\<Sum>wire \<in> ?W. code_wire_cost wire n)"
  proof (rule sum.cong[OF refl])
    fix wire assume "wire \<in> ?W"
    thus "card {t \<in> subtrees (build n 0 wire). \<not>(\<exists>b. t = Leaf b)} = code_wire_cost wire n"
      by (rule proper_subtree_count_eq_code_wire_cost[OF guard])
  qed
  also have "\<dots> = code_verifier_cost ?W n" by (simp add: code_verifier_cost_def)
  also have "\<dots> \<le> verifier_cost ?W n" by (rule code_verifier_cost_le_model)
  also have "\<dots> \<le> card ?W * n * ((n + 1) ^ R)" by (rule tuple_verifier_cost_poly[OF finW ts])
  finally show ?thesis .
qed

end
