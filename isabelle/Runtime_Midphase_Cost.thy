theory Runtime_Midphase_Cost
  imports Pair_Symmetric_Invariant Verifier_Faithfulness
begin

text \<open>THE SWAP (F1 landed): compose Bocher's phase_fold_preserves_pair with the pair-symmetric cost machinery to
      bound the mid-phase MODEL shared cost, at the LOOSEST hypothesis (Heath's directive): the base state F factors
      through one mod-2g class count. The ratio-2 restriction lives ONLY in dischargeability of `factor`, never in this
      theorem's logic -- the theorem consumes whatever base you can discharge.\<close>
theorem midphase_shared_cost_poly_final:
  fixes F :: "bool list \<Rightarrow> bool list" and cs :: "(nat \<times> nat) list" and n g :: nat
  assumes g0: "g > 0"
      and sub: "set cs \<subseteq> set (phase_schedule g n)"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and guard: "\<And>i x. i < n \<Longrightarrow> length x \<noteq> n \<Longrightarrow> \<not> wire_of F n i x"
      and factor: "\<And>i x y. i < n \<Longrightarrow> length x = n \<Longrightarrow> length y = n \<Longrightarrow>
                    count_res (2*g) (i mod (2*g)) x = count_res (2*g) (i mod (2*g)) y \<Longrightarrow>
                    wire_of F n i x = wire_of F n i y"
  shows "shared_verifier_cost ((\<lambda>i. wire_of (\<lambda>x. run_pass cs (F x)) n i) ` {..<n}) n
           \<le> card ((\<lambda>i. wire_of (\<lambda>x. run_pass cs (F x)) n i) ` {..<n}) * n * ((n + 1) * (n + 1))"
proof -
  let ?G = "\<lambda>x. run_pass cs (F x)"
  let ?W = "(\<lambda>i. wire_of ?G n i) ` {..<n}"
  \<comment> \<open>F1 (Bocher): every wire of the mid-phase state is pair-symmetric at its own pair, at every cut k\<close>
  have fold: "\<And>k. \<forall>i < n. pair_within_run_symmetric (wire_of ?G n i) k (2*g) (i mod g) (i mod g + g)"
    by (rule phase_fold_preserves_pair[OF g0 sub Flen guard factor])
  \<comment> \<open>hence each wire in ?W is pair-symmetric at SOME (G,r,r2) -- the existential interface\<close>
  have ps: "\<And>wire k. wire \<in> ?W \<Longrightarrow> k \<le> n \<Longrightarrow> \<exists>G r r2. pair_within_run_symmetric wire k G r r2"
  proof -
    fix wire k assume w: "wire \<in> ?W"
    from w obtain i where i: "i < n" and weq: "wire = wire_of ?G n i" by auto
    have "pair_within_run_symmetric wire k (2*g) (i mod g) (i mod g + g)"
      using fold[of k] i weq by blast
    thus "\<exists>G r r2. pair_within_run_symmetric wire k G r r2" by blast
  qed
  have finW: "finite ?W" by simp
  \<comment> \<open>shared \<le> sum \<le> card.n.(n+1)^2\<close>
  have "shared_verifier_cost ?W n \<le> verifier_cost ?W n" by (rule shared_le_verifier_cost[OF finW])
  also have "\<dots> \<le> card ?W * n * ((n + 1) * (n + 1))"
    by (rule pair_verifier_cost_poly_ex[OF finW ps])
  finally show ?thesis .
qed

end
