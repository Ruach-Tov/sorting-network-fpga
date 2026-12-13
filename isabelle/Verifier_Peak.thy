theory Verifier_Peak
  imports Gap_Network
begin

text \<open>R1: during the gap-1 phase of any pre@[2,1] network, EVERY mid-state (every prefix cs' of the gap-1 schedule
      applied to the completed-gap-2 state) has all wires within_run_symmetric mod 2. Generalizes the completed-phase
      capstone (which uses the whole phase_schedule 1 n) to arbitrary prefixes -- inrange holds for prefixes since a
      sublist of an in-range list is in-range.\<close>
lemma gap1_prefix_within_run_symmetric:
  fixes gs pre :: "nat list" and n i k :: nat and cs' :: "(nat \<times> nat) list"
  assumes chain: "div_chain gs" and shape: "gs = pre @ [2, 1]"
      and cut: "k \<le> n"
      and prefix: "\<exists>rest. phase_schedule 1 n = cs' @ rest"
  shows "within_run_symmetric (wire_of (\<lambda>x. run_pass cs' (net_run (pre @ [2]) n x)) n i) k 2"
proof -
  have adjacency: "\<forall>j < length (pre @ [2]) - 1. (pre @ [2]) ! Suc j dvd (pre @ [2]) ! j"
  proof (intro allI impI)
    fix j assume jp: "j < length (pre @ [2]) - 1"
    have gadj: "gs ! Suc j dvd gs ! j" using chain shape jp unfolding div_chain_def by simp
    have e1: "(pre @ [2]) ! j = gs ! j" using shape jp by (simp add: nth_append)
    have e2: "(pre @ [2]) ! Suc j = gs ! Suc j" using shape jp by (simp add: nth_append)
    show "(pre @ [2]) ! Suc j dvd (pre @ [2]) ! j" using gadj e1 e2 by simp
  qed
  have alleven: "\<forall>g0 \<in> set (pre @ [2]). 2 dvd g0"
    by (rule div_chain_prefix_all_even[OF adjacency]) simp_all
  have pres: "preserves_class_popcount (net_run (pre @ [2]) n) n 2"
    by (rule net_run_even_preserves_class_popcount_2[OF alleven])
  have sorts: "phase_sorts_classes (net_run (pre @ [2]) n) n 2"
    by (rule net_run_prefix2_sorts[OF phase_run_sorts_uncond[of 2 n]]) simp
  from prefix obtain rest where sch: "phase_schedule 1 n = cs' @ rest" by blast
  have inrange_full: "\<forall>(a,b)\<in>set (phase_schedule 1 n). a < n \<and> b < n \<and> a \<noteq> b"
    using phase_schedule_1_inrange by fastforce
  have inrange: "\<forall>(a,b)\<in>set cs'. a < n \<and> b < n \<and> a \<noteq> b"
    using inrange_full sch by auto
  have Mlen: "\<And>x. length x = n \<Longrightarrow> length (net_run (pre @ [2]) n x) = n" by (simp add: net_run_length)
  show ?thesis
    by (rule network_wire_within_run_symmetric[OF sorts pres _ cut inrange Mlen]) simp
qed

text \<open>R1 (the runtime-relevant peak bound): the MODEL verifier cost of any mid-state during the gap-1 phase of a
      pre@[2,1] network is \<le> card wires * n^3. Since peak_live (during the final phase) is bounded by this cost at
      every step, peak memory DURING THE FINAL PHASE is polynomial, UNCONDITIONALLY, for the whole class -- no simplex,
      no gap-depth restriction, assembly of proved lemmas. (The peak's OCCURRENCE in the final phase is measured, not
      proved; this theorem bounds the final-phase states, which is where the measured peak lies.)\<close>
theorem gap1_midstate_verifier_cost_poly:
  fixes gs pre :: "nat list" and n :: nat and cs' :: "(nat \<times> nat) list"
  assumes chain: "div_chain gs" and shape: "gs = pre @ [2, 1]"
      and prefix: "\<exists>rest. phase_schedule 1 n = cs' @ rest"
  shows "verifier_cost ((\<lambda>i. wire_of (\<lambda>x. run_pass cs' (net_run (pre @ [2]) n x)) n i) ` {..<n}) n
           \<le> card ((\<lambda>i. wire_of (\<lambda>x. run_pass cs' (net_run (pre @ [2]) n x)) n i) ` {..<n}) * n * (n * n)"
proof (rule verifier_cost_within_run_poly)
  show "finite ((\<lambda>i. wire_of (\<lambda>x. run_pass cs' (net_run (pre @ [2]) n x)) n i) ` {..<n})" by simp
next
  fix wire k assume w: "wire \<in> (\<lambda>i. wire_of (\<lambda>x. run_pass cs' (net_run (pre @ [2]) n x)) n i) ` {..<n}"
    and k: "k < n"
  from w obtain i where i: "i < n" and weq: "wire = wire_of (\<lambda>x. run_pass cs' (net_run (pre @ [2]) n x)) n i" by auto
  show "within_run_symmetric wire k 2"
    unfolding weq by (rule gap1_prefix_within_run_symmetric[OF chain shape less_imp_le[OF k] prefix])
qed

end
