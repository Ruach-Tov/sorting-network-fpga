theory Runtime_Peak_AllPhase
  imports Runtime_Peak_Actual_R
begin

text \<open>ALL-PHASE MAX (item 1 residue): peak_live = the maximum, over all comparator-prefix states of the run, of that
      state's actual ROBDD node count. If every such state is bounded by B (each a mid-phase state to which
      midphase_robdd_node_count_poly_R applies), then peak_live \<le> B. This is the abstract max-composition; the concrete
      instantiation (that each live state IS a mid-phase state with the factor hypothesis discharged by the chain's
      base-discharge) is the interface into Bocher's net_run/base machinery.\<close>

text \<open>The node count of a wire set (the peak_live quantity at a given live state).\<close>
definition state_node_count :: "(bool list \<Rightarrow> bool list) \<Rightarrow> nat \<Rightarrow> nat" where
  "state_node_count H n = (\<Sum>wire \<in> (\<lambda>i. wire_of H n i) ` {..<n}.
      card {t \<in> subtrees (build n 0 wire). \<not>(\<exists>b. t = Leaf b)})"

text \<open>Max over the list form (peak_live as the max of the node counts along the run).\<close>
lemma peak_live_le:
  fixes states :: "(bool list \<Rightarrow> bool list) list" and B n :: nat
  assumes bound: "\<And>H. H \<in> set states \<Longrightarrow> state_node_count H n \<le> B"
  shows "Max (insert 0 ((\<lambda>H. state_node_count H n) ` set states)) \<le> B"
proof (rule Max.boundedI)
  show "finite (insert 0 ((\<lambda>H. state_node_count H n) ` set states))" by simp
  show "insert 0 ((\<lambda>H. state_node_count H n) ` set states) \<noteq> {}" by simp
  fix a assume "a \<in> insert 0 ((\<lambda>H. state_node_count H n) ` set states)"
  thus "a \<le> B" using bound by auto
qed

end
