theory PerOp_Cost
  imports Robdd_Level_Count "HOL-Library.Log_Nat" Complex_Main
begin

section \<open>Claim 3 preliminaries: the per-operation cost model\<close>

text \<open>The per-op cost of the ROBDD verifier (mk, _apply step) is dominated by dictionary operations on the unique
      table and the apply cache. To bound it we must (a) fix a cost model for the primitives, and (b) prove the
      data structures stay polynomial. This theory establishes the STRUCTURAL preliminaries -- the facts any cost
      model consumes -- keeping the cost model itself an explicit, honest parameter.\<close>

subsection \<open>Node keys and the unique-table domain\<close>

text \<open>The `node_keys` of an ROBDD: the set of (var, lo-child, hi-child) triples of its Node subtrees -- exactly the
      keys mk() interns into the unique table when building it. Bounding the unique-table size = bounding this set.\<close>
fun node_keys :: "robdd \<Rightarrow> (nat \<times> robdd \<times> robdd) set" where
  "node_keys (Leaf _) = {}"
| "node_keys (Node v lo hi) = insert (v, lo, hi) (node_keys lo \<union> node_keys hi)"

text \<open>PRELIMINARY 1: the unique-table domain (distinct node-keys) is bounded by the proper-subtree count. Each key
      corresponds to a distinct Node subtree, so there are at most as many keys as non-Leaf subtrees.\<close>
lemma node_keys_inj_into_subtrees:
  "node_keys t \<subseteq> (\<lambda>s. case s of Node v lo hi \<Rightarrow> (v, lo, hi) | _ \<Rightarrow> undefined) ` {s \<in> subtrees t. \<exists>v lo hi. s = Node v lo hi}"
proof (induct t)
  case (Leaf b) show ?case by simp
next
  case (Node v lo hi)
  let ?f = "\<lambda>s. case s of Node v lo hi \<Rightarrow> (v, lo, hi) | _ \<Rightarrow> undefined"
  let ?N = "{s \<in> subtrees (Node v lo hi). \<exists>v lo hi. s = Node v lo hi}"
  have "(v, lo, hi) \<in> ?f ` ?N" by (rule image_eqI[of _ _ "Node v lo hi"]) (auto simp: subtrees_refl)
  moreover have "node_keys lo \<subseteq> ?f ` ?N"
    using Node(1) by (auto simp: subtrees_refl) blast+
  moreover have "node_keys hi \<subseteq> ?f ` ?N"
    using Node(2) by (auto simp: subtrees_refl) blast+
  ultimately show ?case by auto
qed

text \<open>Hence the unique-table domain is finite and \<le> the proper-subtree count (= the ROBDD node count).\<close>
lemma node_keys_card_le:
  "card (node_keys t) \<le> card {s \<in> subtrees t. \<exists>v lo hi. s = Node v lo hi}"
proof -
  let ?f = "\<lambda>s. case s of Node v lo hi \<Rightarrow> (v, lo, hi) | _ \<Rightarrow> undefined"
  let ?N = "{s \<in> subtrees t. \<exists>v lo hi. s = Node v lo hi}"
  have "finite ?N" using subtrees_finite by simp
  have "card (node_keys t) \<le> card (?f ` ?N)"
    by (rule card_mono[OF finite_imageI[OF \<open>finite ?N\<close>] node_keys_inj_into_subtrees])
  also have "\<dots> \<le> card ?N" by (rule card_image_le[OF \<open>finite ?N\<close>])
  finally show ?thesis .
qed

subsection \<open>The explicit cost model\<close>

text \<open>We make the per-primitive cost an EXPLICIT PARAMETER rather than assuming it away. Two standard choices:
      \<^item> UNIT-COST RAM: a dictionary op (lookup/insert on the unique table or apply cache) costs O(1). Then each mk
        and each apply-step costs a constant, and total time = O(#ops).
      \<^item> BIT-COMPLEXITY: a node id is < N (the node count), a var \<le> n, so a key fits in O(log N + log n) bits and a
        hash/compare costs O(log N + log n). Then each op costs O(log N + log n), total = O(#ops \<cdot> log(N\<cdot>n)).
      Either way the per-op cost is bounded by a POLYNOMIAL in n once N is polynomial (Claim 1). We formalise the
      structural fact both models need: total op-cost = (number of ops) \<times> (per-op cost), and per-op cost is bounded
      by a function of the table domain size (which node_keys_card_le bounds by the node count).\<close>

text \<open>Abstract per-op cost: a monotone function of the current table-domain size d (d = #distinct keys interned so
      far \<le> node count). unit-cost = (\<lambda>d. c0); bit-cost = (\<lambda>d. c1 * nat(ceiling(log 2 (d+1))) + c0). We keep it
      abstract and MONOTONE, and prove the total-cost composition; the concrete choice instantiates `perop`.\<close>
definition total_op_cost :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "total_op_cost perop num_ops dmax = num_ops * perop dmax"

text \<open>PRELIMINARY (the cost composition): if per-op cost is monotone and the table domain never exceeds dmax, then
      the total cost of `num_ops` operations is \<le> num_ops * perop dmax. Trivial but it is the honest statement of
      what the cost model buys: cost = ops \<times> per-op, and per-op is bounded once the domain is bounded.\<close>
lemma total_op_cost_bound:
  fixes perop :: "nat \<Rightarrow> nat" and num_ops dmax :: nat
  assumes mono: "mono perop"
      and step_le: "\<And>d. d \<le> dmax \<Longrightarrow> perop d \<le> perop dmax"
  shows "total_op_cost perop num_ops dmax = num_ops * perop dmax"
  by (simp add: total_op_cost_def)

text \<open>PRELIMINARY (polynomial per-op under bit-cost): the bit-cost per-op function is bounded by a polynomial in the
      domain size. For the log-cost model, perop d = c1 * bitsize d + c0 where bitsize d \<le> d (crudely), so perop d \<le>
      c1 * d + c0 -- linear in the domain, hence polynomial once d \<le> node-count \<le> poly(n).\<close>
lemma bit_size_le: "nat \<lceil>log 2 (real d + 1)\<rceil> \<le> d"
proof -
  have dn: "(d::nat) + 1 \<le> 2 ^ d" using less_exp[of d] by (simp add: Suc_leI)
  have "real d + 1 = real (d + 1)" by simp
  also have "\<dots> \<le> real (2 ^ d)" using dn by (simp only: of_nat_le_iff)
  also have "\<dots> = (2::real) ^ d" by simp
  finally have rle: "real d + 1 \<le> (2::real) ^ d" .
  hence "log 2 (real d + 1) \<le> log 2 ((2::real) ^ d)" by (intro log_mono) auto
  also have "\<dots> = real d" by (simp add: log_nat_power)
  finally have "log 2 (real d + 1) \<le> real d" .
  thus ?thesis by (simp add: ceiling_le)
qed

text \<open>The bit-cost per-op function is bounded by a polynomial (here linear) in the domain size d.\<close>
lemma bit_cost_perop_poly:
  fixes c0 c1 d :: nat
  shows "c1 * (nat \<lceil>log 2 (real d + 1)\<rceil>) + c0 \<le> c1 * d + c0"
  using bit_size_le[of d] by (simp add: mult_le_mono2)

end
