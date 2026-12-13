theory Robdd_Canonicity
  imports Verifier_Faithfulness
begin

text \<open>THE CANONICITY INSTANCE (Bocher, conv 125; Heath scoped option A).

      A formal ROBDD as a canonical tree: ordering + reducedness by
      well-formedness predicate; SHARING is modelled by counting
      DISTINCT subtrees (the Python table interns structurally-equal
      triples, so distinct-subtree count = table node count reachable
      from the root). The target theorem chain:
        T1 datatype/wf/eval/subtrees (this section)
        T2 existence+uniqueness of the canonical form (Shannon)
        T3 level-k nodes \<leftrightarrow> dependent cofactors (bijection)
        T4 distinct-node count = code_wire_cost
      After T4 the only unformalized residue in the model\<rightarrow>code chain is
      the 12-line inspection that Python mk() implements intern+elide
      (mapped line-by-line in comments), guarded by
      test_canonicity_bridge.py as executable regression.\<close>

subsection \<open>T1: the datatype, well-formedness, evaluation, subtrees\<close>

datatype robdd = Leaf bool | Node nat robdd robdd

text \<open>Variables of a tree (for the ordering invariant).\<close>

fun rvar :: "robdd \<Rightarrow> nat \<Rightarrow> nat" where
  "rvar (Leaf b) d = d"
| "rvar (Node v lo hi) d = v"

text \<open>Well-formed at-or-below level v, over n variables: node variables
      strictly increase downward, all < n, and no redundant node
      (lo = hi is forbidden — the elision invariant).\<close>

fun wf_robdd :: "nat \<Rightarrow> nat \<Rightarrow> robdd \<Rightarrow> bool" where
  "wf_robdd n v (Leaf b) = True"
| "wf_robdd n v (Node w lo hi) =
     (v \<le> w \<and> w < n \<and> lo \<noteq> hi
      \<and> wf_robdd n (Suc w) lo \<and> wf_robdd n (Suc w) hi)"

text \<open>Evaluation against the suffix of the input from level v: the tree
      at level v reads variables v..n-1, i.e. positions 0..(n-v-1) of
      the length-(n-v) suffix s. A Node w branches on s!(w - v).\<close>

fun reval :: "nat \<Rightarrow> robdd \<Rightarrow> bool list \<Rightarrow> bool" where
  "reval v (Leaf b) s = b"
| "reval v (Node w lo hi) s =
     (if s ! (w - v) then reval v hi s else reval v lo s)"

text \<open>The set of subtrees (the shared-node universe): every distinct
      subtree is one interned table entry in the Python.\<close>

fun subtrees :: "robdd \<Rightarrow> robdd set" where
  "subtrees (Leaf b) = {Leaf b}"
| "subtrees (Node v lo hi) = insert (Node v lo hi) (subtrees lo \<union> subtrees hi)"

text \<open>Proper (non-terminal) subtrees at variable-level k — the level-k
      node set, the object T3 counts.\<close>

definition level_nodes :: "robdd \<Rightarrow> nat \<Rightarrow> robdd set" where
  "level_nodes t k = {s \<in> subtrees t. \<exists>lo hi. s = Node k lo hi}"

lemma subtrees_finite: "finite (subtrees t)"
  by (induct t) auto

lemma level_nodes_finite: "finite (level_nodes t k)"
  unfolding level_nodes_def by (simp add: subtrees_finite)

text \<open>Levels partition the proper subtrees: a Node sits at exactly its
      own variable's level.\<close>

lemma level_nodes_disjoint:
  "j \<noteq> k \<Longrightarrow> level_nodes t j \<inter> level_nodes t k = {}"
  unfolding level_nodes_def by auto

lemma proper_subtrees_eq_union_levels:
  assumes "wf_robdd n v t"
  shows "{s \<in> subtrees t. \<not>(\<exists>b. s = Leaf b)} = (\<Union>k<n. level_nodes t k)"
proof -
  have vars: "\<And>w lo hi. Node w lo hi \<in> subtrees t \<Longrightarrow> w < n"
    using assms
  proof (induct t arbitrary: v)
    case (Leaf b) thus ?case by simp
  next
    case (Node u lo0 hi0)
    from Node.prems(2) have wfu: "u < n" and wlo: "wf_robdd n (Suc u) lo0" and whi: "wf_robdd n (Suc u) hi0"
      by auto
    from Node.prems(1) consider "Node w lo hi = Node u lo0 hi0"
      | "Node w lo hi \<in> subtrees lo0" | "Node w lo hi \<in> subtrees hi0" by auto
    thus ?case
    proof cases
      case 1 thus ?thesis using wfu by simp
    next
      case 2 thus ?thesis using Node.hyps(1)[OF 2 wlo] by simp
    next
      case 3 thus ?thesis using Node.hyps(2)[OF 3 whi] by simp
    qed
  qed
  show ?thesis
  proof (intro set_eqI iffI)
    fix s assume "s \<in> {s \<in> subtrees t. \<not>(\<exists>b. s = Leaf b)}"
    then obtain w lo hi where s: "s = Node w lo hi" and mem: "s \<in> subtrees t"
      by (cases s) auto
    from vars[of w lo hi] mem s have "w < n" by simp
    thus "s \<in> (\<Union>k<n. level_nodes t k)"
      unfolding level_nodes_def using s mem by auto
  next
    fix s assume "s \<in> (\<Union>k<n. level_nodes t k)"
    thus "s \<in> {s \<in> subtrees t. \<not>(\<exists>b. s = Leaf b)}"
      unfolding level_nodes_def by auto
  qed
qed


subsection \<open>T2: existence — the Shannon build of the canonical form\<close>

text \<open>Build the canonical ROBDD of a function on the last n - v
      variables by Shannon expansion at v: recurse on the two cofactors;
      if they yield the SAME tree, elide (return it); else make a Node.
      Termination: v counts up to n. The function argument is the wire's
      cofactor as a function of the length-(n - v) suffix.\<close>

function (sequential) build :: "nat \<Rightarrow> nat \<Rightarrow> (bool list \<Rightarrow> bool) \<Rightarrow> robdd" where
  "build n v f =
     (if n \<le> v then Leaf (f [])
      else (let lo = build n (Suc v) (\<lambda>s. f (False # s));
                hi = build n (Suc v) (\<lambda>s. f (True # s))
            in if lo = hi then lo else Node v lo hi))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(n, v, f). n - v)") auto

declare build.simps [simp del]

lemma wf_robdd_mono: "wf_robdd n v' t \<Longrightarrow> v \<le> v' \<Longrightarrow> wf_robdd n v t"
  by (cases t) auto

lemma build_wf: "wf_robdd n v (build n v f)"
proof (induct "n - v" arbitrary: v f)
  case 0
  hence "n \<le> v" by simp
  thus ?case by (simp add: build.simps)
next
  case (Suc d)
  hence vn: "v < n" by auto
  have dstep: "d = n - Suc v" using Suc.hyps(2) by simp
  have wlo: "wf_robdd n (Suc v) (build n (Suc v) (\<lambda>s. f (False # s)))"
    using Suc.hyps(1) dstep by blast
  have whi: "wf_robdd n (Suc v) (build n (Suc v) (\<lambda>s. f (True # s)))"
    using Suc.hyps(1) dstep by blast
  show ?case
  proof (cases "build n (Suc v) (\<lambda>s. f (False # s)) = build n (Suc v) (\<lambda>s. f (True # s))")
    case True
    have "build n v f = build n (Suc v) (\<lambda>s. f (False # s))"
      using True vn by (simp add: build.simps Let_def)
    thus ?thesis using wf_robdd_mono[OF wlo] by simp
  next
    case False
    have "build n v f = Node v (build n (Suc v) (\<lambda>s. f (False # s)))
                               (build n (Suc v) (\<lambda>s. f (True # s)))"
      using False vn by (simp add: build.simps Let_def)
    thus ?thesis using vn wlo whi False by simp
  qed
qed


lemma reval_shift:
  assumes "wf_robdd n (Suc v) t"
  shows "reval v t (b # s') = reval (Suc v) t s'"
  using assms
proof (induct t arbitrary: v b s')
  case (Leaf c) thus ?case by simp
next
  case (Node w lo hi)
  from Node.prems have wv: "Suc v \<le> w" and wlo: "wf_robdd n (Suc w) lo" and whi: "wf_robdd n (Suc w) hi"
    by auto
  have idx: "w - v = Suc (w - Suc v)" using wv by simp
  have read: "(b # s') ! (w - v) = s' ! (w - Suc v)" using idx by simp
  \<comment> \<open>the subtrees are wf at Suc w \<ge> Suc (Suc v)... but the IH wants
      them wf at Suc (v') for the branch level v' — the recursive reval
      calls keep level v (reval v hi s etc. in the fun equations read
      indices w' - v). So the IH applies at the SAME v with the deeper
      trees: need wf at Suc v for lo/hi, which follows from wf at Suc w
      by monotonicity (Suc v \<le> Suc w).\<close>
  have wlo': "wf_robdd n (Suc v) lo" using wf_robdd_mono[OF wlo] wv by simp
  have whi': "wf_robdd n (Suc v) hi" using wf_robdd_mono[OF whi] wv by simp
  \<comment> \<open>WAIT: the IH from the datatype induction is about lo/hi at ANY v.
      reval v (Node w lo hi) (b#s') = if (b#s')!(w-v) then reval v hi (b#s') else ...
      and reval (Suc v) (Node w lo hi) s' = if s'!(w - Suc v) then reval (Suc v) hi s' ...
      By read, the conditions agree; by IH (with wf at Suc v... the IH needs
      wf_robdd n (Suc v') for ITS v' — instantiate IH at v with wlo'), the branches agree.\<close>
  show ?case using read Node.hyps(1)[OF wlo'] Node.hyps(2)[OF whi'] by simp
qed

lemma build_unfold_lt:
  assumes "v < n"
  shows "build n v f = (if build n (Suc v) (\<lambda>s. f (False # s)) = build n (Suc v) (\<lambda>s. f (True # s))
                        then build n (Suc v) (\<lambda>s. f (False # s))
                        else Node v (build n (Suc v) (\<lambda>s. f (False # s)))
                                    (build n (Suc v) (\<lambda>s. f (True # s))))"
proof -
  have g: "\<not> n \<le> v" using assms by simp
  show ?thesis
    apply (subst build.simps)
    apply (simp only: g if_False Let_def)
    done
qed

lemma build_correct:
  assumes "length s = n - v"
  shows "reval v (build n v f) s = f s"
  using assms
proof (induct "n - v" arbitrary: v f s)
  case 0
  hence "n \<le> v" and "s = []" by auto
  thus ?case by (simp add: build.simps)
next
  case (Suc d)
  hence vn: "v < n" by auto
  have dstep: "d = n - Suc v" using Suc.hyps(2) by simp
  from Suc.prems have ls: "length s = Suc d" using Suc.hyps(2) by simp
  then obtain b s' where s: "s = b # s'" and ls': "length s' = d" by (cases s) auto
  have ls'n: "length s' = n - Suc v" using ls' dstep by simp
  let ?lo = "build n (Suc v) (\<lambda>t. f (False # t))"
  let ?hi = "build n (Suc v) (\<lambda>t. f (True # t))"
  have ihlo: "reval (Suc v) ?lo s' = f (False # s')"
    by (rule Suc.hyps(1)[OF dstep ls'n])
  have ihhi: "reval (Suc v) ?hi s' = f (True # s')"
    by (rule Suc.hyps(1)[OF dstep ls'n])
  have unf: "build n v f = (if ?lo = ?hi then ?lo else Node v ?lo ?hi)"
    by (rule build_unfold_lt[OF vn])
  show ?case
  proof (cases "?lo = ?hi")
    case True
    have beq: "build n v f = ?lo" using unf True by simp
    have fsame: "f (False # s') = f (True # s')" using True ihlo ihhi by simp
    have shift: "reval v ?lo (b # s') = reval (Suc v) ?lo s'"
      by (rule reval_shift[OF build_wf[of n "Suc v" "\<lambda>t. f (False # t)"]])
    have "reval v (build n v f) s = reval (Suc v) ?lo s'"
      using beq s shift by simp
    also have "\<dots> = f s" using ihlo fsame s by (cases b) auto
    finally show ?thesis .
  next
    case False
    have beq: "build n v f = Node v ?lo ?hi" using unf False by simp
    have shlo: "reval v ?lo (b # s') = reval (Suc v) ?lo s'"
      by (rule reval_shift[OF build_wf[of n "Suc v" "\<lambda>t. f (False # t)"]])
    have shhi: "reval v ?hi (b # s') = reval (Suc v) ?hi s'"
      by (rule reval_shift[OF build_wf[of n "Suc v" "\<lambda>t. f (True # t)"]])
    have "reval v (build n v f) s = (if b then reval v ?hi (b # s') else reval v ?lo (b # s'))"
      using beq s by simp
    also have "\<dots> = f s" using shlo shhi ihlo ihhi s by (cases b) auto
    finally show ?thesis .
  qed
qed

text \<open>NOTE (T2c abandoned as unnecessary): abstract canonical-form
      uniqueness (the 4-case separation theorem) is NOT needed for T3.
      Subtrees of build are builds of cofactors (verified n=5 x 60
      random functions), so injectivity comes from build_correct
      directly: build n w g = build n w g' implies g = g' on suffixes.
      See the T3 design note in the ledger (Bocher to Iyun,
      conv 125).\<close>

end
