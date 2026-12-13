theory Robdd_Level_Count
  imports Robdd_Canonicity Verifier_Faithfulness
begin

text \<open>[prose: RUNTIME-FAITHFULNESS-PROOF.md \<section>4 (canonicity: model cost = ROBDD node count)]
      T3 + T4 (Iyun): the level-k node count of the canonical ROBDD equals the dependent-cofactor count,
      and the total proper-subtree count equals code_wire_cost. Composes with Bocher's T1/T2 (build, build_correct,
      build_unfold_lt, level_nodes, proper_subtrees_eq_union_levels) via the build-cofactor bridge.\<close>

subsection \<open>Subtree characterization: subtrees of build are builds of cofactors\<close>

text \<open>Every subtree of build n v f is build n w g for some w \<ge> v and some g reachable by prepending bits.
      The recursion of build follows prefix extension, so a level-w subtree is build n w of a cofactor.\<close>

lemma subtree_of_build_is_build:
  "t \<in> subtrees (build n v f) \<Longrightarrow> \<exists>w g. v \<le> w \<and> t = build n w g"
proof (induct "n - v" arbitrary: v f t)
  case 0
  hence "n \<le> v" by simp
  hence "build n v f = Leaf (f [])" by (simp add: build.simps)
  with 0 have "t = Leaf (f [])" by simp
  moreover have "Leaf (f []) = build n v f" using \<open>n \<le> v\<close> by (simp add: build.simps)
  ultimately show ?case using \<open>n \<le> v\<close> le_refl by metis
next
  case (Suc d)
  show ?case
  proof (cases "n \<le> v")
    case True
    hence "build n v f = Leaf (f [])" by (simp add: build.simps)
    with Suc.prems have "t = Leaf (f [])" by simp
    thus ?thesis using True by (metis \<open>build n v f = Leaf (f [])\<close> le_refl)
  next
    case False
    let ?lo = "build n (Suc v) (\<lambda>s. f (False # s))"
    let ?hi = "build n (Suc v) (\<lambda>s. f (True # s))"
    have bu: "build n v f = (if ?lo = ?hi then ?lo else Node v ?lo ?hi)"
      using False by (simp add: build.simps Let_def)
    have dv: "d = n - Suc v" using Suc.hyps(2) False by simp
    show ?thesis
    proof (cases "?lo = ?hi")
      case True
      with bu have "build n v f = ?lo" by simp
      with Suc.prems have "t \<in> subtrees ?lo" by simp
      then obtain w g where "Suc v \<le> w" "t = build n w g" using Suc.hyps(1)[OF dv] by blast
      thus ?thesis using Suc_leD by blast
    next
      case False
      with bu have bn: "build n v f = Node v ?lo ?hi" by simp
      with Suc.prems have "t \<in> subtrees (Node v ?lo ?hi)" by simp
      hence "t = Node v ?lo ?hi \<or> t \<in> subtrees ?lo \<or> t \<in> subtrees ?hi" by simp
      thus ?thesis
      proof (elim disjE)
        assume "t = Node v ?lo ?hi"
        thus ?thesis using bn le_refl by metis
      next
        assume "t \<in> subtrees ?lo"
        then obtain w g where "Suc v \<le> w" "t = build n w g" using Suc.hyps(1)[OF dv] by blast
        thus ?thesis using Suc_leD by blast
      next
        assume "t \<in> subtrees ?hi"
        then obtain w g where "Suc v \<le> w" "t = build n w g" using Suc.hyps(1)[OF dv] by blast
        thus ?thesis using Suc_leD by blast
      qed
    qed
  qed
qed

subsection \<open>Injectivity of build modulo length-(n-w) suffix agreement\<close>

text \<open>build n w is injective on functions up to their values on length-(n-w) suffixes: if two builds are equal,
      the functions agree on all length-(n-w) inputs. From build_correct (reval of build = the function) twice.\<close>

lemma build_inj_on_suffixes:
  assumes "build n w g = build n w g'" and "length s = n - w"
  shows "g s = g' s"
proof -
  have "g s = reval w (build n w g) s" using assms(2) build_correct by simp
  also have "\<dots> = reval w (build n w g') s" using assms(1) by simp
  also have "\<dots> = g' s" using assms(2) build_correct by simp
  finally show ?thesis .
qed

subsection \<open>Descent: a build of a prefix-cofactor is a subtree (surjectivity direction)\<close>

text \<open>One step: when v < n, both child builds are subtrees of build n v f. From build_unfold_lt: build n v f is
      either the (equal) child (elided) or Node v with the two children as subtrees; either way each child \<in> subtrees.\<close>

lemma subtrees_refl: "t \<in> subtrees t" by (cases t) auto

lemma children_in_subtrees:
  assumes "v < n"
  shows "build n (Suc v) (\<lambda>s. f (False # s)) \<in> subtrees (build n v f)
       \<and> build n (Suc v) (\<lambda>s. f (True # s)) \<in> subtrees (build n v f)"
proof (cases "build n (Suc v) (\<lambda>s. f (False # s)) = build n (Suc v) (\<lambda>s. f (True # s))")
  case True
  hence "build n v f = build n (Suc v) (\<lambda>s. f (False # s))"
    using build_unfold_lt[OF assms] by simp
  thus ?thesis using True subtrees_refl by auto
next
  case False
  hence "build n v f = Node v (build n (Suc v) (\<lambda>s. f (False # s))) (build n (Suc v) (\<lambda>s. f (True # s)))"
    using build_unfold_lt[OF assms] by simp
  thus ?thesis using subtrees_refl by auto
qed

lemma child_in_subtrees:
  assumes "v < n"
  shows "build n (Suc v) (\<lambda>s. f (b # s)) \<in> subtrees (build n v f)"
  using children_in_subtrees[OF assms] by (cases b) auto

text \<open>subtrees is transitive: a subtree of a subtree is a subtree.\<close>
lemma subtrees_trans: "t \<in> subtrees u \<Longrightarrow> u \<in> subtrees r \<Longrightarrow> t \<in> subtrees r"
  by (induct r) auto

text \<open>Descending by a prefix p reaches build n (v + length p) of the extended cofactor, as a subtree of build n v f
      -- OR p is empty (the trivial base, in which case build n v f is itself the target). The statement is the
      disjunction "... \<in> subtrees (build n v f) \<or> p = []".\<close>
lemma build_prefix_in_subtrees:
  "v + length p \<le> n
     \<Longrightarrow> build n (v + length p) (\<lambda>s. f (p @ s)) \<in> subtrees (build n v f) \<or> p = []"
proof (induct p arbitrary: v f)
  case Nil show ?case by simp
next
  case (Cons b p)
  have vn: "v < n" using Cons.prems by simp
  have step: "build n (Suc v) (\<lambda>s. f (b # s)) \<in> subtrees (build n v f)"
    by (rule child_in_subtrees[OF vn])
  have "Suc v + length p \<le> n" using Cons.prems by simp
  hence ih: "build n (Suc v + length p) (\<lambda>s. f (b # p @ s)) \<in> subtrees (build n (Suc v) (\<lambda>s. f (b # s))) \<or> p = []"
    using Cons.hyps[of "Suc v" "\<lambda>s. f (b # s)"] by simp
  have eq: "build n (v + length (b # p)) (\<lambda>s. f ((b # p) @ s))
              = build n (Suc v + length p) (\<lambda>s. f (b # p @ s))" by simp
  show ?case
  proof (cases "p = []")
    case True
    hence "build n (v + length (b # p)) (\<lambda>s. f ((b # p) @ s)) = build n (Suc v) (\<lambda>s. f (b # s))"
      by simp
    thus ?thesis using step by simp
  next
    case False
    with ih have "build n (Suc v + length p) (\<lambda>s. f (b # p @ s)) \<in> subtrees (build n (Suc v) (\<lambda>s. f (b # s)))"
      by simp
    hence dsc: "build n (v + length (b # p)) (\<lambda>s. f ((b # p) @ s)) \<in> subtrees (build n (Suc v) (\<lambda>s. f (b # s)))"
      using eq by simp
    have "build n (v + length (b # p)) (\<lambda>s. f ((b # p) @ s)) \<in> subtrees (build n v f)"
      by (rule subtrees_trans[OF dsc step])
    thus ?thesis by simp
  qed
qed

lemma build_ge: "n \<le> v \<Longrightarrow> build n v f = Leaf (f [])"
  by (subst build.simps) simp

text \<open>Framing-independent characterization: every subtree of build n v f is EITHER a Leaf OR a Node whose var k
      satisfies v \<le> k < n and which equals build n k of some FUNCTION g (an arbitrary g, NOT yet a cofactor-family
      member -- that membership is added separately by subtree_is_cofactor_build / node_cofactor_at_var). The point
      here is purely that a Node's var equals its build-level: t = build n k g with the same k as the Node's var.\<close>
lemma node_subtree_is_build:
  "t \<in> subtrees (build n v f)
     \<Longrightarrow> (\<exists>b. t = Leaf b) \<or> (\<exists>k g. v \<le> k \<and> k < n \<and> t = build n k g \<and> (\<exists>lo hi. t = Node k lo hi))"
proof (induct "n - v" arbitrary: v f t)
  case 0
  hence "n \<le> v" by simp
  hence "build n v f = Leaf (f [])" by (rule build_ge)
  with 0 have "t = Leaf (f [])" by simp
  thus ?case by blast
next
  case (Suc d)
  show ?case
  proof (cases "n \<le> v")
    case True
    hence "build n v f = Leaf (f [])" by (rule build_ge)
    with Suc.prems have "t = Leaf (f [])" by simp
    thus ?thesis by blast
  next
    case False
    hence vn: "v < n" by simp
    let ?lo = "build n (Suc v) (\<lambda>s. f (False # s))"
    let ?hi = "build n (Suc v) (\<lambda>s. f (True # s))"
    have bu: "build n v f = (if ?lo = ?hi then ?lo else Node v ?lo ?hi)" by (rule build_unfold_lt[OF vn])
    have dv: "d = n - Suc v" using Suc.hyps(2) False by simp
    show ?thesis
    proof (cases "?lo = ?hi")
      case True
      hence "build n v f = ?lo" using bu by simp
      with Suc.prems have "t \<in> subtrees ?lo" by simp
      from Suc.hyps(1)[OF dv this] show ?thesis
        by (elim disjE exE conjE) (blast intro: Suc_leD)+
    next
      case False
      hence bn: "build n v f = Node v ?lo ?hi" using bu by simp
      with Suc.prems have "t \<in> subtrees (Node v ?lo ?hi)" by simp
      hence "t = Node v ?lo ?hi \<or> t \<in> subtrees ?lo \<or> t \<in> subtrees ?hi" by simp
      thus ?thesis
      proof (elim disjE)
        assume tv: "t = Node v ?lo ?hi"
        have tb: "t = build n v f" using tv bn by simp
        have "v \<le> v \<and> v < n \<and> t = build n v f \<and> (\<exists>lo hi. t = Node v lo hi)"
          using tb tv vn by blast
        thus ?thesis by blast
      next
        assume "t \<in> subtrees ?lo"
        from Suc.hyps(1)[OF dv this] show ?thesis by (elim disjE exE conjE) (blast intro: Suc_leD)+
      next
        assume "t \<in> subtrees ?hi"
        from Suc.hyps(1)[OF dv this] show ?thesis by (elim disjE exE conjE) (blast intro: Suc_leD)+
      qed
    qed
  qed
qed

text \<open>build determinism: functions agreeing on all length-(n-v) suffixes produce equal builds (build only reads
      those values -- the converse of build_correct/build_inj).\<close>
lemma build_cong:
  "(\<And>s. length s = n - v \<Longrightarrow> f s = g s) \<Longrightarrow> build n v f = build n v g"
proof (induct "n - v" arbitrary: v f g)
  case 0
  hence "n \<le> v" by simp
  hence l: "build n v f = Leaf (f [])" and r: "build n v g = Leaf (g [])" by (auto intro: build_ge)
  have "f [] = g []" using "0.prems"[of "[]"] \<open>n \<le> v\<close> by simp
  thus ?case using l r by simp
next
  case (Suc d)
  show ?case
  proof (cases "n \<le> v")
    case True
    hence l: "build n v f = Leaf (f [])" and r: "build n v g = Leaf (g [])" by (auto intro: build_ge)
    have "f [] = g []" using Suc.prems[of "[]"] True by simp
    thus ?thesis using l r by simp
  next
    case False
    hence vn: "v < n" by simp
    have dv: "d = n - Suc v" using Suc.hyps(2) False by simp
    have prem': "\<And>b s. length s = n - Suc v \<Longrightarrow> f (b # s) = g (b # s)"
    proof -
      fix b :: bool and s :: "bool list" assume "length s = n - Suc v"
      hence "length (b # s) = n - v" using vn by simp
      thus "f (b # s) = g (b # s)" using Suc.prems by simp
    qed
    have lo: "build n (Suc v) (\<lambda>s. f (False # s)) = build n (Suc v) (\<lambda>s. g (False # s))"
      by (rule Suc.hyps(1)[OF dv]) (use prem' in simp)
    have hi: "build n (Suc v) (\<lambda>s. f (True # s)) = build n (Suc v) (\<lambda>s. g (True # s))"
      by (rule Suc.hyps(1)[OF dv]) (use prem' in simp)
    show ?thesis using build_unfold_lt[OF vn] lo hi by simp
  qed
qed

text \<open>A build at level v, if a Node, has var \<ge> v (build never produces a variable below its level).\<close>
lemma build_var_ge:
  "build n v g = Node j lo hi \<Longrightarrow> v \<le> j"
proof (induct "n - v" arbitrary: v g j lo hi)
  case 0
  hence "n \<le> v" by simp
  hence "build n v g = Leaf (g [])" by (rule build_ge)
  thus ?case using "0.prems" by simp
next
  case (Suc d)
  show ?case
  proof (cases "n \<le> v")
    case True
    hence "build n v g = Leaf (g [])" by (rule build_ge)
    thus ?thesis using Suc.prems by simp
  next
    case False
    hence vn: "v < n" by simp
    have dv: "d = n - Suc v" using Suc.hyps(2) False by simp
    have bu: "build n v g = (if build n (Suc v) (\<lambda>s. g (False # s)) = build n (Suc v) (\<lambda>s. g (True # s))
                             then build n (Suc v) (\<lambda>s. g (False # s))
                             else Node v (build n (Suc v) (\<lambda>s. g (False # s))) (build n (Suc v) (\<lambda>s. g (True # s))))"
      by (rule build_unfold_lt[OF vn])
    show ?thesis
    proof (cases "build n (Suc v) (\<lambda>s. g (False # s)) = build n (Suc v) (\<lambda>s. g (True # s))")
      case True
      hence "build n (Suc v) (\<lambda>s. g (False # s)) = Node j lo hi" using bu Suc.prems by simp
      hence "Suc v \<le> j" by (rule Suc.hyps(1)[OF dv])
      thus ?thesis by simp
    next
      case False
      hence "build n v g = Node v (build n (Suc v) (\<lambda>s. g (False # s))) (build n (Suc v) (\<lambda>s. g (True # s)))"
        using bu by simp
      hence "j = v" using Suc.prems by simp
      thus ?thesis by simp
    qed
  qed
qed

text \<open>(iii) elision <=> dependence: build n k g is a Node (var k) iff g depends on the next variable, both at
      length-(n-k-1). build_unfold_lt gives Node iff the two sub-builds differ; build_inj_on_suffixes reduces
      sub-build equality to length-(n-Suc k) agreement = length-(n-k-1) suffix agreement.\<close>
lemma build_Node_iff_depends_at:
  assumes "k < n"
  shows "(\<exists>lo hi. build n k g = Node k lo hi) \<longleftrightarrow> depends_on_next_at n k g"
proof -
  let ?lo = "build n (Suc k) (\<lambda>s. g (False # s))"
  let ?hi = "build n (Suc k) (\<lambda>s. g (True # s))"
  have bu: "build n k g = (if ?lo = ?hi then ?lo else Node k ?lo ?hi)" by (rule build_unfold_lt[OF assms])
  have "(?lo \<noteq> ?hi) \<longleftrightarrow> depends_on_next_at n k g"
  proof
    assume "?lo \<noteq> ?hi"
    show "depends_on_next_at n k g"
    proof (rule ccontr)
      assume "\<not> depends_on_next_at n k g"
      hence agree: "\<And>s. length s = n - k - 1 \<Longrightarrow> g (False # s) = g (True # s)"
        by (auto simp: depends_on_next_at_def)
      have "?lo = ?hi"
        by (rule build_cong) (use agree in simp)
      thus False using \<open>?lo \<noteq> ?hi\<close> by simp
    qed
  next
    assume "depends_on_next_at n k g"
    then obtain s where s: "length s = n - k - 1" "g (False # s) \<noteq> g (True # s)"
      by (auto simp: depends_on_next_at_def)
    show "?lo \<noteq> ?hi"
    proof
      assume "?lo = ?hi"
      have "length s = n - Suc k" using s(1) by simp
      hence "g (False # s) = g (True # s)"
        using build_inj_on_suffixes[OF \<open>?lo = ?hi\<close>] by simp
      thus False using s(2) by simp
    qed
  qed
  show ?thesis
  proof (cases "?lo = ?hi")
    case True
    hence bl: "build n k g = ?lo" using bu by simp
    have "\<not> (\<exists>lo hi. build n k g = Node k lo hi)"
    proof
      assume "\<exists>lo hi. build n k g = Node k lo hi"
      then obtain lo hi where "?lo = Node k lo hi" using bl by auto
      hence "Suc k \<le> k" by (rule build_var_ge)
      thus False by simp
    qed
    moreover have "\<not> depends_on_next_at n k g" using \<open>(?lo \<noteq> ?hi) \<longleftrightarrow> depends_on_next_at n k g\<close> True by simp
    ultimately show ?thesis by blast
  next
    case False
    hence "build n k g = Node k ?lo ?hi" using bu by simp
    moreover have "depends_on_next_at n k g" using \<open>(?lo \<noteq> ?hi) \<longleftrightarrow> depends_on_next_at n k g\<close> False by simp
    ultimately show ?thesis by blast
  qed
qed

lemma cofactor_extension:
  assumes "g \<in> cofactor_family wire n v"
  shows "(\<lambda>s. g (b # s)) \<in> cofactor_family wire n (Suc v)"
proof -
  from assms obtain p where p: "length p = v" and g: "g = wire_cofactor wire v p"
    by (auto simp: cofactor_family_def)
  have "(\<lambda>s. g (b # s)) = wire_cofactor wire (Suc v) (p @ [b])" by (simp add: g wire_cofactor_def)
  moreover have "length (p @ [b]) = Suc v" using p by simp
  ultimately show ?thesis by (auto simp: cofactor_family_def)
qed

text \<open>Strengthened subtree characterization WITH cofactor-family membership (Bocher's inclusion route -- membership,
      not prefix tracking). Every subtree of build n v g (g a level-v cofactor) is build n w g' for a level-w cofactor g'.\<close>
lemma subtree_is_cofactor_build:
  "t \<in> subtrees (build n v g) \<Longrightarrow> g \<in> cofactor_family wire n v
     \<Longrightarrow> \<exists>w g'. v \<le> w \<and> t = build n w g' \<and> g' \<in> cofactor_family wire n w"
proof (induct "n - v" arbitrary: v g t)
  case 0
  hence "n \<le> v" by simp
  hence "build n v g = Leaf (g [])" by (rule build_ge)
  with 0 have "t = build n v g" by simp
  thus ?case using 0(3) le_refl by blast
next
  case (Suc d)
  show ?case
  proof (cases "n \<le> v")
    case True
    hence "build n v g = Leaf (g [])" by (rule build_ge)
    with Suc.prems have "t = build n v g" by simp
    thus ?thesis using Suc.prems(2) le_refl by blast
  next
    case False
    hence vn: "v < n" by simp
    have dv: "d = n - Suc v" using Suc.hyps(2) False by simp
    have bu: "build n v g = (if build n (Suc v) (\<lambda>s. g (False # s)) = build n (Suc v) (\<lambda>s. g (True # s))
                             then build n (Suc v) (\<lambda>s. g (False # s))
                             else Node v (build n (Suc v) (\<lambda>s. g (False # s))) (build n (Suc v) (\<lambda>s. g (True # s))))"
      by (rule build_unfold_lt[OF vn])
    have extF: "(\<lambda>s. g (False # s)) \<in> cofactor_family wire n (Suc v)"
      using cofactor_extension[OF Suc.prems(2)] .
    have extT: "(\<lambda>s. g (True # s)) \<in> cofactor_family wire n (Suc v)"
      using cofactor_extension[OF Suc.prems(2)] .
    show ?thesis
    proof (cases "build n (Suc v) (\<lambda>s. g (False # s)) = build n (Suc v) (\<lambda>s. g (True # s))")
      case True
      hence "build n v g = build n (Suc v) (\<lambda>s. g (False # s))" using bu by simp
      with Suc.prems(1) have "t \<in> subtrees (build n (Suc v) (\<lambda>s. g (False # s)))" by simp
      from Suc.hyps(1)[OF dv this extF] show ?thesis by (elim exE conjE) (blast intro: Suc_leD)
    next
      case False
      hence bn: "build n v g = Node v (build n (Suc v) (\<lambda>s. g (False # s))) (build n (Suc v) (\<lambda>s. g (True # s)))"
        using bu by simp
      with Suc.prems(1) have "t \<in> subtrees (Node v (build n (Suc v) (\<lambda>s. g (False # s))) (build n (Suc v) (\<lambda>s. g (True # s))))"
        by simp
      hence "t = build n v g \<or> t \<in> subtrees (build n (Suc v) (\<lambda>s. g (False # s)))
                            \<or> t \<in> subtrees (build n (Suc v) (\<lambda>s. g (True # s)))"
        using bn by auto
      thus ?thesis
      proof (elim disjE)
        assume "t = build n v g"
        thus ?thesis using Suc.prems(2) vn le_refl by blast
      next
        assume "t \<in> subtrees (build n (Suc v) (\<lambda>s. g (False # s)))"
        from Suc.hyps(1)[OF dv this extF] show ?thesis by (elim exE conjE) (blast intro: Suc_leD)
      next
        assume "t \<in> subtrees (build n (Suc v) (\<lambda>s. g (True # s)))"
        from Suc.hyps(1)[OF dv this extT] show ?thesis by (elim exE conjE) (blast intro: Suc_leD)
      qed
    qed
  qed
qed

text \<open>Node subtree at var j = build n j of a cut-j cofactor (conclusion sharpened to the VAR level, not the loose
      recursion depth). This is the inclusion bridge: a level-k Node's cofactor is in cofactor_family at level k.\<close>
lemma node_cofactor_at_var:
  "t \<in> subtrees (build n v g) \<Longrightarrow> g \<in> cofactor_family wire n v \<Longrightarrow> t = Node j lo hi
     \<Longrightarrow> \<exists>g'. t = build n j g' \<and> g' \<in> cofactor_family wire n j"
proof (induct "n - v" arbitrary: v g t j lo hi)
  case 0
  hence "n \<le> v" by simp
  hence "build n v g = Leaf (g [])" by (rule build_ge)
  with 0 have "t = Leaf (g [])" by simp
  thus ?case using 0(4) by simp
next
  case (Suc d)
  show ?case
  proof (cases "n \<le> v")
    case True
    hence "build n v g = Leaf (g [])" by (rule build_ge)
    with Suc.prems(1) have "t = Leaf (g [])" by simp
    thus ?thesis using Suc.prems(3) by simp
  next
    case False
    hence vn: "v < n" by simp
    have dv: "d = n - Suc v" using Suc.hyps(2) False by simp
    let ?lo = "build n (Suc v) (\<lambda>s. g (False # s))"
    let ?hi = "build n (Suc v) (\<lambda>s. g (True # s))"
    have bu: "build n v g = (if ?lo = ?hi then ?lo else Node v ?lo ?hi)" by (rule build_unfold_lt[OF vn])
    have extF: "(\<lambda>s. g (False # s)) \<in> cofactor_family wire n (Suc v)" using cofactor_extension[OF Suc.prems(2)] .
    have extT: "(\<lambda>s. g (True # s)) \<in> cofactor_family wire n (Suc v)" using cofactor_extension[OF Suc.prems(2)] .
    show ?thesis
    proof (cases "?lo = ?hi")
      case True
      hence "build n v g = ?lo" using bu by simp
      with Suc.prems(1) have "t \<in> subtrees ?lo" by simp
      from Suc.hyps(1)[OF dv this extF Suc.prems(3)] show ?thesis .
    next
      case False
      hence bn: "build n v g = Node v ?lo ?hi" using bu by simp
      with Suc.prems(1) have "t \<in> subtrees (Node v ?lo ?hi)" by simp
      hence "t = Node v ?lo ?hi \<or> t \<in> subtrees ?lo \<or> t \<in> subtrees ?hi" by simp
      thus ?thesis
      proof (elim disjE)
        assume "t = Node v ?lo ?hi"
        hence "j = v" using Suc.prems(3) by simp
        moreover have "t = build n v g" using \<open>t = Node v ?lo ?hi\<close> bn by simp
        ultimately show ?thesis using Suc.prems(2) by blast
      next
        assume "t \<in> subtrees ?lo"
        from Suc.hyps(1)[OF dv this extF Suc.prems(3)] show ?thesis .
      next
        assume "t \<in> subtrees ?hi"
        from Suc.hyps(1)[OF dv this extT Suc.prems(3)] show ?thesis .
      qed
    qed
  qed
qed

subsection \<open>T3: level-k node count = dependent-cofactor count (for length-guarded wires)\<close>

definition wire_guard :: "(bool list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool" where
  "wire_guard wire n = (\<forall>x. length x \<noteq> n \<longrightarrow> \<not> wire x)"

lemma wire_of_guarded: "wire_guard (wire_of F n i) n"
  by (simp add: wire_guard_def wire_of_def)

lemma inj_on_build_dependent:
  assumes "k \<le> n" and "wire_guard wire n"
  shows "inj_on (build n k) (dependent_cofactor_family wire n k)"
proof (rule inj_onI)
  fix c c' assume c: "c \<in> dependent_cofactor_family wire n k" and c': "c' \<in> dependent_cofactor_family wire n k"
    and eq: "build n k c = build n k c'"
  from c c' obtain p p' where p: "length p = k" "c = wire_cofactor wire k p"
    and p': "length p' = k" "c' = wire_cofactor wire k p'"
    by (auto simp: dependent_cofactor_family_def cofactor_family_def)
  have onlen: "\<And>s. length s = n - k \<Longrightarrow> c s = c' s" using build_inj_on_suffixes[OF eq] by simp
  show "c = c'"
  proof (rule ext)
    fix s show "c s = c' s"
    proof (cases "length s = n - k")
      case True thus ?thesis using onlen by simp
    next
      case False
      have "length (p @ s) \<noteq> n" using p(1) False assms(1) by auto
      hence cF: "c s = False" using p(2) assms(2) by (simp add: wire_guard_def wire_cofactor_def)
      have "length (p' @ s) \<noteq> n" using p'(1) False assms(1) by auto
      hence "c' s = False" using p'(2) assms(2) by (simp add: wire_guard_def wire_cofactor_def)
      thus ?thesis using cF by simp
    qed
  qed
qed

lemma level_nodes_eq_build_dependent:
  assumes "k < n"
  shows "level_nodes (build n 0 wire) k = build n k ` (dependent_cofactor_family wire n k)"
proof (rule set_eqI, rule iffI)
  fix t assume "t \<in> level_nodes (build n 0 wire) k"
  hence tsub: "t \<in> subtrees (build n 0 wire)" and "\<exists>lo hi. t = Node k lo hi" by (auto simp: level_nodes_def)
  then obtain lo hi where tN: "t = Node k lo hi" by blast
  have wfam: "wire \<in> cofactor_family wire n 0" by (auto simp: cofactor_family_def wire_cofactor_def)
  from node_cofactor_at_var[OF tsub wfam tN]
  obtain g' where tbk: "t = build n k g'" and gfamk: "g' \<in> cofactor_family wire n k" by blast
  have "build n k g' = Node k lo hi" using tbk tN by simp
  hence "\<exists>lo hi. build n k g' = Node k lo hi" by blast
  hence "depends_on_next_at n k g'" using build_Node_iff_depends_at[OF assms] by blast
  hence "g' \<in> dependent_cofactor_family wire n k" using gfamk by (simp add: dependent_cofactor_family_def)
  thus "t \<in> build n k ` (dependent_cofactor_family wire n k)" using tbk by blast
next
  fix t assume "t \<in> build n k ` (dependent_cofactor_family wire n k)"
  then obtain c where c: "c \<in> dependent_cofactor_family wire n k" and tc: "t = build n k c" by blast
  from c have cfam: "c \<in> cofactor_family wire n k" and cdep: "depends_on_next_at n k c"
    by (auto simp: dependent_cofactor_family_def)
  from cfam obtain p where p: "length p = k" and ceq: "c = wire_cofactor wire k p" by (auto simp: cofactor_family_def)
  have "c = (\<lambda>s. wire (p @ s))" using ceq by (simp add: wire_cofactor_def)
  hence tc': "t = build n (0 + length p) (\<lambda>s. wire (p @ s))" using tc p by simp
  have "build n (0 + length p) (\<lambda>s. wire (p @ s)) \<in> subtrees (build n 0 wire) \<or> p = []"
    using build_prefix_in_subtrees[of 0 p n wire] assms p by simp
  moreover have "t \<in> subtrees (build n 0 wire)" if "p = []" using tc' that by (simp add: subtrees_refl)
  ultimately have tsub: "t \<in> subtrees (build n 0 wire)" using tc' by auto
  have "\<exists>lo hi. build n k c = Node k lo hi" using build_Node_iff_depends_at[OF assms] cdep by blast
  hence "\<exists>lo hi. t = Node k lo hi" using tc by simp
  thus "t \<in> level_nodes (build n 0 wire) k" using tsub by (simp add: level_nodes_def)
qed

theorem level_node_count_eq_dependent:
  assumes "k < n" and "wire_guard wire n"
  shows "card (level_nodes (build n 0 wire) k) = card (dependent_cofactor_family wire n k)"
proof -
  have "card (level_nodes (build n 0 wire) k) = card (build n k ` (dependent_cofactor_family wire n k))"
    using level_nodes_eq_build_dependent[OF assms(1)] by simp
  also have "\<dots> = card (dependent_cofactor_family wire n k)"
    using inj_on_build_dependent[OF less_imp_le[OF assms(1)] assms(2)] by (rule card_image)
  finally show ?thesis .
qed

subsection \<open>T4: total proper-subtree count = code_wire_cost (the ROBDD node count is the code-faithful cost)\<close>

text \<open>T4. FOR A LENGTH-GUARDED WIRE (wire_guard wire n -- the wire is False on all wrong-length inputs; wire_of
      satisfies this by construction), the number of proper (non-Leaf) subtrees of the canonical ROBDD build n 0 wire
      equals code_wire_cost wire n -- the code-faithful per-wire cost. The guard is REQUIRED: without it, cofactor_family
      counts full-function-distinct cofactors that build merges (the total-function fallacy), so the equality fails.
      Via the level partition (Bocher's proper_subtrees_eq_union_levels) + T3 (level_node_count_eq_dependent) per level.\<close>
theorem proper_subtree_count_eq_code_wire_cost:
  assumes "wire_guard wire n"
  shows "card {s \<in> subtrees (build n 0 wire). \<not>(\<exists>b. s = Leaf b)} = code_wire_cost wire n"
proof -
  have wf: "wf_robdd n 0 (build n 0 wire)" by (rule build_wf)
  have "card {s \<in> subtrees (build n 0 wire). \<not>(\<exists>b. s = Leaf b)}
          = card (\<Union>k<n. level_nodes (build n 0 wire) k)"
    using proper_subtrees_eq_union_levels[OF wf] by simp
  also have "\<dots> = (\<Sum>k<n. card (level_nodes (build n 0 wire) k))"
    by (rule card_UN_disjoint) (auto simp: level_nodes_finite level_nodes_disjoint)
  also have "\<dots> = (\<Sum>k<n. card (dependent_cofactor_family wire n k))"
    by (rule sum.cong) (auto simp: level_node_count_eq_dependent[OF _ assms])
  also have "\<dots> = code_wire_cost wire n"
    by (simp add: code_wire_cost_def code_level_nodes_def)
  finally show ?thesis .
qed

subsection \<open>THE CAPSTONE: the actual network's total ROBDD reachable-node-count is polynomial\<close>

text \<open>[prose: RUNTIME-FAITHFULNESS-PROOF.md \<section>5 (THE CAPSTONE)]
      Composing the datatype canonicity (proper_subtree_count_eq_code_wire_cost, per wire) with the code-faithful
      network bound (code_verifier_cost_network_poly): for the actual divisibility-chain-through-2 network, the SUM over
      its wires of the reduced ROBDD reachable-node-count is \<le> card wires * n^3. Machine-checked, end to end, with the
      cost model PROVED (not measured) to equal the datatype node count. The sole non-theorem residue is the 12-line
      Python mk() inspection (Layer 2) + the executable bridge test (Layer 3).\<close>
theorem network_robdd_node_count_poly:
  fixes gs pre :: "nat list" and n :: nat
  assumes chain: "div_chain gs" and shape: "gs = pre @ [2, 1]"
  shows "(\<Sum>wire \<in> (\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}.
            card {t \<in> subtrees (build n 0 wire). \<not>(\<exists>b. t = Leaf b)})
          \<le> card ((\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}) * n * (n * n)"
proof -
  let ?W = "(\<lambda>i. wire_of (net_run gs n) n i) ` {..<n}"
  \<comment> \<open>every wire in the set is a wire_of, hence length-guarded\<close>
  have guard: "\<And>wire. wire \<in> ?W \<Longrightarrow> wire_guard wire n"
    by (auto simp: wire_of_guarded)
  \<comment> \<open>per wire, the ROBDD proper-subtree count IS code_wire_cost (datatype canonicity, T4)\<close>
  have "(\<Sum>wire \<in> ?W. card {t \<in> subtrees (build n 0 wire). \<not>(\<exists>b. t = Leaf b)})
          = (\<Sum>wire \<in> ?W. code_wire_cost wire n)"
  proof (rule sum.cong[OF refl])
    fix wire assume "wire \<in> ?W"
    thus "card {t \<in> subtrees (build n 0 wire). \<not>(\<exists>b. t = Leaf b)} = code_wire_cost wire n"
      by (rule proper_subtree_count_eq_code_wire_cost[OF guard])
  qed
  also have "\<dots> = code_verifier_cost ?W n" by (simp add: code_verifier_cost_def)
  also have "\<dots> \<le> card ?W * n * (n * n)"
    by (rule code_verifier_cost_network_poly[OF chain shape])
  finally show ?thesis .
qed


end
