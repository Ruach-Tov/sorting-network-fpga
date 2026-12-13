theory Gap_Network
  imports Verifier_Runtime Chain_Lemmas
begin

text \<open>L2b: divisibility-chain gap networks — the membership derivation,
      CLOSED END TO END (Bocher + Iyun, conv 125, Aug 29-30 2026;
      commits a02bffa1e..a97e343ab, doubly witnessed).

      The network is a PHASE LIST: gaps with adjacent divisibility,
      ending at 1 (div_chain). Each phase g runs insertion passes along
      every residue class mod g (class_pass / phase_schedule / phase_run;
      net_run folds the phases).

      THE ARCHITECTURE (falsehoods designed out): the whole-chain
      count_res-preservation at modulus 2 is FALSE (the final gap-1
      phase mixes mod-2 classes), so the capstone cuts at the gap-2
      completion — for chains-through-2, gs = pre @ [2,1] — where all
      prefix gaps are even (hence preserve count_res 2) and the final
      prefix phase (gap 2) sorts the mod-2 classes for EVERY input
      (phase_run_sorts_uncond, universal over inputs). The upgrade
      (sorted classes + preserved class popcounts => within-run-
      symmetric on ALL prefixes, via the wire_of length guard, which is
      also the cost-model-faithful form) gives symmetry at the cut, and
      the trailing gap-1 phase threads SYMMETRY (not count_res) via the
      state-level L2a closure (cas1 = AND/OR of symmetric wires).

      MAIN RESULTS: phase_run_sorts_uncond (per-phase sorting, from
      single_pass_insert_holds — the 18-lemma run-characterization
      proof of the bubbling pass) and network_within_run_symmetric_final:
      for div_chain gs = pre @ [2,1], EVERY wire of net_run gs n is
      within_run_symmetric (wire_of ...) k 2, UNCONDITIONALLY — which
      composes with verifier_cost_within_run_poly (Verifier_Runtime)
      to give the polynomial ROBDD-verifier cost for the actual
      network. Class boundary is honest: divisibility alone does NOT
      suffice (6,3,1's butlast ends at 3; n=10's 5,2,1 measurably
      violates the grid bound) — the pre @ [2,1] shape is required.\<close>

subsection \<open>The network class\<close>

definition div_chain :: "nat list \<Rightarrow> bool" where
  "div_chain gs = (gs \<noteq> [] \<and> last gs = 1 \<and> (\<forall>g \<in> set gs. g > 0) \<and>
                   (\<forall>i < length gs - 1. gs ! Suc i dvd gs ! i))"

text \<open>One insertion pass along residue class r mod g on n wires:
      comparators (j - g, j) for j = g+r, 2g+r, ... < n, repeated as in
      insertion sort. For the boolean/0-1 analysis the pass order within
      a class is the standard insertion schedule; we expose it as a
      list-of-comparators function whose SEMANTICS (sorts the class) is
      what the upgrade lemma consumes -- the schedule itself is opaque
      to the induction.\<close>

definition class_positions :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "class_positions n g r = filter (\<lambda>i. i mod g = r) [0..<n]"

text \<open>Phase semantics contract (to be discharged per-schedule): after
      phase g, for every residue r < g, the wire values at
      class_positions n g r are sorted. This is per-class insertion-sort
      correctness -- the Zero_One_Principle-style obligation.\<close>

definition phase_sorts_classes :: "(bool list \<Rightarrow> bool list) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "phase_sorts_classes F n g =
     (\<forall>x r. length x = n \<longrightarrow> r < g \<longrightarrow> sorted (map (\<lambda>i. F x ! i) (class_positions n g r)))"

subsection \<open>Connecting lemmas\<close>

lemma count_res_eq_class_count:
  "count_res g r xs = count_true (map (\<lambda>i. xs ! i) (class_positions (length xs) g r))"
proof -
  have dst: "distinct (class_positions (length xs) g r)"
    unfolding class_positions_def by simp
  have set_eq: "set (class_positions (length xs) g r) = {i. i < length xs \<and> i mod g = r}"
    unfolding class_positions_def by auto
  have dstf: "distinct (filter (\<lambda>i. xs ! i) (class_positions (length xs) g r))"
    using dst by simp
  have "count_true (map (\<lambda>i. xs ! i) (class_positions (length xs) g r))
        = length (filter (\<lambda>i. xs ! i) (class_positions (length xs) g r))"
    unfolding count_true_def by (simp add: filter_map o_def)
  also have "\<dots> = card (set (filter (\<lambda>i. xs ! i) (class_positions (length xs) g r)))"
    using distinct_card[OF dstf] by simp
  also have "set (filter (\<lambda>i. xs ! i) (class_positions (length xs) g r))
             = {i. i < length xs \<and> i mod g = r \<and> xs ! i}"
    using set_eq by auto
  finally show ?thesis unfolding count_res_def by simp
qed

lemma list_eq_of_class_subseqs:
  assumes len: "length xs = length ys"
      and g0: "g > 0"
      and cls: "\<And>r. r < g \<Longrightarrow>
                 map (\<lambda>i. xs ! i) (class_positions (length xs) g r)
               = map (\<lambda>i. ys ! i) (class_positions (length ys) g r)"
  shows "xs = ys"
proof (rule nth_equalityI)
  show "length xs = length ys" by (rule len)
next
  fix i assume i: "i < length xs"
  let ?r = "i mod g"
  have r: "?r < g" using g0 by simp
  have iin: "i \<in> set (class_positions (length xs) g ?r)"
    unfolding class_positions_def using i by simp
  obtain idx where idx: "idx < length (class_positions (length xs) g ?r)"
               and at: "class_positions (length xs) g ?r ! idx = i"
    using iin by (meson in_set_conv_nth)
  have lens: "class_positions (length xs) g ?r = class_positions (length ys) g ?r"
    using len by (simp add: class_positions_def)
  have "map (\<lambda>j. xs ! j) (class_positions (length xs) g ?r) ! idx
      = map (\<lambda>j. ys ! j) (class_positions (length ys) g ?r) ! idx"
    using cls[OF r] by simp
  moreover have "map (\<lambda>j. xs ! j) (class_positions (length xs) g ?r) ! idx = xs ! i"
    using idx at by simp
  moreover have "map (\<lambda>j. ys ! j) (class_positions (length ys) g ?r) ! idx = ys ! i"
    using idx at lens by simp
  ultimately show "xs ! i = ys ! i" by simp
qed

subsection \<open>The upgrade\<close>

definition preserves_class_popcount :: "(bool list \<Rightarrow> bool list) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "preserves_class_popcount F n g =
     (\<forall>x r. r < g \<longrightarrow> length x = n \<longrightarrow>
        length (F x) = n \<and> count_res g r (F x) = count_res g r x)"

text \<open>Iyun's piece (a-mechanical): preserves_class_popcount for a state map that acts as a fold of within-class
      comparators. If, for every length-n input x and every residue r, F x is obtained by folding a comparator
      step over a list of comparators all of whose endpoints lie in class r (and each such step preserves
      count_res g r), then F preserves every class popcount. This wraps count_res_fold_preserved (generic over the
      step) into the preserves_class_popcount predicate -- the step is instantiated to cas1 when the concrete
      schedule is wired (Bocher's (3b)). Generic over the schedule shape: works for any pass whose comparators are
      within-class, which every gap-g pass is (comparators (j-g, j) share residue mod g).\<close>

lemma preserves_class_popcount_of_within_class_fold:
  fixes F :: "bool list \<Rightarrow> bool list"
    and passes :: "bool list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list"
    and step :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list"
  assumes rep: "\<And>x r. length x = n \<Longrightarrow> r < g
                  \<Longrightarrow> F x = fold (\<lambda>(a,b). step a b) (passes x r) x"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and wc: "\<And>x r a b. length x = n \<Longrightarrow> r < g \<Longrightarrow> (a,b) \<in> set (passes x r)
                  \<Longrightarrow> a mod g = r \<and> b mod g = r"
      and sp: "\<And>x r a b q. length x = n \<Longrightarrow> r < g \<Longrightarrow> (a,b) \<in> set (passes x r)
                  \<Longrightarrow> count_res g r (step a b q) = count_res g r q"
  shows "preserves_class_popcount F n g"
  unfolding preserves_class_popcount_def
proof (intro allI impI)
  fix x :: "bool list" and r assume r: "r < g" and lx: "length x = n"
  have "count_res g r (F x) = count_res g r (fold (\<lambda>(a,b). step a b) (passes x r) x)"
    using rep[OF lx r] by simp
  also have "\<dots> = count_res g r x"
  proof (rule count_res_fold_preserved)
    show "\<forall>(a,b)\<in>set (passes x r). a mod g = r \<and> b mod g = r
            \<and> (\<forall>q. count_res g r (step a b q) = count_res g r q)"
      using wc[OF lx r] sp[OF lx r] by auto
  qed
  finally have "count_res g r (F x) = count_res g r x" .
  thus "length (F x) = n \<and> count_res g r (F x) = count_res g r x"
    using Flen[OF lx] by simp
qed

text \<open>The network wire as a TOTAL length-guarded function: on wrong-length
      inputs False on both sides, so the function-equality form of
      within_run_symmetric is achievable globally.\<close>

definition wire_of :: "(bool list \<Rightarrow> bool list) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool list \<Rightarrow> bool)" where
  "wire_of F n i = (\<lambda>x. length x = n \<and> F x ! i)"

lemma upgrade_sorted_to_symmetric:
  assumes sorts: "phase_sorts_classes F n g"
      and pres:  "preserves_class_popcount F n g"
      and g0:    "g > 0"
      and len:   "k \<le> n"
  shows "within_run_symmetric (wire_of F n i) k g"
  unfolding within_run_symmetric_def
proof (intro allI impI)
  fix p p' :: "bool list"
  assume lp: "length p = k" and lp': "length p' = k"
     and rc: "\<forall>r < g. count_res g r p = count_res g r p'"
  show "(\<lambda>w. wire_of F n i (p @ w)) = (\<lambda>w. wire_of F n i (p' @ w))"
  proof (rule ext)
    fix w :: "bool list"
    show "wire_of F n i (p @ w) = wire_of F n i (p' @ w)"
    proof (cases "length w = n - k")
      case False
      hence "length (p @ w) \<noteq> n \<and> length (p' @ w) \<noteq> n" using lp lp' len by auto
      thus ?thesis unfolding wire_of_def by auto
    next
      case True
      have lx: "length (p @ w) = n" using lp True len by simp
      have lx': "length (p' @ w) = n" using lp' True len by simp
      have full_eq: "\<And>r. r < g \<Longrightarrow> count_res g r (p @ w) = count_res g r (p' @ w)"
      proof -
        fix r assume r: "r < g"
        have lpp: "length p = length p'" using lp lp' by simp
        have crp: "count_res g r p = count_res g r p'" using rc r by blast
        show "count_res g r (p @ w) = count_res g r (p' @ w)"
          by (rule count_res_append_eq[OF lpp crp])
      qed
      have out_eq: "\<And>r. r < g \<Longrightarrow> count_res g r (F (p @ w)) = count_res g r (F (p' @ w))"
      proof -
        fix r assume r: "r < g"
        have "count_res g r (F (p @ w)) = count_res g r (p @ w)"
          using pres r lx unfolding preserves_class_popcount_def by blast
        also have "\<dots> = count_res g r (p' @ w)" by (rule full_eq[OF r])
        also have "\<dots> = count_res g r (F (p' @ w))"
          using pres r lx' unfolding preserves_class_popcount_def by metis
        finally show "count_res g r (F (p @ w)) = count_res g r (F (p' @ w))" .
      qed
      have lF: "length (F (p @ w)) = n"
        using pres g0 lx unfolding preserves_class_popcount_def by blast
      have lF': "length (F (p' @ w)) = n"
        using pres g0 lx' unfolding preserves_class_popcount_def by blast
      have cls_eq: "\<And>r. r < g \<Longrightarrow>
          map (\<lambda>j. F (p @ w) ! j) (class_positions n g r)
        = map (\<lambda>j. F (p' @ w) ! j) (class_positions n g r)"
      proof -
        fix r assume r: "r < g"
        let ?A = "map (\<lambda>j. F (p @ w) ! j) (class_positions n g r)"
        let ?B = "map (\<lambda>j. F (p' @ w) ! j) (class_positions n g r)"
        have sA: "sorted ?A" using sorts r lx unfolding phase_sorts_classes_def by blast
        have sB: "sorted ?B" using sorts r lx' unfolding phase_sorts_classes_def by blast
        have lAB: "length ?A = length ?B" by simp
        have cA: "count_true ?A = count_res g r (F (p @ w))"
          using count_res_eq_class_count[of g r "F (p @ w)"] lF by simp
        have cB: "count_true ?B = count_res g r (F (p' @ w))"
          using count_res_eq_class_count[of g r "F (p' @ w)"] lF' by simp
        have cAB: "count_true ?A = count_true ?B" using cA cB out_eq[OF r] by simp
        show "?A = ?B" by (rule sorted_bool_eq_of_count[OF sA sB lAB cAB])
      qed
      have st_eq: "F (p @ w) = F (p' @ w)"
      proof (rule list_eq_of_class_subseqs[OF _ g0])
        show "length (F (p @ w)) = length (F (p' @ w))" using lF lF' by simp
      next
        fix r assume "r < g"
        thus "map (\<lambda>j. F (p @ w) ! j) (class_positions (length (F (p @ w))) g r)
            = map (\<lambda>j. F (p' @ w) ! j) (class_positions (length (F (p' @ w))) g r)"
          using cls_eq lF lF' by simp
      qed
      show ?thesis unfolding wire_of_def using st_eq lx lx' by simp
    qed
  qed
qed


subsection \<open>(3b) Schedule definitions (Bocher)\<close>

definition cas1 :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list" where
  "cas1 a b x = x[a := x!a \<and> x!b, b := x!a \<or> x!b]"

lemma cas1_length [simp]: "length (cas1 a b x) = length x"
  unfolding cas1_def by simp

definition ins_sched_idx :: "nat \<Rightarrow> (nat \<times> nat) list" where
  "ins_sched_idx m = concat (map (\<lambda>i. map (\<lambda>j. (j, Suc j)) (rev [0..<Suc i])) [0..<m])"

definition class_pass :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "class_pass n g r =
     map (\<lambda>(a,b). (class_positions n g r ! a, class_positions n g r ! b))
         (ins_sched_idx (length (class_positions n g r) - 1))"

definition phase_schedule :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "phase_schedule g n = concat (map (\<lambda>r. class_pass n g r) [0..<g])"

definition run_pass :: "(nat \<times> nat) list \<Rightarrow> bool list \<Rightarrow> bool list" where
  "run_pass cs x = foldl (\<lambda>s (a,b). cas1 a b s) x cs"

definition phase_run :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list" where
  "phase_run g n = run_pass (phase_schedule g n)"


subsection \<open>(3b) step 2: phase_run preserves every class popcount (Bocher, on Iyun's pieces)\<close>

text \<open>Interface note: Iyun's preserves_class_popcount_of_within_class_fold
      wants a per-class fold; phase_run is ONE fold over ALL classes'
      comparators. The right primitive is: a comparator whose endpoints
      SHARE a residue class (any class) preserves count_res for EVERY
      residue -- same-class counts by count_res_update_preserved, other
      classes untouched. Folding gives the whole-schedule version.\<close>

lemma cas1_nth_a: "a < length x \<Longrightarrow> b < length x \<Longrightarrow> a \<noteq> b \<Longrightarrow> cas1 a b x ! a = (x!a \<and> x!b)"
  by (simp add: cas1_def nth_list_update)
lemma cas1_nth_b: "a < length x \<Longrightarrow> b < length x \<Longrightarrow> a \<noteq> b \<Longrightarrow> cas1 a b x ! b = (x!a \<or> x!b)"
  by (simp add: cas1_def nth_list_update)
lemma cas1_nth_other: "i \<noteq> a \<Longrightarrow> i \<noteq> b \<Longrightarrow> cas1 a b x ! i = x ! i"
  unfolding cas1_def by simp

lemma cas1_preserves_count_res:
  assumes ab: "a < length x" "b < length x" "a \<noteq> b"
      and same: "a mod g = b mod g"
  shows "count_res g r' (cas1 a b x) = count_res g r' x"
proof (cases "r' = a mod g")
  case True
  have pair: "(if cas1 a b x ! a then 1 else (0::nat)) + (if cas1 a b x ! b then 1 else 0)
            = (if x ! a then 1 else 0) + (if x ! b then 1 else 0)"
    using ab unfolding cas1_def by (cases "x ! a"; cases "x ! b") auto
  have offab: "\<And>i. i \<noteq> a \<Longrightarrow> i \<noteq> b \<Longrightarrow> cas1 a b x ! i = x ! i"
    by (rule cas1_nth_other)
  show ?thesis
    using count_res_update_preserved[of a x b g r'] ab same True pair offab
    unfolding cas1_def by (metis cas1_def cas1_length)
next
  case False
  have lenc: "length (cas1 a b x) = length x" by simp
  have "\<And>i. i mod g = r' \<Longrightarrow> i \<noteq> a \<and> i \<noteq> b" using False same by auto
  hence "{i. i < length (cas1 a b x) \<and> i mod g = r' \<and> cas1 a b x ! i}
       = {i. i < length x \<and> i mod g = r' \<and> x ! i}"
    using lenc cas1_nth_other by (intro set_eqI) auto
  thus ?thesis unfolding count_res_def by simp
qed


lemma run_pass_eq_fold: "run_pass cs x = fold (\<lambda>(a,b) s. cas1 a b s) cs x"
proof -
  have "foldl (\<lambda>s (a,b). cas1 a b s) x cs = fold (\<lambda>(a,b) s. cas1 a b s) cs x"
    by (induct cs arbitrary: x) (auto split: prod.split)
  thus ?thesis unfolding run_pass_def by simp
qed

lemma run_pass_length: "length (run_pass cs x) = length x"
  unfolding run_pass_def by (induct cs arbitrary: x) (auto split: prod.split)

lemma class_positions_mod:
  "i \<in> set (class_positions n g r) \<Longrightarrow> i mod g = r \<and> i < n"
  unfolding class_positions_def by auto

text \<open>A within-class-r pass (all comparators in class r, endpoints in range) preserves count_res g r' for EVERY r':
      class r by cas1_preserves_count_res per comparator; other classes untouched (cas1 changes only within-class-r
      positions). Folded over the pass.\<close>

lemma cas1_preserves_other_class:
  assumes "a mod g = r" "b mod g = r" "r' \<noteq> r"
  shows "count_res g r' (cas1 a b x) = count_res g r' x"
proof -
  have lc: "length (cas1 a b x) = length x" by (rule cas1_length)
  have "{i. i < length (cas1 a b x) \<and> i mod g = r' \<and> cas1 a b x ! i}
          = {i. i < length x \<and> i mod g = r' \<and> x ! i}"
  proof (rule set_eqI)
    fix i
    have "i mod g = r' \<longrightarrow> i \<noteq> a \<and> i \<noteq> b" using assms by auto
    hence "cas1 a b x ! i = x ! i \<or> i mod g \<noteq> r'" by (auto simp: cas1_nth_other)
    thus "(i \<in> {i. i < length (cas1 a b x) \<and> i mod g = r' \<and> cas1 a b x ! i})
            = (i \<in> {i. i < length x \<and> i mod g = r' \<and> x ! i})" using lc by auto
  qed
  thus ?thesis unfolding count_res_def by simp
qed

lemma run_pass_pres_count:
  assumes "\<forall>(a,b)\<in>set cs. a mod g = r \<and> b mod g = r \<and> a < length x \<and> b < length x"
  shows "count_res g r' (run_pass cs x) = count_res g r' x"
  using assms unfolding run_pass_def
proof (induct cs arbitrary: x)
  case Nil show ?case by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a, b)" by (cases c)
  have hd: "a mod g = r" "b mod g = r" "a < length x" "b < length x"
    using Cons.prems c by auto
  have anb: "a \<noteq> b \<or> a = b" by auto
  have step: "count_res g r' (cas1 a b x) = count_res g r' x"
  proof (cases "r' = r")
    case True
    show ?thesis
    proof (cases "a = b")
      case True thus ?thesis by (simp add: cas1_def)
    next
      case False
      show ?thesis using hd False \<open>r' = r\<close> by (metis cas1_preserves_count_res)
    qed
  next
    case False
    thus ?thesis using hd by (metis cas1_preserves_other_class)
  qed
  have tail_len: "\<forall>(a,b)\<in>set cs. a mod g = r \<and> b mod g = r
                    \<and> a < length (cas1 a b x) \<and> b < length (cas1 a b x)"
    using Cons.prems by (auto simp: cas1_length)
  have "count_res g r' (foldl (\<lambda>s (a,b). cas1 a b s) x (c # cs))
          = count_res g r' (foldl (\<lambda>s (a,b). cas1 a b s) (cas1 a b x) cs)" using c by simp
  also have "\<dots> = count_res g r' (cas1 a b x)"
  proof -
    have "\<forall>(a',b')\<in>set cs. a' mod g = r \<and> b' mod g = r
            \<and> a' < length (cas1 a b x) \<and> b' < length (cas1 a b x)"
      using Cons.prems by (auto simp: cas1_length)
    thus ?thesis using Cons.hyps by blast
  qed
  also have "\<dots> = count_res g r' x" by (rule step)
  finally show ?case .
qed

text \<open>Index bound for the insertion schedule: every pair (a,b) in ins_sched_idx m has a < Suc m and b < Suc m
      (the pairs are (j, Suc j) with j < Suc i, i < m). Proved by explicit membership analysis of the nested concat/map.\<close>

lemma ins_sched_idx_bound:
  assumes "(a, b) \<in> set (ins_sched_idx m)"
  shows "a \<le> m \<and> b \<le> m"
proof -
  from assms obtain i where i: "i \<in> set [0..<m]"
      and mem: "(a, b) \<in> set (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc i]))"
    unfolding ins_sched_idx_def by auto
  from mem obtain j where j: "j \<in> set (rev [0..<Suc i])" and ab: "(a,b) = (j, Suc j)" by auto
  have "i < m" using i by simp
  have "j \<le> i" using j by auto
  hence "a \<le> i \<and> b \<le> Suc i" using ab by auto
  thus ?thesis using \<open>i < m\<close> by auto
qed

lemma class_positions_mem:
  assumes "j < length (class_positions n g r)"
  shows "class_positions n g r ! j mod g = r \<and> class_positions n g r ! j < n"
proof -
  have "class_positions n g r ! j \<in> set (class_positions n g r)" using assms by (rule nth_mem)
  thus ?thesis unfolding class_positions_def by auto
qed

lemma class_pass_within:
  assumes "(a, b) \<in> set (class_pass n g r)"
  shows "a mod g = r \<and> b mod g = r \<and> a < n \<and> b < n"
proof -
  from assms obtain c d where cd: "(c, d) \<in> set (ins_sched_idx (length (class_positions n g r) - 1))"
      and ab: "a = class_positions n g r ! c" "b = class_positions n g r ! d"
    unfolding class_pass_def by auto
  have m: "length (class_positions n g r) - 1 \<ge> 0" by simp
  have bnd: "c \<le> length (class_positions n g r) - 1 \<and> d \<le> length (class_positions n g r) - 1"
    using ins_sched_idx_bound[OF cd] by simp
  \<comment> \<open>if the class is nonempty, c,d < length; if empty, ins_sched_idx 0 = [], contradiction with cd\<close>
  have ne: "length (class_positions n g r) > 0"
  proof (rule ccontr)
    assume "\<not> 0 < length (class_positions n g r)"
    hence "length (class_positions n g r) = 0" by simp
    hence "ins_sched_idx (length (class_positions n g r) - 1) = ins_sched_idx 0" by simp
    also have "\<dots> = []" unfolding ins_sched_idx_def by simp
    finally show False using cd by simp
  qed
  hence cd_lt: "c < length (class_positions n g r) \<and> d < length (class_positions n g r)"
    using bnd ne by linarith
  show ?thesis using ab class_positions_mem cd_lt by auto
qed

lemma class_pass_pres:
  assumes "length x = n"
  shows "count_res g r' (run_pass (class_pass n g r) x) = count_res g r' x"
proof (rule run_pass_pres_count)
  show "\<forall>(a,b)\<in>set (class_pass n g r). a mod g = r \<and> b mod g = r \<and> a < length x \<and> b < length x"
    using class_pass_within assms by fastforce
qed

lemma phase_run_length:
  "length (phase_run g n x) = length x"
  unfolding phase_run_def by (rule run_pass_length)

lemma concat_class_pass_pres:
  "length x = n \<Longrightarrow> count_res g r' (run_pass (concat (map (\<lambda>r. class_pass n g r) rs)) x) = count_res g r' x"
proof (induct rs arbitrary: x)
  case Nil show ?case by (simp add: run_pass_def)
next
  case (Cons r0 rs)
  have split: "run_pass (concat (map (\<lambda>r. class_pass n g r) (r0 # rs))) x
          = run_pass (concat (map (\<lambda>r. class_pass n g r) rs)) (run_pass (class_pass n g r0) x)"
    by (simp add: run_pass_def foldl_append)
  have ln: "length (run_pass (class_pass n g r0) x) = n" using Cons.prems by (simp add: run_pass_length)
  have "count_res g r' (run_pass (concat (map (\<lambda>r. class_pass n g r) (r0 # rs))) x)
          = count_res g r' (run_pass (concat (map (\<lambda>r. class_pass n g r) rs)) (run_pass (class_pass n g r0) x))"
    using split by simp
  also have "\<dots> = count_res g r' (run_pass (class_pass n g r0) x)" using Cons.hyps[OF ln] .
  also have "\<dots> = count_res g r' x" using class_pass_pres[OF Cons.prems] by simp
  finally show ?case .
qed

lemma phase_run_preserves_class_popcount:
  "preserves_class_popcount (phase_run g n) n g"
  unfolding preserves_class_popcount_def
proof (intro allI impI)
  fix x :: "bool list" and r' assume "r' < g" "length x = n"
  show "length (phase_run g n x) = n \<and> count_res g r' (phase_run g n x) = count_res g r' x"
    using phase_run_length[of g n x] concat_class_pass_pres[OF \<open>length x = n\<close>, of g r']
    by (simp add: phase_run_def phase_schedule_def \<open>length x = n\<close>)
qed

subsection \<open>State-level L2a (Iyun): cas1 preserves all-wires-within-run-symmetric\<close>

text \<open>If every wire of a state map F is within_run_symmetric, then after applying a comparator cas1 a b (a,b < n)
      every wire of (\<lambda>x. cas1 a b (F x)) is still within_run_symmetric: wire a becomes AND of the old wires a,b,
      wire b becomes OR, others are unchanged -- and within_run_symmetric is closed under AND/OR (L2a). This is L2a
      lifted to the network state level, the leg that carries mod-2 symmetry through the trailing gap-1 phase.\<close>

lemma wire_of_cas1_comp:
  assumes "a < n" "b < n" "a \<noteq> b" "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
  shows "wire_of (\<lambda>x. cas1 a b (F x)) n i =
           (if i = a then (\<lambda>x. wire_of F n a x \<and> wire_of F n b x)
            else if i = b then (\<lambda>x. wire_of F n a x \<or> wire_of F n b x)
            else wire_of F n i)"
proof (rule ext)
  fix x
  show "wire_of (\<lambda>x. cas1 a b (F x)) n i x =
          (if i = a then (\<lambda>x. wire_of F n a x \<and> wire_of F n b x)
           else if i = b then (\<lambda>x. wire_of F n a x \<or> wire_of F n b x)
           else wire_of F n i) x"
  proof (cases "length x = n")
    case True
    hence lF: "length (F x) = n" using assms(4) by simp
    show ?thesis
    proof (cases "i = a")
      case True thus ?thesis using assms lF \<open>length x = n\<close> by (simp add: wire_of_def cas1_nth_a)
    next
      case False
      show ?thesis
      proof (cases "i = b")
        case True thus ?thesis using assms lF \<open>length x = n\<close> False by (simp add: wire_of_def cas1_nth_b)
      next
        case False thus ?thesis using \<open>i \<noteq> a\<close> by (simp add: wire_of_def cas1_nth_other)
      qed
    qed
  next
    case False thus ?thesis by (simp add: wire_of_def)
  qed
qed

lemma cas1_state_preserves_within_run_symmetric:
  assumes ab: "a < n" "b < n" "a \<noteq> b"
      and Flen: "\<And>x. length x = n \<Longrightarrow> length (F x) = n"
      and sym: "\<And>i. within_run_symmetric (wire_of F n i) k g"
  shows "within_run_symmetric (wire_of (\<lambda>x. cas1 a b (F x)) n i) k g"
proof -
  have "wire_of (\<lambda>x. cas1 a b (F x)) n i =
          (if i = a then (\<lambda>x. wire_of F n a x \<and> wire_of F n b x)
           else if i = b then (\<lambda>x. wire_of F n a x \<or> wire_of F n b x)
           else wire_of F n i)"
    by (rule wire_of_cas1_comp[OF ab Flen])
  moreover have "within_run_symmetric (\<lambda>x. wire_of F n a x \<and> wire_of F n b x) k g"
    by (rule within_run_symmetric_and[OF sym sym])
  moreover have "within_run_symmetric (\<lambda>x. wire_of F n a x \<or> wire_of F n b x) k g"
    by (rule within_run_symmetric_or[OF sym sym])
  ultimately show ?thesis using sym by (cases "i = a"; cases "i = b") simp_all
qed

subsection \<open>Capstone (Iyun): the final network's wires are within_run_symmetric mod 2\<close>

text \<open>run_pass over ANY comparator list (endpoints in range for a length-n state) preserves the property that all
      wires of the state map are within_run_symmetric mod g. Each cas1 preserves it (cas1_state_preserves_within_
      run_symmetric); folded over the pass. This carries mod-2 symmetry through the trailing gap-1 phase.\<close>

lemma run_pass_state_preserves_within_run_symmetric:
  assumes inrange: "\<forall>(a,b)\<in>set cs. a < n \<and> b < n \<and> a \<noteq> b"
      and Mlen: "\<And>x. length x = n \<Longrightarrow> length (M x) = n"
      and sym: "\<And>i. within_run_symmetric (wire_of M n i) k g"
  shows "within_run_symmetric (wire_of (\<lambda>x. run_pass cs (M x)) n i) k g"
  using assms
proof (induct cs arbitrary: M i)
  case Nil
  hence "(\<lambda>x. run_pass [] (M x)) = M" by (simp add: run_pass_def)
  thus ?case using Nil.prems(3) by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a, b)" by (cases c)
  have hd: "a < n" "b < n" "a \<noteq> b" using Cons.prems(1) c by auto
  \<comment> \<open>M1 = M then one comparator; its wires are still within_run_symmetric (cas1_state_preserves)\<close>
  define M1 where "M1 = (\<lambda>x. cas1 a b (M x))"
  have M1len: "\<And>x. length x = n \<Longrightarrow> length (M1 x) = n"
    using Cons.prems(2) by (simp add: M1_def cas1_length)
  have M1sym: "\<And>j. within_run_symmetric (wire_of M1 n j) k g"
    unfolding M1_def by (rule cas1_state_preserves_within_run_symmetric[OF hd Cons.prems(2) Cons.prems(3)])
  \<comment> \<open>fold: run_pass (c#cs) (M x) = run_pass cs (cas1 a b (M x)) = run_pass cs (M1 x)\<close>
  have "(\<lambda>x. run_pass (c # cs) (M x)) = (\<lambda>x. run_pass cs (M1 x))"
    using c by (simp add: run_pass_def M1_def)
  moreover have "within_run_symmetric (wire_of (\<lambda>x. run_pass cs (M1 x)) n i) k g"
    by (rule Cons.hyps) (use Cons.prems(1) M1len M1sym in auto)
  ultimately show ?case by simp
qed

text \<open>THE MEMBERSHIP CAPSTONE: if a state map M has all wires within_run_symmetric mod g (e.g. M = the network run
      up to the gap-g phase completion, given by upgrade_sorted_to_symmetric from M's phase_sorts_classes +
      preserves), then running any further within-range comparator pass (the trailing gap-1 phase) keeps every wire
      within_run_symmetric mod g. Composed with upgrade_sorted_to_symmetric, this gives: the FINAL network's wires
      are within_run_symmetric at the last-completed-nontrivial gap, which verifier_cost_within_run_poly consumes.\<close>

theorem network_wire_within_run_symmetric:
  assumes sorts: "phase_sorts_classes M n g"
      and pres: "preserves_class_popcount M n g"
      and gpos: "g > 0" and cut: "k \<le> n"
      and inrange: "\<forall>(a,b)\<in>set cs. a < n \<and> b < n \<and> a \<noteq> b"
      and Mlen: "\<And>x. length x = n \<Longrightarrow> length (M x) = n"
  shows "within_run_symmetric (wire_of (\<lambda>x. run_pass cs (M x)) n i) k g"
proof (rule run_pass_state_preserves_within_run_symmetric[OF inrange Mlen])
  fix j show "within_run_symmetric (wire_of M n j) k g"
    by (rule upgrade_sorted_to_symmetric[OF sorts pres gpos cut])
qed

subsection \<open>Concrete instantiation (Iyun): even-gap prefix preserves count_res 2\<close>

text \<open>A comparator with both endpoints in the same class mod 2 preserves count_res 2 for both classes: cas1_preserves_
      count_res (r' = the shared class) + cas1_preserves_other_class (the other). So a pass all of whose comparators
      have a mod 2 = b mod 2 preserves count_res 2 r' for every r'.\<close>

lemma run_pass_pres_mod2:
  assumes "\<forall>(a,b)\<in>set cs. a mod 2 = b mod 2 \<and> a < length x \<and> b < length x \<and> a \<noteq> b"
  shows "count_res 2 r' (run_pass cs x) = count_res 2 r' x"
  using assms unfolding run_pass_def
proof (induct cs arbitrary: x)
  case Nil show ?case by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a, b)" by (cases c)
  have hd: "a mod 2 = b mod 2" "a < length x" "b < length x" "a \<noteq> b" using Cons.prems c by auto
  have step: "count_res 2 r' (cas1 a b x) = count_res 2 r' x"
    using cas1_preserves_count_res[where a=a and b=b and x=x and g=2 and r'=r'] hd by simp
  have "count_res 2 r' (foldl (\<lambda>s (a,b). cas1 a b s) x (c # cs))
          = count_res 2 r' (foldl (\<lambda>s (a,b). cas1 a b s) (cas1 a b x) cs)" using c by simp
  also have "\<dots> = count_res 2 r' (cas1 a b x)"
  proof -
    have "\<forall>(a',b')\<in>set cs. a' mod 2 = b' mod 2
            \<and> a' < length (cas1 a b x) \<and> b' < length (cas1 a b x) \<and> a' \<noteq> b'"
      using Cons.prems by (auto simp: cas1_length)
    thus ?thesis using Cons.hyps by blast
  qed
  also have "\<dots> = count_res 2 r' x" by (rule step)
  finally show ?case .
qed

text \<open>For g0 even, every comparator of phase_schedule g0 n has both endpoints in the same mod-2 class (endpoints
      share their mod-g0 class, and 2 divides g0), and lies in range. So phase_run g0 (g0 even) preserves count_res 2.\<close>

lemma phase_schedule_even_same_mod2:
  assumes "2 dvd g0" and "(a, b) \<in> set (phase_schedule g0 n)"
  shows "a mod 2 = b mod 2 \<and> a < n \<and> b < n"
proof -
  from assms(2) obtain r where "r \<in> set [0..<g0]" and mem: "(a,b) \<in> set (class_pass n g0 r)"
    unfolding phase_schedule_def by auto
  have "a mod g0 = r \<and> b mod g0 = r \<and> a < n \<and> b < n" using class_pass_within[OF mem] by simp
  hence "a mod g0 = b mod g0" and rng: "a < n \<and> b < n" by auto
  hence "a mod 2 = b mod 2" using assms(1) by (metis mod_mod_cancel)
  thus ?thesis using rng by simp
qed

lemma phase_run_even_preserves_2:
  assumes "2 dvd g0" and "length x = n"
  shows "count_res 2 r' (phase_run g0 n x) = count_res 2 r' x"
  unfolding phase_run_def
proof (rule run_pass_pres_mod2)
  show "\<forall>(a,b)\<in>set (phase_schedule g0 n). a mod 2 = b mod 2 \<and> a < length x \<and> b < length x \<and> a \<noteq> b"
  proof (clarify)
    fix a b assume "(a,b) \<in> set (phase_schedule g0 n)"
    hence sm: "a mod 2 = b mod 2 \<and> a < n \<and> b < n" using phase_schedule_even_same_mod2[OF assms(1)] by simp
    \<comment> \<open>a != b: a comparator in class_pass has distinct endpoints (ins_sched_idx pairs (j, Suc j), distinct positions)\<close>
    have "a \<noteq> b"
    proof -
      from \<open>(a,b) \<in> set (phase_schedule g0 n)\<close> obtain r where
        rmem: "(a,b) \<in> set (class_pass n g0 r)" unfolding phase_schedule_def by auto
      then obtain c d where cd: "(c,d) \<in> set (ins_sched_idx (length (class_positions n g0 r) - 1))"
          and ab: "a = class_positions n g0 r ! c" "b = class_positions n g0 r ! d"
        unfolding class_pass_def by auto
      have "c \<noteq> d" using cd unfolding ins_sched_idx_def by auto
      have bnd: "c \<le> length (class_positions n g0 r) - 1 \<and> d \<le> length (class_positions n g0 r) - 1"
        using ins_sched_idx_bound[OF cd] by simp
      have ne: "length (class_positions n g0 r) > 0" using cd unfolding ins_sched_idx_def
        by (cases "length (class_positions n g0 r) - 1") auto
      hence cd_lt: "c < length (class_positions n g0 r) \<and> d < length (class_positions n g0 r)"
        using bnd by linarith
      have "distinct (class_positions n g0 r)" unfolding class_positions_def by simp
      thus "a \<noteq> b" using ab cd_lt \<open>c \<noteq> d\<close> nth_eq_iff_index_eq by metis
    qed
    thus "a mod 2 = b mod 2 \<and> a < length x \<and> b < length x \<and> a \<noteq> b" using sm assms(2) by simp
  qed
qed

subsection \<open>Concrete network run + preserves-at-2 for an even-gap list (Iyun)\<close>

definition net_run :: "nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list" where
  "net_run gs n x = foldl (\<lambda>s g. phase_run g n s) x gs"

lemma net_run_length: "length (net_run gs n x) = length x"
  unfolding net_run_def by (induct gs arbitrary: x) (auto simp: phase_run_length)

lemma net_run_even_preserves_2:
  "(\<forall>g0\<in>set gs. 2 dvd g0) \<Longrightarrow> length x = n
     \<Longrightarrow> count_res 2 r' (net_run gs n x) = count_res 2 r' x"
  unfolding net_run_def
proof (induct gs arbitrary: x)
  case Nil show ?case by simp
next
  case (Cons g0 gs)
  have g0e: "2 dvd g0" using Cons.prems(1) by simp
  have tl: "\<forall>g\<in>set gs. 2 dvd g" using Cons.prems(1) by simp
  have stepp: "count_res 2 r' (phase_run g0 n x) = count_res 2 r' x"
    using phase_run_even_preserves_2[OF g0e Cons.prems(2)] .
  have stepl: "length (phase_run g0 n x) = n" using Cons.prems(2) by (simp add: phase_run_length)
  have "count_res 2 r' (foldl (\<lambda>s g. phase_run g n s) x (g0 # gs))
          = count_res 2 r' (foldl (\<lambda>s g. phase_run g n s) (phase_run g0 n x) gs)" by simp
  also have "\<dots> = count_res 2 r' (phase_run g0 n x)" using Cons.hyps[OF tl stepl] .
  also have "\<dots> = count_res 2 r' x" by (rule stepp)
  finally show ?case .
qed

lemma net_run_even_preserves_class_popcount_2:
  assumes "\<forall>g0\<in>set gs. 2 dvd g0"
  shows "preserves_class_popcount (net_run gs n) n 2"
  unfolding preserves_class_popcount_def
proof (intro allI impI)
  fix x :: "bool list" and r :: nat assume "r < 2" and lx: "length x = n"
  show "length (net_run gs n x) = n \<and> count_res 2 r (net_run gs n x) = count_res 2 r x"
    using net_run_length[of gs n x] net_run_even_preserves_2[OF assms lx, of r] lx by simp
qed

subsection \<open>Concrete capstone (Iyun): chain-through-2 network wires are within_run_symmetric mod 2\<close>

text \<open>net_run over a snoc list runs the prefix then the last phase.\<close>
lemma net_run_snoc:
  "net_run (gs @ [g]) n x = phase_run g n (net_run gs n x)"
  unfolding net_run_def by simp

text \<open>If phase_run 2 sorts its mod-2 classes for every input (Bocher's (3b) at g=2), then the prefix run pre @ [2]
      leaves the mod-2 classes sorted -- because its final phase is gap-2 and (3b) is universal over inputs.\<close>
lemma net_run_prefix2_sorts:
  assumes sorts2: "phase_sorts_classes (phase_run 2 n) n 2"
  shows "phase_sorts_classes (net_run (pre @ [2]) n) n 2"
  unfolding phase_sorts_classes_def
proof (intro allI impI)
  fix x :: "bool list" and r :: nat assume lx: "length x = n" and r: "r < 2"
  have decomp: "net_run (pre @ [2]) n x = phase_run 2 n (net_run pre n x)" by (rule net_run_snoc)
  have lpre: "length (net_run pre n x) = n" using lx by (simp add: net_run_length)
  have "sorted (map (\<lambda>i. phase_run 2 n (net_run pre n x) ! i) (class_positions n 2 r))"
    using sorts2 lpre r unfolding phase_sorts_classes_def by blast
  thus "sorted (map (\<lambda>i. net_run (pre @ [2]) n x ! i) (class_positions n 2 r))"
    using decomp by simp
qed

text \<open>The gap-1 phase's comparators are in range and distinct (endpoints (i, Suc i) mapped through class_positions
      for g=1; class_positions n 1 0 = [0..<n], and ins_sched pairs (j, Suc j) are distinct in-range positions).\<close>
lemma phase_schedule_1_inrange:
  assumes "(a, b) \<in> set (phase_schedule 1 n)"
  shows "a < n \<and> b < n \<and> a \<noteq> b"
proof -
  have "a mod 1 = 0 \<and> b mod 1 = 0 \<and> a < n \<and> b < n" using class_pass_within[of a b n 1 0] assms
    unfolding phase_schedule_def by auto
  moreover have "a \<noteq> b"
  proof -
    from assms obtain r where rmem: "(a,b) \<in> set (class_pass n 1 r)"
      unfolding phase_schedule_def by auto
    then obtain c d where cd: "(c,d) \<in> set (ins_sched_idx (length (class_positions n 1 r) - 1))"
        and ab: "a = class_positions n 1 r ! c" "b = class_positions n 1 r ! d"
      unfolding class_pass_def by auto
    have "c \<noteq> d" using cd unfolding ins_sched_idx_def by auto
    have bnd: "c \<le> length (class_positions n 1 r) - 1 \<and> d \<le> length (class_positions n 1 r) - 1"
      using ins_sched_idx_bound[OF cd] by simp
    have ne: "length (class_positions n 1 r) > 0" using cd unfolding ins_sched_idx_def
      by (cases "length (class_positions n 1 r) - 1") auto
    hence cdlt: "c < length (class_positions n 1 r) \<and> d < length (class_positions n 1 r)" using bnd by linarith
    have "distinct (class_positions n 1 r)" unfolding class_positions_def by simp
    thus "a \<noteq> b" using ab cdlt \<open>c \<noteq> d\<close> nth_eq_iff_index_eq by metis
  qed
  ultimately show ?thesis by simp
qed

text \<open>THE CONCRETE MEMBERSHIP CAPSTONE: for a chain-through-2 network (gs = pre @ [2,1], div_chain gs), given
      Bocher's per-phase sorting-correctness at g=2, every wire of the full network net_run gs n is within_run_
      symmetric mod 2 -- hence verifier_cost_within_run_poly gives the polynomial runtime for the actual network.\<close>
theorem network_within_run_symmetric_concrete:
  fixes gs pre :: "nat list" and n i :: nat
  assumes chain: "div_chain gs" and shape: "gs = pre @ [2, 1]"
      and sorts2: "phase_sorts_classes (phase_run 2 n) n 2"
      and cut: "k \<le> n"
  shows "within_run_symmetric (wire_of (net_run gs n) n i) k 2"
proof -
  \<comment> \<open>M := prefix run pre @ [2]; the full network is M then the gap-1 phase\<close>
  have gsdecomp: "gs = (pre @ [2]) @ [1]" using shape by simp
  have Mnet: "net_run gs n = (\<lambda>x. phase_run 1 n (net_run (pre @ [2]) n x))"
  proof (rule ext)
    fix x
    have "net_run gs n x = net_run ((pre @ [2]) @ [1]) n x" using gsdecomp by simp
    also have "\<dots> = phase_run 1 n (net_run (pre @ [2]) n x)" by (rule net_run_snoc)
    finally show "net_run gs n x = phase_run 1 n (net_run (pre @ [2]) n x)" .
  qed
  \<comment> \<open>preserves: all gaps of pre @ [2] are even (chain ends at 2), so net_run preserves count_res 2\<close>
  have adjacency: "\<forall>j < length (pre @ [2]) - 1. (pre @ [2]) ! Suc j dvd (pre @ [2]) ! j"
  proof (intro allI impI)
    fix j assume jl: "j < length (pre @ [2]) - 1"
    hence jp: "j < length pre" by simp
    have gadj: "gs ! Suc j dvd gs ! j"
      using chain shape jp unfolding div_chain_def by simp
    have e1: "(pre @ [2]) ! j = gs ! j" using shape jp by (simp add: nth_append)
    have e2: "(pre @ [2]) ! Suc j = gs ! Suc j" using shape jp by (simp add: nth_append)
    show "(pre @ [2]) ! Suc j dvd (pre @ [2]) ! j" using gadj e1 e2 by simp
  qed
  have alleven: "\<forall>g0 \<in> set (pre @ [2]). 2 dvd g0"
  proof (rule div_chain_prefix_all_even[OF adjacency])
    show "pre @ [2] \<noteq> []" by simp
    show "last (pre @ [2]) = 2" by simp
  qed
  have pres: "preserves_class_popcount (net_run (pre @ [2]) n) n 2"
    by (rule net_run_even_preserves_class_popcount_2[OF alleven])
  \<comment> \<open>sorts at the cut from Bocher's (3b)\<close>
  have sorts: "phase_sorts_classes (net_run (pre @ [2]) n) n 2"
    by (rule net_run_prefix2_sorts[OF sorts2])
  \<comment> \<open>the gap-1 phase (cs) is in range; length-preservation of the prefix run\<close>
  have inrange: "\<forall>(a,b)\<in>set (phase_schedule 1 n). a < n \<and> b < n \<and> a \<noteq> b"
    using phase_schedule_1_inrange by fastforce
  have Mlen: "\<And>x. length x = n \<Longrightarrow> length (net_run (pre @ [2]) n x) = n" by (simp add: net_run_length)
  \<comment> \<open>apply the abstract capstone with M := net_run (pre@[2]) n, cs := phase_schedule 1 n\<close>
  have "within_run_symmetric (wire_of (\<lambda>x. run_pass (phase_schedule 1 n) (net_run (pre @ [2]) n x)) n i) k 2"
    by (rule network_wire_within_run_symmetric[OF sorts pres _ cut inrange Mlen]) simp
  moreover have "(\<lambda>x. run_pass (phase_schedule 1 n) (net_run (pre @ [2]) n x))
                   = (\<lambda>x. phase_run 1 n (net_run (pre @ [2]) n x))"
    by (simp add: phase_run_def)
  moreover have "net_run gs n = (\<lambda>x. phase_run 1 n (net_run (pre @ [2]) n x))" by (rule Mnet)
  ultimately show ?thesis by simp
qed


subsection \<open>(3b) The lift, step A: single-comparator transport (Bocher)\<close>

text \<open>A comparator applied at MAPPED positions (cp!a, cp!b) acts on the
      extracted value list map (nth x) cp exactly as the comparator (a,b)
      acts directly. This is the simulation core that turns class_pass
      (positional) into ins_sched (abstract) — the lift's engine.\<close>

lemma cas1_extract:
  assumes dst: "distinct cp"
      and a: "a < length cp" and b: "b < length cp" and ab: "a \<noteq> b"
      and rng: "\<forall>i \<in> set cp. i < length x"
  shows "map (\<lambda>i. cas1 (cp!a) (cp!b) x ! i) cp = cas1 a b (map (\<lambda>i. x!i) cp)"
proof (rule nth_equalityI)
  show "length (map (\<lambda>i. cas1 (cp!a) (cp!b) x ! i) cp) = length (cas1 a b (map (\<lambda>i. x!i) cp))"
    by (simp add: cas1_def)
next
  fix j assume jl: "j < length (map (\<lambda>i. cas1 (cp!a) (cp!b) x ! i) cp)"
  hence j: "j < length cp" by simp
  have pa: "cp!a < length x" using a rng by (simp add: nth_mem)
  have pb: "cp!b < length x" using b rng by (simp add: nth_mem)
  have pj: "cp!j < length x" using j rng by (simp add: nth_mem)
  have neq: "cp!a \<noteq> cp!b" using dst a b ab by (simp add: nth_eq_iff_index_eq)
  show "map (\<lambda>i. cas1 (cp!a) (cp!b) x ! i) cp ! j = cas1 a b (map (\<lambda>i. x!i) cp) ! j"
  proof (cases "j = a")
    case True
    have "cas1 (cp!a) (cp!b) x ! (cp!a) = (x!(cp!a) \<and> x!(cp!b))"
      unfolding cas1_def using pa pb neq by simp
    moreover have "cas1 a b (map (\<lambda>i. x!i) cp) ! a = ((map (\<lambda>i. x!i) cp)!a \<and> (map (\<lambda>i. x!i) cp)!b)"
      unfolding cas1_def using a b ab by simp
    ultimately show ?thesis using True j a b by simp
  next
    case False
    show ?thesis
    proof (cases "j = b")
      case True
      have "cas1 (cp!a) (cp!b) x ! (cp!b) = (x!(cp!a) \<or> x!(cp!b))"
        unfolding cas1_def using pa pb by simp
      moreover have "cas1 a b (map (\<lambda>i. x!i) cp) ! b = ((map (\<lambda>i. x!i) cp)!a \<or> (map (\<lambda>i. x!i) cp)!b)"
        unfolding cas1_def using a b ab by simp
      ultimately show ?thesis using True j a b by simp
    next
      case False
      have ja: "cp!j \<noteq> cp!a" using dst j a \<open>j \<noteq> a\<close> by (simp add: nth_eq_iff_index_eq)
      have jb: "cp!j \<noteq> cp!b" using dst j b False by (simp add: nth_eq_iff_index_eq)
      have l: "cas1 (cp!a) (cp!b) x ! (cp!j) = x ! (cp!j)"
        unfolding cas1_def using ja jb by simp
      have r: "cas1 a b (map (\<lambda>i. x!i) cp) ! j = (map (\<lambda>i. x!i) cp) ! j"
        unfolding cas1_def using \<open>j \<noteq> a\<close> False j by simp
      show ?thesis using l r j by simp
    qed
  qed
qed


subsection \<open>(3b) The lift, step B: whole-pass transport (Bocher)\<close>

lemma ins_sched_idx_shape:
  assumes "(a, b) \<in> set (ins_sched_idx m)"
  shows "b = Suc a \<and> a < m"
proof -
  from assms obtain i where i: "i \<in> set [0..<m]"
      and mem: "(a, b) \<in> set (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc i]))"
    unfolding ins_sched_idx_def by auto
  from mem obtain j where "j \<in> set [0..<Suc i]" and "(a, b) = (j, Suc j)" by auto
  hence "b = Suc a" and "a \<le> i" by auto
  moreover from i have "i < m" by simp
  ultimately show ?thesis by simp
qed

text \<open>Transport a whole abstract schedule: running the mapped comparators
      on x extracts to running the abstract comparators on the value list.
      By induction on the schedule (any list of in-range abstract pairs).\<close>

lemma run_pass_extract:
  assumes dst: "distinct cp"
      and rng: "\<forall>i \<in> set cp. i < length x"
      and sched: "\<forall>(a,b) \<in> set sch. a < length cp \<and> b < length cp \<and> a \<noteq> b"
  shows "map (\<lambda>i. run_pass (map (\<lambda>(a,b). (cp!a, cp!b)) sch) x ! i) cp
       = run_pass sch (map (\<lambda>i. x!i) cp)"
  using rng sched
proof (induct sch arbitrary: x)
  case Nil thus ?case by (simp add: run_pass_def)
next
  case (Cons p sch)
  obtain a b where p: "p = (a, b)" by (cases p)
  have abr: "a < length cp" "b < length cp" "a \<noteq> b" using Cons.prems(2) p by auto
  have rng1: "\<forall>i \<in> set cp. i < length (cas1 (cp!a) (cp!b) x)"
    using Cons.prems(1) by simp
  have sched1: "\<forall>(a,b) \<in> set sch. a < length cp \<and> b < length cp \<and> a \<noteq> b"
    using Cons.prems(2) by auto
  have step: "map (\<lambda>i. cas1 (cp!a) (cp!b) x ! i) cp = cas1 a b (map (\<lambda>i. x!i) cp)"
    by (rule cas1_extract[OF dst abr(1) abr(2) abr(3) Cons.prems(1)])
  have unfold_l: "run_pass (map (\<lambda>(a,b). (cp!a, cp!b)) (p # sch)) x
                = run_pass (map (\<lambda>(a,b). (cp!a, cp!b)) sch) (cas1 (cp!a) (cp!b) x)"
    unfolding run_pass_def using p by simp
  have unfold_r: "run_pass (p # sch) (map (\<lambda>i. x!i) cp)
                = run_pass sch (cas1 a b (map (\<lambda>i. x!i) cp))"
    unfolding run_pass_def using p by simp
  have ih: "map (\<lambda>i. run_pass (map (\<lambda>(a,b). (cp!a, cp!b)) sch) (cas1 (cp!a) (cp!b) x) ! i) cp
          = run_pass sch (map (\<lambda>i. cas1 (cp!a) (cp!b) x ! i) cp)"
    by (rule Cons.hyps[OF rng1 sched1])
  show ?case
    unfolding unfold_l unfold_r using ih step by simp
qed


subsection \<open>(3b) The lift, step C: foreign passes leave class values verbatim (Bocher)\<close>

lemma run_pass_untouched:
  assumes avoid: "\<forall>(a,b) \<in> set cs. a \<noteq> i \<and> b \<noteq> i"
  shows "run_pass cs x ! i = x ! i"
  using avoid
proof (induct cs arbitrary: x)
  case Nil thus ?case by (simp add: run_pass_def)
next
  case (Cons p cs)
  obtain a b where p: "p = (a, b)" by (cases p)
  have ni: "a \<noteq> i" "b \<noteq> i" using Cons.prems p by auto
  have hd: "cas1 a b x ! i = x ! i" by (rule cas1_nth_other[OF ni(1)[symmetric] ni(2)[symmetric], of x])
  have tl: "run_pass cs (cas1 a b x) ! i = cas1 a b x ! i"
    using Cons.hyps Cons.prems by auto
  have unfold: "run_pass (p # cs) x = run_pass cs (cas1 a b x)"
    unfolding run_pass_def using p by simp
  show ?case unfolding unfold using hd tl by simp
qed


subsection \<open>(3b) The lift, step D: assembly — ins_sched sorts, then phase_run_sorts (Bocher)\<close>

text \<open>The abstract insertion schedule sorts any bool list, GIVEN the
      single-pass bubbling core (stated as the assumption of the
      assembly; PROVED below as single_pass_insert_holds via
      cas1_sorted_insert — Iyun's run-characterization proof — so
      the conditional form here is discharged and phase_run_sorts_uncond
      is the unconditional version). ins_sched_idx (Suc m)
      = ins_sched_idx m @ bubble-pass m, so the induction is:
      sorted (take (Suc m)) after the prefix schedule [IH] + the pass
      inserts element Suc m [the core].\<close>

subsection \<open>(3b) The bubbling core: single_pass_insert proved (Iyun)\<close>

lemma ins_pass_Suc:
  "run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x
     = run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) (cas1 m (Suc m) x)"
  by (simp add: run_pass_def)

text \<open>The pass touches only positions 0..m; positions > m (specifically \<ge> Suc m) are unchanged.\<close>
lemma ins_pass_high_unchanged:
  "k > m \<Longrightarrow> run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) x ! k = x ! k"
proof (induct m arbitrary: x)
  case 0 show ?case by (simp add: run_pass_def)
next
  case (Suc m)
  have "run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x
          = run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) (cas1 m (Suc m) x)"
    by (rule ins_pass_Suc)
  hence "run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x ! k
          = run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) (cas1 m (Suc m) x) ! k" by simp
  also have "\<dots> = cas1 m (Suc m) x ! k" using Suc.hyps Suc.prems by simp
  also have "\<dots> = x ! k" using Suc.prems by (simp add: cas1_def nth_list_update)
  finally show ?case .
qed

lemma ins_pass_length: "length (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) x) = length x"
  by (simp add: run_pass_length)

text \<open>cas1 m (Suc m) touches only positions m and Suc m, so take m is unchanged.\<close>
lemma take_cas1_boundary: "take m (cas1 m (Suc m) x) = take m x"
  by (simp add: cas1_def)

text \<open>The whole pass leaves take m unchanged? NO -- it modifies take m (that is the point). But cas1 m (Suc m)
      as the FIRST step does not. Check: sorted (take m x) transfers to the cas1'd list.\<close>
lemma sorted_take_cas1: "sorted (take m x) \<Longrightarrow> sorted (take m (cas1 m (Suc m) x))"
  by (simp add: take_cas1_boundary)

text \<open>A sorted prefix extended by an element \<ge> its last stays sorted (bool/linorder).\<close>
lemma sorted_take_extend:
  fixes z :: "bool list"
  assumes "sorted (take k z)" and "Suc k \<le> length z" and "z ! (k - 1) \<le> z ! k \<or> k = 0"
  shows "sorted (take (Suc k) z)"
proof (cases "k = 0")
  case True thus ?thesis by (cases z) auto
next
  case False
  have tk: "take (Suc k) z = take k z @ [z ! k]"
    using assms(2) by (simp add: take_Suc_conv_app_nth)
  have lastk: "take k z \<noteq> [] \<Longrightarrow> last (take k z) = z ! (k - 1)"
    using False assms(2) by (simp add: last_conv_nth min_def)
  show ?thesis unfolding tk using assms(1,3) lastk False
    by (cases "take k z" rule: rev_cases) (auto simp: sorted_append)
qed

text \<open>Position Suc m of the length-(Suc m) pass = max at the boundary comparator (positions > m are unchanged
      by the length-m pass; the first comparator set position Suc m to x!m \<or> x!(Suc m)).\<close>
lemma ins_pass_Suc_boundary:
  assumes "m < length x" "Suc m < length x"
  shows "run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x ! (Suc m) = (x!m \<or> x!(Suc m))"
proof -
  have "run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x
          = run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) (cas1 m (Suc m) x)" by (rule ins_pass_Suc)
  hence "run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x ! (Suc m)
          = cas1 m (Suc m) x ! (Suc m)" using ins_pass_high_unchanged[of m "Suc m"] by simp
  also have "\<dots> = (x!m \<or> x!(Suc m))" using assms by (simp add: cas1_def nth_list_update)
  finally show ?thesis .
qed

text \<open>Local count of Trues and the sorted-run form.\<close>
definition ct :: "bool list \<Rightarrow> nat" where "ct xs = length (filter (\<lambda>b. b) xs)"

definition srun :: "nat \<Rightarrow> bool list \<Rightarrow> bool list" where
  "srun k xs = replicate (k - ct xs) False @ replicate (ct xs) True"

lemma srun_sorted: "sorted (srun k xs)" unfolding srun_def by (simp add: sorted_append)
lemma ct_append: "ct (xs @ ys) = ct xs + ct ys" by (simp add: ct_def)
lemma ct_single: "ct [b] = (if b then 1 else 0)" by (simp add: ct_def)

text \<open>srun facts: length, and that two runs of equal length and count are equal.\<close>
lemma srun_length: "ct xs \<le> k \<Longrightarrow> length (srun k xs) = k"
  unfolding srun_def by simp
lemma ct_srun: "ct xs \<le> k \<Longrightarrow> ct (srun k xs) = ct xs"
  unfolding srun_def ct_def by (simp add: ct_def)
lemma srun_append_True:
  "ct xs \<le> k \<Longrightarrow> srun (Suc k) (xs @ [True]) = srun k xs @ [True]"
  unfolding srun_def by (simp add: ct_append ct_single replicate_append_same)
lemma srun_all_False:
  "ct xs = 0 \<Longrightarrow> srun (Suc k) (xs @ [b]) = srun k xs @ [b]"
  unfolding srun_def ct_def
  by (cases b) (auto simp: ct_def replicate_append_same[symmetric] replicate_Suc[symmetric])

text \<open>THE RUN CHARACTERIZATION: with take m x sorted, the length-m insertion pass turns take (Suc m) into the
      sorted run of its own multiset. cas1_sorted_insert follows since srun is sorted.\<close>
text \<open>ct counts Trues; behaviour under append and the cas1 boundary.\<close>

text \<open>The insertion pass preserves the count of Trues on the window take (Suc m) (it permutes positions 0..m).
      Proved from run_pass_pres_count-style reasoning is overkill; use the srun structure directly in the induction.\<close>

lemma ins_pass_char:
  fixes x :: "bool list"
  shows "sorted (take m x) \<Longrightarrow> Suc m \<le> length x
           \<Longrightarrow> take (Suc m) (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) x)
                 = srun (Suc m) (take (Suc m) x)"
proof (induct m arbitrary: x)
  case 0
  have "take (Suc 0) (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<0])) x) = take (Suc 0) x"
    by (simp add: run_pass_def)
  also have "\<dots> = [x!0]" using 0 by (cases x) auto
  also have "\<dots> = srun (Suc 0) (take (Suc 0) x)"
    using 0 by (cases x) (auto simp: srun_def ct_def)
  finally show ?case .
next
  case (Suc m)
  let ?y = "cas1 m (Suc m) x"
  have takemx: "take m ?y = take m x" by (rule take_cas1_boundary)
  have smx: "sorted (take m x)"
  proof -
    have "take m x = take m (take (Suc m) x)" by (simp add: take_take)
    thus ?thesis using Suc.prems(1) by (metis sorted_wrt_take)
  qed
  have sm: "sorted (take m ?y)" using smx by (simp add: take_cas1_boundary)
  have ylen: "Suc m \<le> length ?y" using Suc.prems(2) by (simp add: cas1_def)
  \<comment> \<open>IH gives the char at m for ?y\<close>
  have "run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x
          = run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) ?y" by (rule ins_pass_Suc)
  hence rr: "take (Suc m) (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x)
               = srun (Suc m) (take (Suc m) ?y)" using Suc.hyps[OF sm ylen] by simp
  \<comment> \<open>abbreviations for the two boundary values\<close>
  define mn where "mn = (x!m \<and> x!(Suc m))"
  define mx where "mx = (x!m \<or> x!(Suc m))"
  have ym: "?y ! m = mn" using Suc.prems(2) by (simp add: cas1_def nth_list_update mn_def)
  have takeSy: "take (Suc m) ?y = take m x @ [mn]"
    using Suc.prems(2) ym takemx by (simp add: take_Suc_conv_app_nth cas1_def)
  \<comment> \<open>position Suc m of the full pass = mx (high positions unchanged, first comparator set it)\<close>
  have posSm: "run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x ! (Suc m) = mx"
    using ins_pass_Suc_boundary Suc.prems(2) by (simp add: mx_def)
  have lenpass: "Suc m < length (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x)"
    using Suc.prems(2) by (simp add: run_pass_length)
  \<comment> \<open>take(Suc(Suc m)) of the pass = take(Suc m) @ [pos Suc m] = srun(Suc m)(take m x@[mn]) @ [mx]\<close>
  have LHS: "take (Suc (Suc m)) (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x)
               = srun (Suc m) (take m x @ [mn]) @ [mx]"
    using lenpass rr posSm takeSy by (simp add: take_Suc_conv_app_nth)
  \<comment> \<open>the srun algebra: srun(Suc m)(A@[mn]) @ [mx] = srun(Suc(Suc m))(A@[mn,mx]) = srun(Suc(Suc m))(take(Suc(Suc m))x)\<close>
  have takeSSx: "take (Suc (Suc m)) x = take m x @ [x!m, x!(Suc m)]"
    using Suc.prems(2) by (simp add: take_Suc_conv_app_nth)
  have ct_swap: "ct (take m x @ [mn, mx]) = ct (take m x @ [x!m, x!(Suc m)])"
    unfolding mn_def mx_def by (cases "x!m"; cases "x!(Suc m)") (simp_all add: ct_def)
  have ctle: "ct (take m x @ [mn]) \<le> Suc m"
  proof -
    have "ct (take m x @ [mn]) \<le> length (take m x @ [mn])"
      unfolding ct_def by (rule length_filter_le)
    also have "length (take m x @ [mn]) = Suc m" using Suc.prems(2) by simp
    finally show ?thesis .
  qed
  have algebra: "srun (Suc m) (take m x @ [mn]) @ [mx] = srun (Suc (Suc m)) (take m x @ [mn, mx])"
  proof (cases mx)
    case True
    \<comment> \<open>mx True: append True to the run; and (A@[mn])@[True] = A@[mn,True]\<close>
    have "srun (Suc (Suc m)) (take m x @ [mn, mx])
            = srun (Suc (Suc m)) ((take m x @ [mn]) @ [True])" using True by simp
    also have "\<dots> = srun (Suc m) (take m x @ [mn]) @ [True]"
      by (rule srun_append_True[OF ctle])
    finally show ?thesis using True by simp
  next
    case False
    have xmF: "x ! m = False" and xsF: "x ! (Suc m) = False" using False mx_def by auto
    have mnF: "mn = False" using xmF xsF mn_def by simp
    \<comment> \<open>sorted(take(Suc m)x) = sorted(take m x @ [x!m]) = sorted(take m x @ [False]); ends in False => all False\<close>
    have sortedpre: "sorted (take m x @ [False])"
    proof -
      have e: "take (Suc m) x = take m x @ [x ! m]"
        using Suc.prems(2) by (simp add: take_Suc_conv_app_nth)
      have "sorted (take m x @ [x ! m])" using Suc.prems(1) unfolding e .
      thus ?thesis using xmF by simp
    qed
    have ct0: "ct (take m x) = 0"
      using sorted_bool_last_False_all_False[OF sortedpre] by (simp add: ct_def)
    hence "ct (take m x @ [mn]) = 0" by (simp add: ct_append mnF ct_def)
    hence "srun (Suc (Suc m)) ((take m x @ [mn]) @ [mx]) = srun (Suc m) (take m x @ [mn]) @ [mx]"
      by (rule srun_all_False)
    thus ?thesis by simp
  qed
  have "take (Suc (Suc m)) (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])) x)
          = srun (Suc m) (take m x @ [mn]) @ [mx]" by (rule LHS)
  also have "\<dots> = srun (Suc (Suc m)) (take m x @ [mn, mx])" by (rule algebra)
  also have "\<dots> = srun (Suc (Suc m)) (take m x @ [x!m, x!(Suc m)])"
    using ct_swap by (simp add: srun_def)
  also have "\<dots> = srun (Suc (Suc m)) (take (Suc (Suc m)) x)" using takeSSx by simp
  finally show ?case .
qed

lemma cas1_sorted_insert:
  fixes x :: "bool list"
  assumes "sorted (take m x)" and "m < length x"
  shows "sorted (take (Suc m) (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) x))"
proof -
  have "Suc m \<le> length x" using assms(2) by simp
  from ins_pass_char[OF assms(1) this] srun_sorted show ?thesis by simp
qed

definition single_pass_insert :: bool where
  "single_pass_insert = (\<forall>m x. sorted (take m x) \<longrightarrow> m < length x \<longrightarrow>
     sorted (take (Suc m) (run_pass (map (\<lambda>j. (j, Suc j)) (rev [0..<m])) x)))"

lemma single_pass_insert_holds: "single_pass_insert"
  unfolding single_pass_insert_def
  by (intro allI impI) (rule cas1_sorted_insert)

lemma ins_sched_idx_snoc:
  "ins_sched_idx (Suc m) = ins_sched_idx m @ map (\<lambda>j. (j, Suc j)) (rev [0..<Suc m])"
  unfolding ins_sched_idx_def by simp

lemma run_pass_append2:
  "run_pass (cs @ ds) x = run_pass ds (run_pass cs x)"
  unfolding run_pass_def by simp

lemma ins_sched_sorts:
  assumes core: "single_pass_insert"
      and len: "Suc m = length x"
  shows "sorted (run_pass (ins_sched_idx m) x)"
proof -
  have gen: "\<And>j x. j \<le> m \<Longrightarrow> Suc m = length x \<Longrightarrow> sorted (take (Suc j) (run_pass (ins_sched_idx j) x))"
  proof -
    fix j x assume "j \<le> (m::nat)" and lxx: "Suc m = length (x::bool list)"
    thus "sorted (take (Suc j) (run_pass (ins_sched_idx j) x))"
    proof (induct j arbitrary: x)
      case 0
      show ?case
      proof (cases x)
        case Nil thus ?thesis by (simp add: run_pass_def ins_sched_idx_def)
      next
        case (Cons h t)
        have "run_pass (ins_sched_idx 0) x = x" by (simp add: run_pass_def ins_sched_idx_def)
        thus ?thesis using Cons by simp
      qed
    next
      case (Suc j)
      have jm: "j \<le> m" using Suc.prems by simp
      have ih: "sorted (take (Suc j) (run_pass (ins_sched_idx j) x))"
        by (rule Suc.hyps[OF jm Suc.prems(2)])
      have lr: "Suc j < length (run_pass (ins_sched_idx j) x)"
        using Suc.prems by (simp add: run_pass_length)
      have core_app: "sorted (take (Suc (Suc j))
          (run_pass (map (\<lambda>i. (i, Suc i)) (rev [0..<Suc j])) (run_pass (ins_sched_idx j) x)))"
        using core ih lr unfolding single_pass_insert_def
        by (metis Suc_lessD)
      have expand: "run_pass (ins_sched_idx (Suc j)) x
          = run_pass (map (\<lambda>i. (i, Suc i)) (rev [0..<Suc j])) (run_pass (ins_sched_idx j) x)"
        unfolding ins_sched_idx_snoc run_pass_append2 by (rule refl)
      show ?case unfolding expand by (rule core_app)
    qed
  qed
  have "sorted (take (Suc m) (run_pass (ins_sched_idx m) x))"
    by (rule gen[OF order.refl len])
  moreover have "length (run_pass (ins_sched_idx m) x) = Suc m"
    using len by (simp add: run_pass_length)
  ultimately show ?thesis by simp
qed


subsection \<open>(3b) The lift, step D2: phase_run_sorts (Bocher — the assembly)\<close>

lemma class_pass_avoids:
  assumes "r' \<noteq> r" and "r < g" and "r' < g" and g0: "g > 0"
      and mem: "(a, b) \<in> set (class_pass n g r')"
      and cp_len: "length (class_positions n g r') > 0"
  shows "a \<notin> set (class_positions n g r) \<and> b \<notin> set (class_positions n g r)"
proof -
  from mem obtain i j where ij: "(i, j) \<in> set (ins_sched_idx (length (class_positions n g r') - 1))"
                        and ab: "a = class_positions n g r' ! i" "b = class_positions n g r' ! j"
    unfolding class_pass_def by auto
  from ins_sched_idx_shape[OF ij] have b1: "i < length (class_positions n g r') - 1" and b2: "j = Suc i" by auto
  have ia: "i < length (class_positions n g r')" using b1 by simp
  have ja: "j < length (class_positions n g r')" using b1 b2 by simp
  have ma: "a mod g = r'" using ab(1) ia class_positions_mem by blast
  have mb: "b mod g = r'" using ab(2) ja class_positions_mem by blast
  have "\<And>p. p \<in> set (class_positions n g r) \<Longrightarrow> p mod g = r"
    using class_positions_mod by blast
  thus ?thesis using ma mb \<open>r' \<noteq> r\<close> by metis
qed


lemma foreign_passes_untouched:
  assumes g0: "g > 0" and r: "r < g"
      and nr: "r \<notin> set rs" and sub: "set rs \<subseteq> {0..<g}"
      and i: "i \<in> set (class_positions n g r)"
  shows "run_pass (concat (map (class_pass n g) rs)) y ! i = y ! i"
  using nr sub
proof (induct rs arbitrary: y)
  case Nil thus ?case by (simp add: run_pass_def)
next
  case (Cons r0 rs)
  have r0: "r0 \<noteq> r" "r0 < g" using Cons.prems by auto
  have avoid: "\<forall>(a,b) \<in> set (class_pass n g r0). a \<noteq> i \<and> b \<noteq> i"
  proof (intro ballI, clarify)
    fix a b assume mem: "(a, b) \<in> set (class_pass n g r0)"
    show "a \<noteq> i \<and> b \<noteq> i"
    proof (cases "0 < length (class_positions n g r0)")
      case True
      from class_pass_avoids[OF r0(1) r r0(2) g0 mem True]
      show ?thesis using i by auto
    next
      case False
      hence "class_pass n g r0 = []"
        unfolding class_pass_def by (simp add: ins_sched_idx_def)
      thus ?thesis using mem by simp
    qed
  qed
  have step: "run_pass (class_pass n g r0) y ! i = y ! i"
    by (rule run_pass_untouched[OF avoid])
  have unfold: "run_pass (concat (map (class_pass n g) (r0 # rs))) y
              = run_pass (concat (map (class_pass n g) rs)) (run_pass (class_pass n g r0) y)"
    by (simp add: run_pass_append2)
  have ih: "run_pass (concat (map (class_pass n g) rs)) (run_pass (class_pass n g r0) y) ! i
          = run_pass (class_pass n g r0) y ! i"
    using Cons.hyps Cons.prems by auto
  show ?case unfolding unfold using ih step by simp
qed

theorem phase_run_sorts:
  assumes core: "single_pass_insert" and g0: "g > 0"
  shows "phase_sorts_classes (phase_run g n) n g"
  unfolding phase_sorts_classes_def
proof (intro allI impI)
  fix x :: "bool list" and r assume lx: "length x = n" and r: "r < g"
  let ?cp = "class_positions n g r"
  have dst: "distinct ?cp" unfolding class_positions_def by simp
  have rng_n: "\<forall>i \<in> set ?cp. i < n" using class_positions_mod by blast
  \<comment> \<open>split the residue list around r\<close>
  have split1: "[0..<g] = [0..<r] @ [r..<g]"
    using r by (metis le_add_diff_inverse le_less upt_add_eq_append zero_le)
  have split2: "[r..<g] = r # [Suc r..<g]" using r by (simp add: upt_conv_Cons)
  have sched_split: "phase_schedule g n
      = concat (map (class_pass n g) [0..<r]) @ class_pass n g r @ concat (map (class_pass n g) [Suc r..<g])"
    unfolding phase_schedule_def by (simp add: split1 split2)
  define y0 where "y0 = run_pass (concat (map (class_pass n g) [0..<r])) x"
  define y1 where "y1 = run_pass (class_pass n g r) y0"
  define y2 where "y2 = run_pass (concat (map (class_pass n g) [Suc r..<g])) y1"
  have run_split: "phase_run g n x = y2"
    unfolding phase_run_def sched_split y0_def y1_def y2_def
    by (simp add: run_pass_append2)
  have ly0: "length y0 = n" unfolding y0_def using lx by (simp add: run_pass_length)
  have ly1: "length y1 = n" unfolding y1_def using ly0 by (simp add: run_pass_length)
  \<comment> \<open>foreign segments leave class-r positions verbatim\<close>
  have pre_inv: "\<And>i. i \<in> set ?cp \<Longrightarrow> y0 ! i = x ! i"
    unfolding y0_def
    by (rule foreign_passes_untouched[OF g0 r]) (use r in auto)
  have post_inv: "\<And>i. i \<in> set ?cp \<Longrightarrow> y2 ! i = y1 ! i"
    unfolding y2_def
    by (rule foreign_passes_untouched[OF g0 r]) (use r in auto)
  \<comment> \<open>own pass transports to the abstract schedule on extracted values\<close>
  have rng_y0: "\<forall>i \<in> set ?cp. i < length y0" using rng_n ly0 by simp
  have sched_ok: "\<forall>(a,b) \<in> set (ins_sched_idx (length ?cp - 1)).
                    a < length ?cp \<and> b < length ?cp \<and> a \<noteq> b"
  proof (intro ballI, clarify)
    fix a b assume "(a, b) \<in> set (ins_sched_idx (length ?cp - 1))"
    from ins_sched_idx_shape[OF this] show "a < length ?cp \<and> b < length ?cp \<and> a \<noteq> b"
      by auto
  qed
  have cp_def_eq: "class_pass n g r = map (\<lambda>(a,b). (?cp!a, ?cp!b)) (ins_sched_idx (length ?cp - 1))"
    unfolding class_pass_def by simp
  have transport: "map (\<lambda>i. y1 ! i) ?cp = run_pass (ins_sched_idx (length ?cp - 1)) (map (\<lambda>i. y0 ! i) ?cp)"
    unfolding y1_def cp_def_eq
    by (rule run_pass_extract[OF dst rng_y0 sched_ok])
  \<comment> \<open>the abstract schedule sorts the extracted values\<close>
  have sorted_y1: "sorted (map (\<lambda>i. y1 ! i) ?cp)"
  proof (cases "?cp = []")
    case True thus ?thesis using transport by (simp add: run_pass_def)
  next
    case False
    have lv: "Suc (length ?cp - 1) = length (map (\<lambda>i. y0 ! i) ?cp)"
      using False by simp
    have "sorted (run_pass (ins_sched_idx (length ?cp - 1)) (map (\<lambda>i. y0 ! i) ?cp))"
      by (rule ins_sched_sorts[OF core lv])
    thus ?thesis using transport by simp
  qed
  \<comment> \<open>splice: the phase output's class values = y1's class values\<close>
  have final: "map (\<lambda>i. phase_run g n x ! i) ?cp = map (\<lambda>i. y1 ! i) ?cp"
  proof (rule map_cong[OF refl])
    fix i assume "i \<in> set ?cp"
    thus "phase_run g n x ! i = y1 ! i"
      unfolding run_split by (rule post_inv)
  qed
  have "map (\<lambda>i. phase_run g n x ! i) ?cp = map (\<lambda>i. y1 ! i) ?cp" by (rule final)
  hence "sorted (map (\<lambda>i. phase_run g n x ! i) ?cp) = sorted (map (\<lambda>i. y1 ! i) ?cp)"
    by (rule arg_cong)
  thus "sorted (map (\<lambda>i. phase_run g n x ! i) ?cp)"
    using sorted_y1 by simp
qed

subsection \<open>(3b) CLOSED: phase_run_sorts unconditional + the membership capstone discharged (Iyun)\<close>

text \<open>With single_pass_insert now proved (single_pass_insert_holds), phase_run_sorts is UNCONDITIONAL.\<close>
theorem phase_run_sorts_uncond:
  assumes "g > 0"
  shows "phase_sorts_classes (phase_run g n) n g"
  by (rule phase_run_sorts[OF single_pass_insert_holds assms])

text \<open>[prose: RUNTIME-FAITHFULNESS-PROOF.md \<section>1 (membership derivation)]
      THE MEMBERSHIP DERIVATION, CLOSED END TO END: for a divisibility-chain-through-2 network (gs = pre @ [2,1],
      div_chain gs), every wire of the ACTUAL network net_run gs n is within_run_symmetric mod 2 -- UNCONDITIONALLY,
      with no open hypotheses. The sorts2 hypothesis of the concrete capstone is discharged by phase_run_sorts_uncond
      at g = 2.\<close>
theorem network_within_run_symmetric_final:
  fixes gs pre :: "nat list" and n i k :: nat
  assumes chain: "div_chain gs" and shape: "gs = pre @ [2, 1]" and cut: "k \<le> n"
  shows "within_run_symmetric (wire_of (net_run gs n) n i) k 2"
  by (rule network_within_run_symmetric_concrete[OF chain shape phase_run_sorts_uncond[of 2 n] cut]) simp

end
