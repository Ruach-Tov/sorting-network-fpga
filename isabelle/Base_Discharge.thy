theory Base_Discharge
  imports Pair_Symmetric_Invariant
begin

text \<open>THE BASE-DISCHARGE (Bocher; Heath directed the full Claim-2 close).

      The state entering a gap-g phase of a ratio-2 step is
      count-factoring at modulus 2g — discharging the loosest-hypothesis
      base of phase_fold_preserves_pair for the concrete network. Chain:
      (C) mod-m preservation through any phase whose gap m divides;
      (A/B) completion sortedness => wire = threshold of its class
      count (sorted_position_is_threshold + count_res_eq_class_count).\<close>

subsection \<open>(C): general mod-m preservation\<close>

lemma run_pass_pres_count_mixed:
  assumes "\<forall>(a,b)\<in>set cs. a mod m = b mod m \<and> a < length x \<and> b < length x \<and> a \<noteq> b"
  shows "count_res m r' (run_pass cs x) = count_res m r' x
       \<and> length (run_pass cs x) = length x"
  using assms unfolding run_pass_def
proof (induct cs arbitrary: x)
  case Nil show ?case by simp
next
  case (Cons c cs)
  obtain a b where c: "c = (a, b)" by (cases c)
  have ab: "a mod m = b mod m" "a < length x" "b < length x" "a \<noteq> b"
    using Cons.prems c by auto
  have step: "count_res m r' (cas1 a b x) = count_res m r' x"
    by (rule cas1_preserves_count_res[OF ab(2) ab(3) ab(4) ab(1)])
  have lstep: "length (cas1 a b x) = length x" by (simp add: cas1_def)
  have rest: "\<forall>(a,b)\<in>set cs. a mod m = b mod m \<and> a < length (cas1 a b x) \<and> b < length (cas1 a b x) \<and> a \<noteq> b"
    using Cons.prems lstep by auto
  \<comment> \<open>careful: the bound vars shadow; restate via lstep rewriting\<close>
  have rest': "\<forall>(a',b')\<in>set cs. a' mod m = b' mod m \<and> a' < length (cas1 a b x) \<and> b' < length (cas1 a b x) \<and> a' \<noteq> b'"
    using Cons.prems lstep by auto
  from Cons.hyps[OF rest'] step lstep
  show ?case unfolding c by simp
qed

lemma phase_run_preserves_mod_m:
  assumes dvd: "m dvd g0" and m0: "m > 0" and g00: "g0 > 0" and lx: "length x = n"
  shows "count_res m r' (phase_run g0 n x) = count_res m r' x"
proof -
  have all_ok: "\<forall>(a,b)\<in>set (phase_schedule g0 n). a mod m = b mod m \<and> a < length x \<and> b < length x \<and> a \<noteq> b"
  proof (clarify)
    fix a b assume mem: "(a,b) \<in> set (phase_schedule g0 n)"
    from phase_schedule_class_pair[OF g00 mem]
    have cls: "a mod g0 = b mod g0" and an: "a < n" and bn: "b < n" and ab: "a \<noteq> b" by auto
    have "a mod m = b mod m" using cls dvd
      by (metis mod_mod_cancel)
    thus "a mod m = b mod m \<and> a < length x \<and> b < length x \<and> a \<noteq> b"
      using an bn ab lx by simp
  qed
  from run_pass_pres_count_mixed[OF all_ok]
  show ?thesis unfolding phase_run_def by simp
qed


subsection \<open>(A/B): sorted-class states factor through the class count\<close>

text \<open>If a state's mod-G class values are sorted (the completion
      contract) and its class counts equal the input's (preservation),
      then each wire is a THRESHOLD of its own class count of the
      input — the count-factoring base at its sharpest. This is the
      sorted_position_is_threshold + count_res_eq_class_count
      composition, aimed at one wire.\<close>

lemma sorted_state_wire_threshold:
  assumes lS: "length S = n"
      and sorted_r: "sorted (map (\<lambda>j. S ! j) (class_positions n G r))"
      and i: "i < n" and ir: "i mod G = r"
      and q: "q < length (class_positions n G r)"
      and iq: "class_positions n G r ! q = i"
  shows "S ! i = (length (class_positions n G r) - q \<le> count_res G r S)"
proof -
  let ?cp = "class_positions n G r"
  let ?vals = "map (\<lambda>j. S ! j) ?cp"
  have vq: "?vals ! q = S ! i" using q iq by simp
  have lv: "length ?vals = length ?cp" by simp
  have thr: "?vals ! q = (length ?vals - q \<le> count_true ?vals)"
    by (rule sorted_position_is_threshold[OF sorted_r]) (simp add: q)
  have cnt: "count_true ?vals = count_res G r S"
    using count_res_eq_class_count[of G r S] lS by simp
  show ?thesis using vq thr cnt lv by simp
qed


subsection \<open>net_run preservation at any dividing modulus\<close>

lemma net_run_preserves_mod_m:
  assumes dvd_all: "\<forall>g0 \<in> set gs. m dvd g0 \<and> g0 > 0"
      and m0: "m > 0" and lx: "length x = n"
  shows "count_res m r' (net_run gs n x) = count_res m r' x"
  using dvd_all lx unfolding net_run_def
proof (induct gs arbitrary: x)
  case Nil show ?case by simp
next
  case (Cons g0 gs)
  have g0d: "m dvd g0" and g00: "g0 > 0" using Cons.prems(1) by auto
  have tl: "\<forall>g \<in> set gs. m dvd g \<and> g > 0" using Cons.prems(1) by simp
  have stepp: "count_res m r' (phase_run g0 n x) = count_res m r' x"
    by (rule phase_run_preserves_mod_m[OF g0d m0 g00 Cons.prems(2)])
  have stepl: "length (phase_run g0 n x) = n"
    using Cons.prems(2) by (simp add: phase_run_length)
  have "count_res m r' (foldl (\<lambda>s g. phase_run g n s) x (g0 # gs))
      = count_res m r' (foldl (\<lambda>s g. phase_run g n s) (phase_run g0 n x) gs)" by simp
  also have "\<dots> = count_res m r' (phase_run g0 n x)"
    using Cons.hyps[OF tl stepl] .
  also have "\<dots> = count_res m r' x" by (rule stepp)
  finally show ?case .
qed


subsection \<open>THE BASE-DISCHARGE: entering-state of a ratio-2 step is count-factoring\<close>

text \<open>The concrete theorem: for a network prefix gs' = pre' @ [G] whose
      gaps are all divisible by G, the state net_run gs' n is
      count-factoring at modulus G — each wire i is a threshold of
      count_res G (i mod G) of the INPUT. This discharges
      phase_fold_preserves_pair's base (guard + factor) with G = 2g for
      the next phase g = G/2 (the ratio-2 step). Sortedness comes from
      the final G-phase (phase_run_sorts_uncond); preservation from
      net_run_preserves_mod_m + phase_run_preserves_mod_m.\<close>

theorem entering_state_count_factoring:
  assumes shape: "gs' = pre' @ [G]"
      and dvd_all: "\<forall>g0 \<in> set gs'. G dvd g0 \<and> g0 > 0"
      and G0: "G > 0"
      and i: "i < n"
      and lx: "length x = n" and ly: "length y = n"
      and ceq: "count_res G (i mod G) x = count_res G (i mod G) y"
  shows "wire_of (net_run gs' n) n i x = wire_of (net_run gs' n) n i y"
proof -
  let ?F = "net_run gs' n"
  let ?r = "i mod G"
  let ?cp = "class_positions n G ?r"
  \<comment> \<open>i sits somewhere in its class-position list\<close>
  have imem: "i \<in> set ?cp" unfolding class_positions_def using i by simp
  then obtain q where q: "q < length ?cp" and iq: "?cp ! q = i"
    by (meson in_set_conv_nth)
  \<comment> \<open>the state decomposes: last phase is G\<close>
  have decomp: "\<And>z. ?F z = phase_run G n (net_run pre' n z)"
    unfolding shape by (rule net_run_snoc)
  \<comment> \<open>class values of the state are sorted (the G-phase sorts them)\<close>
  have sorts: "phase_sorts_classes (phase_run G n) n G"
    by (rule phase_run_sorts_uncond[OF G0])
  have rG: "?r < G" using G0 by simp
  have sorted_x: "sorted (map (\<lambda>j. ?F x ! j) ?cp)"
  proof -
    have l1: "length (net_run pre' n x) = n" using lx by (simp add: net_run_length)
    have "sorted (map (\<lambda>j. phase_run G n (net_run pre' n x) ! j) ?cp)"
      using sorts l1 rG unfolding phase_sorts_classes_def by blast
    thus ?thesis using decomp by simp
  qed
  have sorted_y: "sorted (map (\<lambda>j. ?F y ! j) ?cp)"
  proof -
    have l1: "length (net_run pre' n y) = n" using ly by (simp add: net_run_length)
    have "sorted (map (\<lambda>j. phase_run G n (net_run pre' n y) ! j) ?cp)"
      using sorts l1 rG unfolding phase_sorts_classes_def by blast
    thus ?thesis using decomp by simp
  qed
  \<comment> \<open>state class counts = input class counts\<close>
  have pres_x: "count_res G ?r (?F x) = count_res G ?r x"
    by (rule net_run_preserves_mod_m[OF dvd_all G0 lx])
  have pres_y: "count_res G ?r (?F y) = count_res G ?r y"
    by (rule net_run_preserves_mod_m[OF dvd_all G0 ly])
  \<comment> \<open>each wire is the SAME threshold of the SAME (preserved) count\<close>
  have lFx: "length (?F x) = n" using lx by (simp add: net_run_length)
  have lFy: "length (?F y) = n" using ly by (simp add: net_run_length)
  have tx: "?F x ! i = (length ?cp - q \<le> count_res G ?r (?F x))"
    by (rule sorted_state_wire_threshold[OF lFx sorted_x i refl q iq])
  have ty: "?F y ! i = (length ?cp - q \<le> count_res G ?r (?F y))"
    by (rule sorted_state_wire_threshold[OF lFy sorted_y i refl q iq])
  have "?F x ! i = ?F y ! i"
    using tx ty pres_x pres_y ceq by simp
  thus ?thesis unfolding wire_of_def using lx ly by simp
qed


subsection \<open>Comparator count: the schedule is polynomially short\<close>

lemma ins_sched_idx_length: "length (ins_sched_idx m) = (\<Sum>i<m. Suc i)"
  unfolding ins_sched_idx_def
  by (induct m) (auto simp: length_concat comp_def
      atLeast_upt[symmetric] sum.lessThan_Suc)

lemma ins_sched_idx_length_le: "length (ins_sched_idx m) \<le> m * m"
proof -
  have "(\<Sum>i<m. Suc i) \<le> (\<Sum>i<m. m)"
    by (rule sum_mono) auto
  also have "\<dots> = m * m" by simp
  finally show ?thesis by (simp add: ins_sched_idx_length)
qed

lemma class_pass_length_le:
  "length (class_pass n g r) \<le> n * n"
proof -
  have lcp: "length (class_positions n g r) \<le> n"
    unfolding class_positions_def
    by (metis diff_zero length_filter_le length_upt)
  have "length (class_pass n g r) = length (ins_sched_idx (length (class_positions n g r) - 1))"
    unfolding class_pass_def by simp
  also have "\<dots> \<le> (length (class_positions n g r) - 1) * (length (class_positions n g r) - 1)"
    by (rule ins_sched_idx_length_le)
  also have "\<dots> \<le> n * n"
    using lcp by (intro mult_le_mono) auto
  finally show ?thesis .
qed

lemma phase_schedule_length_le:
  "length (phase_schedule g n) \<le> g * (n * n)"
proof -
  have "length (phase_schedule g n) = (\<Sum>r\<leftarrow>[0..<g]. length (class_pass n g r))"
    unfolding phase_schedule_def by (simp add: length_concat comp_def)
  also have "\<dots> \<le> (\<Sum>r\<leftarrow>[0..<g]. n * n)"
    by (rule sum_list_mono) (auto simp: class_pass_length_le)
  also have "\<dots> = g * (n * n)" by (simp add: sum_list_triv)
  finally show ?thesis .
qed

end