theory E_Prefix_Restriction
  imports BDT
begin

fun restrict_prefix :: "nat ifex \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat ifex" where
  "restrict_prefix b p 0 = b"
| "restrict_prefix b p (Suc k) = restrict_top (restrict_prefix b p k) k (p k)"

lemma restrict_prefix_ordered:
  "ifex_ordered b \<Longrightarrow> ifex_ordered (restrict_prefix b p k)"
  by (induction k) (simp_all add: restrict_top_ifex_ordered_invar)

lemma restrict_prefix_minimal:
  "ifex_minimal b \<Longrightarrow> ifex_minimal (restrict_prefix b p k)"
  by (induction k) (simp_all add: restrict_top_ifex_minimal_invar)

lemma restrict_prefix_ro:
  "ro_ifex b \<Longrightarrow> ro_ifex (restrict_prefix b p k)"
  using restrict_prefix_ordered restrict_prefix_minimal by simp

text \<open>atom 1 (cofactor bridge, val side), re-stated here.\<close>
lemma restrict_top_val_at_top:
  assumes "ro_ifex b" and "\<forall>w \<in> ifex_var_set b. v \<le> w"
  shows "val_ifex (restrict_top b v x) ass = val_ifex b (ass(v := x))"
proof (cases b)
  case Trueif thus ?thesis by simp
next
  case Falseif thus ?thesis by simp
next
  case (IF w t e)
  from IF assms(2) have vw: "v \<le> w" by simp
  from roifex_set_var_subtree[OF assms(1) IF]
  have strip: "val_ifex b (ass(w := True)) = val_ifex t ass"
              "val_ifex b (ass(w := False)) = val_ifex e ass" .
  show ?thesis
  proof (cases "v = w")
    case True
    have "val_ifex (restrict_top b v x) ass = val_ifex (if x then t else e) ass" using IF True by simp
    also have "... = val_ifex b (ass(v := x))" using strip True by (cases x) simp_all
    finally show ?thesis .
  next
    case False
    with vw have "v < w" by simp
    have ord: "ifex_ordered b" using assms(1) by simp
    have "v \<notin> ifex_var_set b"
    proof
      assume "v \<in> ifex_var_set b"
      with IF have "v = w \<or> v \<in> ifex_var_set t \<union> ifex_var_set e" by auto
      thus False
      proof
        assume "v = w" thus False using \<open>v < w\<close> by simp
      next
        assume "v \<in> ifex_var_set t \<union> ifex_var_set e"
        hence "w < v" using ord IF by auto
        thus False using \<open>v < w\<close> by simp
      qed
    qed
    hence "val_ifex b (ass(v := x)) = val_ifex b ass" by (rule ifex_var_noinfluence)
    moreover have "restrict_top b v x = b" using IF False by simp
    ultimately show ?thesis by simp
  qed
qed

text \<open>atom 2b (min-var floor).\<close>
lemma restrict_prefix_vars_ge:
  assumes "ifex_ordered b"
  shows "\<forall>v \<in> ifex_var_set (restrict_prefix b p k). v \<ge> k"
  using assms
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  let ?b' = "restrict_prefix b p k"
  have IH: "\<forall>v \<in> ifex_var_set ?b'. v \<ge> k" using Suc by simp
  have ord': "ifex_ordered ?b'" using assms restrict_prefix_ordered by simp
  show ?case
  proof
    fix v assume "v \<in> ifex_var_set (restrict_prefix b p (Suc k))"
    hence vin: "v \<in> ifex_var_set (restrict_top ?b' k (p k))" by simp
    show "v \<ge> Suc k"
    proof (cases ?b')
      case Trueif thus ?thesis using vin by simp
    next
      case Falseif thus ?thesis using vin by simp
    next
      case (IF w t e)
      show ?thesis
      proof (cases "w = k")
        case True
        from IF True have "restrict_top ?b' k (p k) = (if p k then t else e)" by simp
        moreover from IF ord' have "\<forall>u \<in> ifex_var_set t \<union> ifex_var_set e. w < u" by simp
        ultimately have "v > w" using vin True by (cases "p k") auto
        thus ?thesis using True by simp
      next
        case False
        from IF False have "restrict_top ?b' k (p k) = ?b'" by simp
        hence "v \<in> ifex_var_set ?b'" using vin by simp
        hence "v \<ge> k" using IH by simp
        moreover have "v \<noteq> k"
        proof
          assume "v = k"
          have "w \<ge> k" using IF IH by simp
          with False have "w > k" by simp
          from \<open>v \<in> ifex_var_set ?b'\<close> IF have "v = w \<or> v \<in> ifex_var_set t \<union> ifex_var_set e" by auto
          thus False
          proof
            assume "v = w" thus False using \<open>w > k\<close> \<open>v = k\<close> by simp
          next
            assume "v \<in> ifex_var_set t \<union> ifex_var_set e"
            hence "w < v" using IF ord' by simp
            thus False using \<open>w > k\<close> \<open>v = k\<close> by simp
          qed
        qed
        ultimately show ?thesis by simp
      qed
    qed
  qed
qed

text \<open>ATOM 3 (the cofactor chain): val of the prefix-restricted tree = val of the original on the
      assignment overridden by p on [0..<k]. Chains atom 1 at each step, using atom 2b to supply
      atom 1's hypothesis (the restricted variable k is <= all remaining vars).\<close>

definition override :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> bool)" where
  "override ass p k = (\<lambda>i. if i < k then p i else ass i)"

lemma restrict_prefix_val:
  assumes "ro_ifex b"
  shows "val_ifex (restrict_prefix b p k) ass = val_ifex b (override ass p k)"
  using assms
proof (induction k arbitrary: ass)
  case 0
  show ?case by (simp add: override_def)
next
  case (Suc k)
  let ?b' = "restrict_prefix b p k"
  have ro': "ro_ifex ?b'" using assms restrict_prefix_ro by simp
  have ordb: "ifex_ordered b" using assms by simp
  have floor: "\<forall>w \<in> ifex_var_set ?b'. k \<le> w" using restrict_prefix_vars_ge[OF ordb] by simp
  have ov: "override (ass(k := p k)) p k = override ass p (Suc k)"
  proof (rule ext)
    fix i
    show "override (ass(k := p k)) p k i = override ass p (Suc k) i"
      by (cases "i < k"; cases "i = k") (auto simp: override_def)
  qed
  have "val_ifex (restrict_prefix b p (Suc k)) ass = val_ifex (restrict_top ?b' k (p k)) ass" by simp
  also have "... = val_ifex ?b' (ass(k := p k))"
    by (rule restrict_top_val_at_top[OF ro' floor])
  also have "... = val_ifex b (override (ass(k := p k)) p k)"
    using Suc.IH[of "ass(k := p k)"] assms by (simp add: fun_upd_def)
  also have "... = val_ifex b (override ass p (Suc k))" using ov by simp
  finally show ?case .
qed

end
