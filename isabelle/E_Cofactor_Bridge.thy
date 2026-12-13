theory E_Cofactor_Bridge
  imports BDT
begin

text \<open>E ATOM 1 (cofactor bridge, val side): for a reduced-ordered tree, restricting a variable v
      that is <= every variable present acts as the cofactor at v:
      val_ifex (restrict_top b v x) ass = val_ifex b (ass(v := x)).
      Three cases: LEAF (identity, common path); IF top = v (strip, roifex_set_var_subtree);
      IF top > v (v not in tree, identity + ifex_var_noinfluence -- the collapsed/skipped case).\<close>

lemma restrict_top_val_at_top:
  assumes "ro_ifex b"
      and "\<forall>w \<in> ifex_var_set b. v \<le> w"
  shows "val_ifex (restrict_top b v x) ass = val_ifex b (ass(v := x))"
proof (cases b)
  case Trueif
  then show ?thesis by simp
next
  case Falseif
  then show ?thesis by simp
next
  case (IF w t e)
  from IF assms(2) have vw: "v \<le> w" by simp
  from roifex_set_var_subtree[OF assms(1) IF]
  have strip: "val_ifex b (ass(w := True)) = val_ifex t ass"
              "val_ifex b (ass(w := False)) = val_ifex e ass" .
  show ?thesis
  proof (cases "v = w")
    case True
    have "val_ifex (restrict_top b v x) ass = val_ifex (if x then t else e) ass"
      using IF True by simp
    also have "... = val_ifex b (ass(v := x))"
      using strip True by (cases x) simp_all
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

end
