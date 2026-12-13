theory Existence_via_ifex_ite
  imports BDT
begin

theorem shannon_total_ifex:
  fixes f :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" and n :: nat
  assumes "\<And>ass ass'. (\<forall>v<n. ass v = ass' v) \<Longrightarrow> f ass = f ass'"
  shows "\<exists>b. (f, b) \<in> bf_ifex_rel"
  using assms
proof (induction n arbitrary: f)
  case 0
  have "\<And>ass ass'. f ass = f ass'" using 0 by blast
  hence "f = (\<lambda>_. True) \<or> f = (\<lambda>_. False)" by (metis (full_types))
  thus ?case using bf_ifex_rel_consts by auto
next
  case (Suc n)
  define fT where "fT = (\<lambda>ass. f (ass(n := True)))"
  define fF where "fF = (\<lambda>ass. f (ass(n := False)))"
  have supT: "\<And>ass ass'. (\<forall>v<n. ass v = ass' v) \<Longrightarrow> fT ass = fT ass'"
  proof -
    fix ass ass' :: "nat \<Rightarrow> bool"
    assume "\<forall>v<n. ass v = ass' v"
    hence "\<forall>v<Suc n. (ass(n := True)) v = (ass'(n := True)) v" by (simp add: less_Suc_eq)
    thus "fT ass = fT ass'" unfolding fT_def using Suc.prems by blast
  qed
  then obtain bT where bT: "(fT, bT) \<in> bf_ifex_rel" using Suc.IH by blast
  have supF: "\<And>ass ass'. (\<forall>v<n. ass v = ass' v) \<Longrightarrow> fF ass = fF ass'"
  proof -
    fix ass ass' :: "nat \<Rightarrow> bool"
    assume "\<forall>v<n. ass v = ass' v"
    hence "\<forall>v<Suc n. (ass(n := False)) v = (ass'(n := False)) v" by (simp add: less_Suc_eq)
    thus "fF ass = fF ass'" unfolding fF_def using Suc.prems by blast
  qed
  then obtain bF where bF: "(fF, bF) \<in> bf_ifex_rel" using Suc.IH by blast
  have lit: "(bf_lit n, IFC n Trueif Falseif) \<in> bf_ifex_rel" by (rule bf_ifex_rel_lit)
  have "(bf_ite (bf_lit n) fT fF, ifex_ite (IFC n Trueif Falseif) bT bF) \<in> bf_ifex_rel"
    using ifex_ite_rel_bf[OF lit bT bF] .
  moreover have "f = bf_ite (bf_lit n) fT fF"
  proof (rule ext)
    fix ass :: "nat \<Rightarrow> bool"
    show "f ass = bf_ite (bf_lit n) fT fF ass"
      unfolding bf_ite_def bf_lit_def fT_def fF_def
      by (cases "ass n") (simp_all add: fun_upd_idem)
  qed
  ultimately show ?case by auto
qed

end
