theory E_Canonicity_Distinct
  imports E_Prefix_Restriction
begin

text \<open>ATOM 4 (canonicity distinctness): two prefixes give the SAME restricted subtree iff their
      cofactors agree everywhere. Since restrict_prefix produces ro subtrees (atom 2) whose val is
      the cofactor (atom 3), ro_ifex_unique gives: distinct restricted subtrees <-> distinct cofactor
      functions. So the number of distinct restricted subtrees at level k = the number of distinct
      cofactor functions.

      We phrase it as: the map (prefix -> restricted subtree) and the map (prefix -> cofactor function)
      have the SAME kernel, so their images have the same cardinality.\<close>

lemma restrict_prefix_eq_iff_cofactor_eq:
  assumes "ro_ifex b"
  shows "restrict_prefix b p k = restrict_prefix b q k
         \<longleftrightarrow> (\<forall>ass. val_ifex b (override ass p k) = val_ifex b (override ass q k))"
proof
  assume eq: "restrict_prefix b p k = restrict_prefix b q k"
  show "\<forall>ass. val_ifex b (override ass p k) = val_ifex b (override ass q k)"
  proof
    fix ass
    have "val_ifex b (override ass p k) = val_ifex (restrict_prefix b p k) ass"
      by (rule restrict_prefix_val[OF assms, symmetric])
    also have "... = val_ifex (restrict_prefix b q k) ass" using eq by simp
    also have "... = val_ifex b (override ass q k)" by (rule restrict_prefix_val[OF assms])
    finally show "val_ifex b (override ass p k) = val_ifex b (override ass q k)" .
  qed
next
  assume "\<forall>ass. val_ifex b (override ass p k) = val_ifex b (override ass q k)"
  hence val_eq: "\<And>ass. val_ifex (restrict_prefix b p k) ass = val_ifex (restrict_prefix b q k) ass"
    using restrict_prefix_val[OF assms] by simp
  have rp: "ro_ifex (restrict_prefix b p k)" and rq: "ro_ifex (restrict_prefix b q k)"
    using assms restrict_prefix_ro by simp_all
  show "restrict_prefix b p k = restrict_prefix b q k"
    by (rule ro_ifex_unique[OF rp rq val_eq])
qed

end
