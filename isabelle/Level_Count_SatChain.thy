theory Level_Count_SatChain
  imports Cofactor_Count_Tight Saturating_Chain
begin

text \<open>THE SATCHAIN CONNECTION (E assembly step 1, easiest): level_count (Tight, nat) equals the
      Saturating_Chain clamp_chain_count (int). This plugs the mapping-power abstraction into E:
      level_count is the nat instance of clamp_chain_count, so the exact interval count
      clamp(t,m) - clamp(t-k,m) + 1 is available, and level_count / the tent become SATCHAIN
      corollaries.

      Tight:   clamp s m = max 0 (min s (Suc m))        [nat]  level_labels = (%j. clamp (t-j) (n-k)) ` {..k}
      SATCHAIN: clamp m s = max 0 (min s (m + 1))        [int]  clamp_chain_count = clamp m t - clamp m (t-k) + 1

      The nat clamp of (t - j) [nat subtraction, truncates at 0] equals nat of the int clamp of (t - int j)
      [int subtraction, may go negative] because truncation and the clamp's bottom absorbing end AGREE
      (Mavdil's boundary elimination: k>t sends both to 0).\<close>

text \<open>The nat clamp equals nat-of-int-clamp on the chain arguments.\<close>
lemma clamp_nat_eq_int:
  "int (Cofactor_Count_Tight.clamp (t - j) m) = Saturating_Chain.clamp (int m) (int t - int j)"
  unfolding Cofactor_Count_Tight.clamp_def Saturating_Chain.clamp_def
  by simp

text \<open>The nat level_labels image = nat of the int clamp-chain image.\<close>
lemma level_labels_eq_int_image:
  "int ` level_labels t k n = (\<lambda>j. Saturating_Chain.clamp (int (n-k)) (int t - int j)) ` {0..k}"
proof -
  have "{..k} = {0..k}" by auto
  hence "int ` level_labels t k n
       = int ` ((\<lambda>j. Cofactor_Count_Tight.clamp (t - j) (n - k)) ` {0..k})"
    unfolding level_labels_def by simp
  also have "... = (\<lambda>j. int (Cofactor_Count_Tight.clamp (t - j) (n - k))) ` {0..k}"
    by (simp add: image_image)
  also have "... = (\<lambda>j. Saturating_Chain.clamp (int (n-k)) (int t - int j)) ` {0..k}"
    by (simp add: clamp_nat_eq_int)
  finally show ?thesis .
qed

text \<open>level_count = the clamp-chain count (int), via card of the injective-int image.\<close>
theorem level_count_eq_clamp_chain_count:
  "int (level_count t k n)
     = Saturating_Chain.clamp (int (n-k)) (int t) - Saturating_Chain.clamp (int (n-k)) (int t - int k) + 1"
proof -
  have "int (level_count t k n) = int (card (level_labels t k n))"
    unfolding level_count_def ..
  also have "... = int (card (int ` level_labels t k n))"
    by (simp add: card_image inj_on_def)
  also have "... = int (card ((\<lambda>j. Saturating_Chain.clamp (int (n-k)) (int t - int j)) ` {0..k}))"
    by (simp add: level_labels_eq_int_image)
  also have "... = Saturating_Chain.clamp (int (n-k)) (int t)
                   - Saturating_Chain.clamp (int (n-k)) (int t - int k) + 1"
    by (rule clamp_chain_count) simp
  finally show ?thesis .
qed

end
