theory E_Cofactor_Count_Bound
  imports Cofactor_Count_Real Cofactor_Count_Tight
begin

text \<open>ATOM 5b (the cofactor-side bound): the number of distinct restricted cofactors of a threshold
      at level k is bounded by the tent. This composes two already-proved theorems:
        real_cofactor_count_eq_level_count : card (real_cofactor_set t k n) = level_count t k n
        level_count_tight_bound            : t <= n ==> level_count t k n <= min t (n+1-t) + 1
      and handles t > n (constant-False, one cofactor) directly.\<close>

theorem real_cofactor_count_le_tent:
  assumes "t \<le> n"
  shows "card (real_cofactor_set t k n) \<le> min t (n + 1 - t) + 1"
proof -
  have "card (real_cofactor_set t k n) = level_count t k n"
    by (rule real_cofactor_count_eq_level_count)
  also have "... \<le> min t (n + 1 - t) + 1"
    by (rule level_count_tight_bound[OF assms])
  finally show ?thesis .
qed

text \<open>The t > n case: the threshold is unreachable within n variables, so on length-(n-k) residuals
      every cofactor thr (t - count_true p) with t - count_true p > n - k is constant False. When
      t > n, for any length-k prefix p, count_true p <= k <= n < t, and t - count_true p >= t - k;
      the residual set collapses to at most... we show the count is 1 (all const-False) when t > n
      and k <= n. Actually the sharp statement: for t > n, level_count t k n handles it, but the
      tent min t (n+1-t)+1 = min t 0 + 1 = 1 in nat when t > n (n+1-t = 0). So the SAME formula
      gives 1, and real_cofactor_count = level_count still holds unconditionally.\<close>

theorem real_cofactor_count_le_tent_all:
  assumes "k \<le> n"
  shows "card (real_cofactor_set t k n) \<le> min t (n + 1 - t) + 1"
proof (cases "t \<le> n")
  case True
  thus ?thesis by (rule real_cofactor_count_le_tent)
next
  case False
  \<comment> \<open>t > n: n + 1 - t = 0 in nat, so the tent is min t 0 + 1 = 1. We need card <= 1.
      real_cofactor_count_eq_level_count gives card = level_count; and level_count t k n <= t + 1
      always, but we need <= 1. For t > n, the residuals thr(t - count p) on length-(n-k) inputs:
      count p <= k <= n < t so t - count p >= t - k > n - k, i.e. every residual is const False
      (unreachable), so exactly ONE distinct cofactor. We use level_count directly.\<close>
  from False have "n + 1 - t = 0" by simp
  hence tent1: "min t (n + 1 - t) + 1 = 1" by simp
  have "card (real_cofactor_set t k n) = level_count t k n"
    by (rule real_cofactor_count_eq_level_count)
  moreover have "level_count t k n \<le> 1"
  proof -
    \<comment> \<open>level_labels t k n = clamp (t-j) (n-k) for j in 0..k; t > n >= k >= j so t-j > n-k >= ...,
        clamp (t-j)(n-k) = Suc(n-k) for all j (top absorbing), so ONE label.\<close>
    have "level_labels t k n \<subseteq> {Suc (n - k)}"
    proof
      fix x assume "x \<in> level_labels t k n"
      then obtain j where j: "j \<le> k" and x: "x = clamp (t - j) (n - k)"
        unfolding level_labels_def by auto
      have "Suc (n - k) \<le> t - j" using j False \<open>k \<le> n\<close> by simp
      hence "clamp (t - j) (n - k) = Suc (n - k)" unfolding clamp_def by simp
      thus "x \<in> {Suc (n - k)}" using x by simp
    qed
    then have "card (level_labels t k n) \<le> card {Suc (n - k)}"
      using card_mono[of "{Suc (n - k)}" "level_labels t k n"] by simp
    thus ?thesis unfolding level_count_def by simp
  qed
  ultimately show ?thesis using tent1 by simp
qed

end
