theory Chain_Lemmas
  imports Main
begin

text \<open>In a nat list where each element (from the second) divides its predecessor, the last element divides the
      element k steps before it. Downward induction on the distance k.\<close>

lemma last_dvd_at_dist:
  fixes hs :: "nat list"
  assumes "\<forall>i < length hs - 1. hs ! Suc i dvd hs ! i"
  shows "k \<le> length hs - 1 \<Longrightarrow> hs ! (length hs - 1) dvd hs ! (length hs - 1 - k)"
proof (induct k)
  case 0 show ?case by simp
next
  case (Suc k)
  let ?p = "length hs - 1 - Suc k"
  have plt: "?p < length hs - 1" using Suc.prems by linarith
  have adj: "hs ! Suc ?p dvd hs ! ?p" using assms plt by simp
  have sp: "Suc ?p = length hs - 1 - k" using Suc.prems by simp
  have "hs ! (length hs - 1) dvd hs ! (Suc ?p)" using Suc.hyps Suc.prems sp by simp
  from dvd_trans[OF this adj] show ?case .
qed

lemma chain_last_dvd_all:
  fixes hs :: "nat list"
  assumes "\<forall>i < length hs - 1. hs ! Suc i dvd hs ! i" and "i < length hs"
  shows "hs ! (length hs - 1) dvd hs ! i"
proof -
  have ki: "length hs - 1 - (length hs - 1 - i) = i" using assms(2) by simp
  show ?thesis using last_dvd_at_dist[OF assms(1), of "length hs - 1 - i"] ki by simp
qed

lemma div_chain_prefix_all_even:
  fixes hs :: "nat list"
  assumes "\<forall>i < length hs - 1. hs ! Suc i dvd hs ! i" and "hs \<noteq> []" and "last hs = 2"
  shows "\<forall>g\<in>set hs. 2 dvd g"
proof
  fix g assume "g \<in> set hs"
  then obtain i where i: "i < length hs" and gi: "g = hs ! i" by (metis in_set_conv_nth)
  have "hs ! (length hs - 1) dvd hs ! i" using chain_last_dvd_all[OF assms(1) i] .
  moreover have "hs ! (length hs - 1) = 2" using assms(2,3) by (simp add: last_conv_nth)
  ultimately show "2 dvd g" using gi by simp
qed

text \<open>A sorted bool list ending in False is all False (its filter of Trues is empty).\<close>
lemma sorted_bool_last_False_all_False:
  assumes "sorted (xs @ [False])"
  shows "filter (\<lambda>b. b) xs = []"
proof -
  have "\<forall>i < length xs. \<not> xs ! i"
  proof (intro allI impI)
    fix i assume i: "i < length xs"
    have "i \<le> length xs" and "length xs < length (xs @ [False])" using i by auto
    hence le: "(xs @ [False]) ! i \<le> (xs @ [False]) ! (length xs)"
      using assms sorted_iff_nth_mono by blast
    have "(xs @ [False]) ! i = xs ! i" using i by (simp add: nth_append)
    moreover have "(xs @ [False]) ! (length xs) = False" by (simp add: nth_append)
    ultimately show "\<not> xs ! i" using le by simp
  qed
  hence "\<forall>x \<in> set xs. \<not> x" by (metis in_set_conv_nth)
  thus ?thesis by (simp add: filter_empty_conv)
qed

end
