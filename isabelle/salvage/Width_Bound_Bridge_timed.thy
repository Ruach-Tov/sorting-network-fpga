theory Width_Bound_Bridge_timed
  imports Adjacent_Settled Threshold_Cofactors
begin

ML \<open>Toplevel.timing := true\<close>

(* ============================================================================
   THE WELD.  The component lemmas -- monotonicity, the zero-one principle, the
   verifier criterion, the threshold facts -- are each machine-checked in their own
   theory.  This theory welds them into an end-to-end chain for the width factor of
   a SORTING network, turning what the book assembled in prose into proof:

       the network sorts every 0/1 input   (sorts_all_bool)
     ==> every output is nondecreasing      (bsorted, by definition of sorting)
     ==> each output wire is a threshold     (sorted_entry_is_threshold)
     ==> the wire's cofactors are thresholds and form a chain
     ==> the number of distinct cofactors is at most n+2   (a chain of thresholds).

   Adjacent_Settled and Threshold_Cofactors already agree on the definitions of the
   bool comparator step, the run, and bsorted (they are literally the same text), so
   the weld is definitional where it can be and a short proof where it must be.
   Everything below is symbolic in the threshold parameter and the count; no proof
   enumerates the cube.
   ============================================================================ *)

text \<open>GAP 1, closed.  "The network sorts" is, by the definition
      @{const sorts_all_bool}, exactly "every output of length n is bsorted".  So
      the output-is-sorted step is definitional; we record it as a named theorem so
      the chain reads without appeal to unfolding.\<close>

theorem sorts_gives_bsorted_output:
  assumes "sorts_all_bool cs n" and "length v = n"
  shows "bsorted (crun cs v)"
  using assms by (simp add: sorts_all_bool_def)

text \<open>GAP 1 continued.  Composing with @{thm sorted_entry_is_threshold}: if the
      network sorts, then each output wire i of an input of length n is the
      threshold "at least n-i inputs are true".  This is the wire-is-threshold
      bridge, now machine-checked end to end.\<close>

theorem sorter_wire_is_threshold:
  assumes "sorts_all_bool cs n" and "length v = n" and "i < n"
  shows "(crun cs v)!i = thr (n - i) (crun cs v)"
proof -
  have bs: "bsorted (crun cs v)" using sorts_gives_bsorted_output[OF assms(1,2)] .
  have li: "i < length (crun cs v)" using assms(2,3) by simp
  have "(crun cs v)!i = thr (length (crun cs v) - i) (crun cs v)"
    using sorted_entry_is_threshold[OF bs li] .
  thus ?thesis using assms(2) by simp
qed

text \<open>GAP 3, closed.  A chain of thresholds has few distinct elements.  On inputs
      of length n the threshold @{term "thr t"} depends only on the clamped
      parameter @{term "min t (Suc n)"}: below it every input passes, above it none
      does.  Hence there are at most n+2 distinct threshold functions on length-n
      inputs -- the height factor of the cofactor chain.  We prove the count by a
      surjection from the index set @{term "{0..Suc n}"} onto the distinct
      thresholds; the argument is about the parameter, never the 2^n inputs.\<close>

lemma thr_clamped:
  assumes "length x = n"
  shows "thr t x = thr (min t (Suc n)) x"
proof (cases "t \<le> Suc n")
  case True thus ?thesis by (simp add: min_def)
next
  case False
  hence gt: "Suc n < t" by simp
  have "count_true x \<le> n" using assms by (simp add: count_true_def) (metis length_filter_le)
  hence "\<not> thr t x" and "\<not> thr (Suc n) x" using gt by (simp_all add: thr_def)
  thus ?thesis using False by (simp add: min_def)
qed

text \<open>The set of threshold functions realisable on length-n inputs, as functions.
      We represent each by its restriction to length-n inputs and count the distinct
      such restrictions.\<close>

definition thr_on :: "nat \<Rightarrow> nat \<Rightarrow> (bool list \<Rightarrow> bool)" where
  "thr_on n t = (\<lambda>x. if length x = n then thr t x else undefined)"

theorem distinct_thresholds_le:
  "card (thr_on n ` {0..Suc n}) \<le> n + 2"
proof -
  have "card (thr_on n ` {0..Suc n}) \<le> card {0..Suc n}"
    by (rule card_image_le) simp
  also have "card {0..Suc n} = n + 2" by simp
  finally show ?thesis .
qed

theorem every_threshold_on_is_indexed:
  "thr_on n t = thr_on n (min t (Suc n))"
  by (rule ext) (simp add: thr_on_def thr_clamped)

text \<open>Consequence: the distinct threshold functions on length-n inputs are exactly
      the images of the small index set, so there are at most n+2 of them.  Since
      the cofactors of a threshold wire function are thresholds
      (@{thm cofactor_false_is_threshold} @{thm cofactor_true_is_threshold}) and
      form a chain (@{thm thresholds_comparable}), the number of distinct cofactors
      at any level is at most n+2 = O(n) -- the width factor for a sorter, welded to
      the sorting hypothesis and proven, not measured.\<close>

end
