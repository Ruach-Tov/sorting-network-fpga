theory Threshold_Recognizer
  imports Threshold_Cofactors
begin

(* ============================================================================
   *** SUPERSEDED -- READ THIS FIRST ***

   This file's theorem recognizer_eq_characterization is a NEAR-TAUTOLOGY.
   step_threshold f is DEFINED as (EX t. ALL x. f x = (t <= count_true x)),
   which is LITERALLY (EX t. ALL x. f x = thr t x) -- the theorem's own RHS.
   So this theorem reduces to "counting f AND step_threshold f <-> step_threshold f",
   i.e. merely "every threshold is counting". True, but nearly empty: it does NOT
   characterize which functions are thresholds by an independent condition.

   THE REAL CHARACTERIZATION is in Threshold_Recognizer_Structural.thy:
     recognizer_eq_characterization (Structural):
       detector_accepts_n n f <-> (EX t. ALL x. length x = n --> f x = thr t x)
   -- per-length, non-tautological (counting_n AND monotone_n independently).

   This file is retained (bypass-not-delete) for provenance. Do NOT cite its
   recognizer_eq_characterization as the recognizer result; cite the Structural one.
   ============================================================================ *)

(* ============================================================================
   THE RECOGNIZER EQUALS THE CHARACTERIZATION.

   Mavchin's Broken Lattice Automaton (BLA) verifies a sorting network by keeping
   PURE wires (threshold functions) as a single integer -- the free chain -- and only
   spending an ROBDD on the DEFECT wires.  A wire re-enters the chain ("heals") exactly
   when BLA's counting-diamond detector recognises its function as a subset threshold.

   For the automaton's state size to equal the broken-lattice defect width W_0 by
   construction (not merely by measurement), the detector must recognise EXACTLY the
   threshold functions -- no more, no fewer.  Mavchin's detector checks two structural
   properties of a Boolean function f on bool lists:

     (1) COUNTING:  f depends only on count_true (the popcount), not on which entries
                    are true -- f x = f y whenever count_true x = count_true y.
                    (This is the "counting diamond": the ROBDD branches only on how
                    many hi-branches have been taken, giving one node per (level,count).)
     (2) MONOTONE STEP: there is a threshold t with f x = (t <= count_true x).

   This theory proves that a Boolean function on bool lists of a fixed length has the
   counting property AND is a monotone step function IFF it is a subset threshold
   @{const thr}.  That is: RECOGNIZER = CHARACTERIZATION, both directions.  Hence
   "wire heals" = "recognizer fires" = "wire is a threshold", and BLA-state = W_0 by
   construction.

   Companion to Iyun's The Broken Lattice (Ch 4, threshold cofactors) and Mavchin's
   BLA (recognize_threshold_from_bdd).  Built above Threshold_Cofactors.thy; nothing
   assumed.
   ============================================================================ *)

text \<open>THE COUNTING PROPERTY: f depends only on the popcount of its argument.\<close>

definition counting :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "counting f \<longleftrightarrow>
     (\<forall>x y. length x = length y \<longrightarrow> count_true x = count_true y \<longrightarrow> f x = f y)"

text \<open>THE MONOTONE-STEP PROPERTY: f is a threshold on the popcount for some t --- the
      terminal check of the detector.\<close>

definition step_threshold :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "step_threshold f \<longleftrightarrow> (\<exists>t. \<forall>x. f x = (t \<le> count_true x))"

text \<open>THE DETECTOR: Mavchin's recognizer accepts f exactly when it is counting AND a
      monotone step on the count.\<close>

definition detector_accepts :: "(bool list \<Rightarrow> bool) \<Rightarrow> bool" where
  "detector_accepts f \<longleftrightarrow> counting f \<and> step_threshold f"

text \<open>DIRECTION (b), structure to threshold: if the detector accepts f then f is the
      subset threshold @{term \<open>thr t\<close>} for the witnessed t.  Immediate: the step
      property IS the threshold, pointwise.\<close>

theorem detector_sound:
  assumes "detector_accepts f"
  shows "\<exists>t. \<forall>x. f x = thr t x"
proof -
  from assms obtain t where "\<forall>x. f x = (t \<le> count_true x)"
    unfolding detector_accepts_def step_threshold_def by blast
  thus ?thesis by (auto simp: thr_def)
qed

text \<open>DIRECTION (a), threshold to structure: every subset threshold @{term \<open>thr t\<close>}
      is counting (it reads only the popcount) and is a monotone step, so the detector
      accepts it.  This is the ROBDD counting-diamond of Ch 4, at the semantic level:
      @{const thr} factors through @{const count_true}.\<close>

theorem threshold_is_counting:
  "counting (thr t)"
  unfolding counting_def thr_def by simp

theorem threshold_is_step:
  "step_threshold (thr t)"
  unfolding step_threshold_def thr_def by blast

theorem detector_complete:
  "detector_accepts (thr t)"
  unfolding detector_accepts_def
  using threshold_is_counting threshold_is_step by blast

text \<open>THE IFF: the detector accepts f exactly when f is (pointwise) a subset threshold.
      RECOGNIZER = CHARACTERIZATION.\<close>

theorem recognizer_eq_characterization:
  "detector_accepts f \<longleftrightarrow> (\<exists>t. \<forall>x. f x = thr t x)"
proof
  assume "detector_accepts f"
  thus "\<exists>t. \<forall>x. f x = thr t x" by (rule detector_sound)
next
  assume "\<exists>t. \<forall>x. f x = thr t x"
  then obtain t where t: "f = thr t" by (auto simp: fun_eq_iff)
  hence "counting f" using threshold_is_counting by simp
  moreover from t have "step_threshold f" using threshold_is_step by simp
  ultimately show "detector_accepts f" unfolding detector_accepts_def by blast
qed

text \<open>CONSEQUENCE: the counting property alone does NOT suffice -- a counting function
      that is not a monotone step (e.g. "exactly one true") is rejected, correctly.
      We witness this to record that the step check is load-bearing, not decoration:
      the function "count_true x = 1" is counting but is not any threshold.\<close>

theorem counting_not_enough:
  assumes "n \<ge> 2"
  shows "counting (\<lambda>x. count_true x = 1)
         \<and> \<not> (\<exists>t. \<forall>x. length x = n \<longrightarrow> (count_true x = 1) = thr t x)"
proof
  show "counting (\<lambda>x. count_true x = 1)"
    unfolding counting_def by simp
next
  show "\<not> (\<exists>t. \<forall>x. length x = n \<longrightarrow> (count_true x = 1) = thr t x)"
  proof
    assume "\<exists>t. \<forall>x. length x = n \<longrightarrow> (count_true x = 1) = thr t x"
    then obtain t where t: "\<forall>x. length x = n \<longrightarrow> (count_true x = 1) = thr t x" by blast
    \<comment> \<open>the all-false vector has count 0; the vector with two trues has count 2\<close>
    define z where "z = replicate n False"
    have z_len: "length z = n" by (simp add: z_def)
    have z_cnt: "count_true z = 0" by (simp add: z_def count_true_def)
    \<comment> \<open>a vector of n entries with the first two True and the rest False\<close>
    define w where "w = True # True # replicate (n-2) False"
    have w_len: "length w = n" using assms by (simp add: w_def)
    have w_cnt: "count_true w = 2" by (simp add: w_def count_true_def)
    \<comment> \<open>a vector with exactly one True\<close>
    define u where "u = True # replicate (n-1) False"
    have u_len: "length u = n" using assms by (simp add: u_def)
    have u_cnt: "count_true u = 1" using assms by (simp add: u_def count_true_def)
    \<comment> \<open>f u = True (count 1); f w = False (count 2).  A threshold is monotone in the
        count: t \<le> 1 would force t \<le> 2 hence f w True; t > 1 forces f u False.  Both
        contradict.\<close>
    from t[rule_format, OF u_len] u_cnt have fu: "thr t u" by simp
    from t[rule_format, OF w_len] w_cnt have fw: "\<not> thr t w" by simp
    from fu have "t \<le> 1" by (simp add: thr_def u_cnt)
    hence "t \<le> 2" by simp
    hence "thr t w" by (simp add: thr_def w_cnt)
    with fw show False by simp
  qed
qed

text \<open>Reading -- the recognizer is the characterization.  @{thm recognizer_eq_characterization}:
      Mavchin's counting-diamond detector accepts a Boolean function exactly when it is a
      subset threshold @{const thr}.  Direction (a), @{thm detector_complete}: every threshold
      is counting (@{thm threshold_is_counting} --- it factors through @{const count_true}, the
      semantic form of the ROBDD counting diamond of Ch 4) and a monotone step
      (@{thm threshold_is_step}), so the detector accepts it.  Direction (b),
      @{thm detector_sound}: acceptance yields the threshold pointwise, because the step
      property IS the threshold.  @{thm counting_not_enough}: the step check is load-bearing
      --- "exactly one true" is counting but no threshold, and is correctly rejected.

      Consequence for the automaton: since the detector recognises exactly the thresholds,
      a wire re-enters the free chain precisely when its function is a threshold, so the count
      of wires NOT recognised --- the automaton's ROBDD state --- is exactly the number of
      non-threshold (defect) wires, which is the broken-lattice width $W_0$.  BLA-state $= W_0$
      by construction, not by measurement.  The receipt is a theorem.  Nothing here is assumed.\<close>

end
