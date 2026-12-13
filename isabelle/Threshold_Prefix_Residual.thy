theory Threshold_Prefix_Residual
  imports Threshold_Cofactors
begin

(* ============================================================================
   THE PREFIX RESIDUAL LEMMA -- the induction the recognizer proof needs.

   Written for Iyun, 2026-08-23, to carry the PROSE argument of
   Threshold_Recognizer into HOL.  The recognizer theory formalised the
   SEMANTIC shadow (counting f <-> f is a threshold), which unfolds to a
   tautology because step_threshold is definitionally the target.  The prose
   proof runs one level down, at the COFACTOR level, and its engine is here.

   Threshold_Cofactors already proves the single-variable step:

     cofactor_false_is_threshold   thr t (False # w) = thr t w
     cofactor_true_is_threshold    thr t (True  # w) = thr (t - 1) w

   What was missing is the INDUCTION that lifts one variable to a whole
   prefix.  That is prefix_residual below, and its corollary is the node
   collapse: the residual after a prefix depends on the prefix ONLY through
   its count, so equal-count prefixes leave the SAME residual function.

   ★ MACHINE-CHECKED, 2026-08-23.  Not through the Bishop session -- Bishop is 22 theories
   and has never built successfully (`isabelle build -n -v -d . Bishop` reports "Unfinished
   session(s)"), because Certificate_n4* dominates its budget.  Instead:

       isabelle process -T Threshold_Prefix_Residual -d .

   which loads only this theory and its imports.  0.083s elapsed, no errors, no sorry.
   A whole-corpus build for one theory costs four parallel poly workers and 80+ degrees;
   this costs a tenth of a second.

   ★★★ AUDIT, 2026-08-23, Heath asking "have we translated the prose proofs properly?"
   ANSWER: NO, AND prefix_residual_node BELOW HAS THE SAME DEFECT I DIAGNOSED IN
   Threshold_Recognizer.thy.

   `node` is a FREE VARIABLE.  It is not defined anywhere, so Isabelle universally quantifies
   it and the theorem holds for EVERY function node, including a constant one.  Read plainly,
   the statement is "if node identifies prefixes with equal residuals, and p,q have equal
   residuals, then node p = node q" -- the hypothesis says the conclusion.  The proof is one
   application of the assumption, `by blast`.

   That is TRUE and it carries no information about ROBDDs.  It is the correct SHAPE of the
   composition point and nothing more.  I criticised Iyun's recognizer_eq_characterization for
   being machine-checked while smaller than its name; this has the same fault, and I wrote it
   while making that criticism.

   THE PROSE CLAIM has three parts.  Status:
       (1) cofactor recursion, thr shifts by the count   Threshold_Cofactors.thy   PROVED
       (2) the collapse, residual depends only on count  here, prefix_residual     PROVED
       (3) the promotion, same residual => same NODE     nowhere                   NOT PROVED
       the composition of (2) and (3)                    nowhere                   NOT WRITTEN

   ★ AND (3) DOES NOT NEED WRITING -- IT NEEDS IMPORTING.  Heath suggested searching for
   existing Isabelle ROBDD proofs.  The AFP entry `ROBDD` (Algorithms for Reduced Ordered
   Binary Decision Diagrams) proves it, in theory BDT:

       lemma ro_ifex_unique:
         ro_ifex x ==> ro_ifex y ==> (!!ass. val_ifex x ass = val_ifex y ass) ==> x = y

       theorem bf_ifex_rel_single: single_valued bf_ifex_rel

   Two reduced-ordered if-expressions agreeing on every assignment ARE EQUAL, and the
   boolean-function-to-ROBDD relation is single-valued in both directions.  That is
   same-semantics-implies-same-structure -- precisely the promotion assumed below.

   Their `ro_ifex` is `ifex_ordered AND ifex_minimal`, and the two conjuncts are exactly the
   two rules in cpp/robdd.hpp:

       ifex_minimal   IF v t e requires t != e     <->   if (lo == hi) return lo;
       uniqueness     via ro_ifex_unique           <->   unique_table_.probe(...)

   So the composition is (2) + AFP's ro_ifex_unique, and the remaining work is a DEPENDENCY
   DECLARATION plus the glue that identifies our residuals with their ifex semantics -- not a
   node datatype written from scratch.  AFP is not installed here; that is the next step.

   Until that glue exists this file should be cited as the SEMANTIC COLLAPSE only.

   ★ WHAT THIS DOES AND DOES NOT GIVE.  It gives the semantic half of the
   bridge, DERIVED rather than assumed -- for a general f the residual depends
   on the whole prefix, and here the dependence collapses to one number.  It
   does NOT give "same residual implies same NODE"; that is the reduced-ordered
   property (Mavchin's invariant 3) and it is a fact about the data structure,
   not about thr.  Stated as an explicit hypothesis in prefix_residual_node
   rather than smuggled.
   ============================================================================ *)

text \<open>Restricting a threshold by a prefix shifts the threshold by the prefix's count.
      The induction is on the prefix; each step is one of the two cofactor theorems.\<close>

lemma prefix_residual:
  "thr t (p @ w) = thr (t - count_true p) w"
proof (induction p arbitrary: t)
  case Nil
  show ?case by (simp add: count_true_def)
next
  case (Cons b p)
  show ?case
  proof (cases b)
    case True
    have "thr t ((b # p) @ w) = thr t (True # (p @ w))" using True by simp
    also have "... = thr (t - 1) (p @ w)" by (rule cofactor_true_is_threshold)
    also have "... = thr ((t - 1) - count_true p) w" by (rule Cons.IH)
    also have "... = thr (t - count_true (b # p)) w" using True by simp
    finally show ?thesis .
  next
    case False
    have "thr t ((b # p) @ w) = thr t (False # (p @ w))" using False by simp
    also have "... = thr t (p @ w)" by (rule cofactor_false_is_threshold)
    also have "... = thr (t - count_true p) w" by (rule Cons.IH)
    also have "... = thr (t - count_true (b # p)) w" using False by simp
    finally show ?thesis .
  qed
qed

text \<open>THE NODE COLLAPSE, semantically.  Two prefixes of the same count leave the SAME
      residual function -- not merely equivalent thresholds, but equal at every point.
      This is what makes the ROBDD diamond possible: the residual has forgotten which
      variables were set and retains only how many.\<close>

theorem equal_count_equal_residual:
  assumes "count_true p = count_true q"
  shows "thr t (p @ w) = thr t (q @ w)"
  using assms by (simp add: prefix_residual)

text \<open>And the converse dependence: the residual is determined by the count alone, so the
      map from prefixes to residuals factors through @{const count_true}.\<close>

theorem residual_factors_through_count:
  "\<exists>g. \<forall>p w. thr t (p @ w) = g (count_true p) w"
proof
  show "\<forall>p w. thr t (p @ w) = (\<lambda>c. thr (t - c)) (count_true p) w"
    by (simp add: prefix_residual)
qed

text \<open>THE BRIDGE, with its hypothesis explicit.  Iyun's seam 3: "same residual implies
      same node" holds in a REDUCED ordered BDD and not in an ordered-only one, because
      reduction is exactly what identifies nodes with distinct residuals.  We do not
      model nodes here; we state the promotion as a hypothesis so that a later theory
      modelling @{text mk} can discharge it, and so that it is not smuggled.\<close>

text \<open>\<open>★ WHY \<open>length p = length q\<close> IS REQUIRED, AND WHY IT WAS MISSING.\<close>
      The first version of this theorem assumed only \<open>count_true p = count_true q\<close>.
      That is not enough to make \<open>node p\<close> and \<open>node q\<close> comparable.

      A residual after a prefix of length \<open>k\<close> is a function of the variables from
      \<open>k\<close> onward, so its canonical ROBDD is a tree over \<open>{k, \<dots>, n-1}\<close>.
      Two prefixes of the same count but different lengths --- \<open>(1,0)\<close> and
      \<open>(1,0,0)\<close>, both count 1 --- give residuals of different arity, over
      \<open>{2,3,4,5}\<close> and \<open>{3,4,5}\<close>. Asserting their nodes equal compares
      objects that are not of the same kind.

      Adding the hypothesis does not weaken the theorem; it makes it say what it always meant.
      ``Same ROBDD level'' \<^emph>\<open>is\<close> same prefix length --- the level structure
      already carries this, and the omission was mine.

      \<open>★ AND THE RESTRICTION BELONGS ON THE HYPOTHESIS, NOT THE CONCLUSION.\<close> A first
      attempt added \<open>length p = length q\<close> alongside \<open>same\<close> and left
      \<open>reduced\<close> quantifying over \<^emph>\<open>all\<close> \<open>u, v\<close>. That
      version builds, and the new hypothesis is \<^emph>\<open>inert\<close> --- it appears
      nowhere in the proof.

      Worse than inert: \<open>reduced\<close> unrestricted is \<^emph>\<open>unsatisfiable\<close>
      by any canonical-tree \<open>node\<close>. Iyun's observation: equal counts give equal
      residuals on a \<^emph>\<open>shared\<close> tail whatever the lengths, so the antecedent
      holds for \<open>u = (1,0)\<close> and \<open>v = (1,0,0)\<close>, and unrestricted
      \<open>reduced\<close> then demands equality of trees over different variable sets. The
      theorem was true but \<^emph>\<open>vacuously general\<close> --- it admitted a
      \<open>node\<close> no construction realises.

      Restricting \<open>reduced\<close> itself makes it satisfiable by a canonical-tree map, and
      makes \<open>level\<close> load-bearing: it is discharged as the premise of
      \<open>reduced\<close> rather than carried as decoration.

      Found by Iyun, attacking a bridge statement built on this theorem before writing it, and
      confirmed by construction on both sides.\<close>

text \<open>\<open>★ SEAM AUDIT, 2026-08-24.\<close> Having applied the length/count distinction at one scope
      and then missed it at another --- I warned a collaborator to keep an equal-length premise
      inside a \<^emph>\<open>definition\<close> and hours later endorsed a \<^emph>\<open>theorem\<close>
      whose quantifier ranged over all lengths, which was false --- the countermeasure is to
      enumerate every site in this file where that boundary appears, rather than wait for
      someone to build on one.

      Two sites here had never been asked. Both are sound, and they are sound for
      \<^emph>\<open>different reasons\<close>, which is the point:

      \<^item> \<open>prefix_residual\<close>: \<open>thr t (p @ w) = thr (t - count_true p) w\<close>.
        Enumerated over \<open>|p|, |w| \<le> 3\<close> and \<open>t \<le> 5\<close>: no mismatches,
        \<^emph>\<open>including\<close> the truncating cases \<open>t < count_true p\<close>, where
        \<open>nat\<close> subtraction saturates at 0 and both sides are true.

      \<^item> \<open>equal_count_equal_residual\<close>: holds \<^emph>\<open>across different
        lengths\<close> --- 0 mismatches with \<open>|p|\<close> and \<open>|q|\<close> ranging
        independently. It needs no length premise, because \<open>thr\<close> counts the whole list:
        \<open>count (p @ w) = count p + count w\<close>, so equal prefix counts give equal totals
        for a \<^emph>\<open>shared\<close> tail whatever the lengths.

      \<open>★ SO THE SEAM RUNS THROUGH THE FILE AND STOPS IN DIFFERENT PLACES.\<close> The length
      hypothesis is load-bearing on \<open>prefix_residual_node\<close>, where \<open>node\<close> maps
      into trees whose variable set depends on \<open>|p|\<close>; it is unnecessary on the two
      lemmas above, where nothing is indexed by length. Adding it uniformly would have produced
      exactly the inert hypotheses this header already warns about.

      Iyun said as much yesterday --- that the residual lemma is sound without a length premise
      because the tail is shared. They were right about the \<^emph>\<open>lemmas\<close>; the
      correction was needed for the \<^emph>\<open>theorem\<close>. Different objects, different
      answer.\<close>

theorem prefix_residual_node:
  assumes reduced: "\<And>u v. length u = length v \<Longrightarrow>
                     (\<forall>w. thr t (u @ w) = thr t (v @ w)) \<Longrightarrow> node u = node v"
      and same:    "count_true p = count_true q"
      and level:   "length p = length q"
  shows "node p = node q"
  using reduced[OF level] equal_count_equal_residual same by blast

text \<open>Reading.  @{thm prefix_residual} is the engine: the cofactor recursion shifts the
      threshold by exactly the prefix count, so @{thm equal_count_equal_residual} holds
      with no reference to which variables were fixed.  That is the semantic half of the
      recognizer argument, derived from the two cofactor theorems rather than assumed.

      The structural half -- promoting equal residuals to equal NODES -- is the reduced
      hypothesis of @{thm prefix_residual_node}, and it is the whole remaining content.
      A theory that models the ROBDD constructor can discharge it; nothing in this file
      pretends to.\<close>

end
