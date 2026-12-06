module

public import ProofProject.FiveNodeCompletionTransverseSign

@[expose] public section


/-!
# Scalar absorption for the recurrence

Once the fixed-sheet quadratic curvature and the external first derivatives
have been identified, Taylor's formula leaves exactly the four error terms
displayed in the transverse sign condition. This module performs the final small-tail absorption.
It has no geometric hypotheses: those belong in the actual
five-node chart calculation which supplies `hrecur`.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

/-- The precise scalar absorption in the five-node estimates. -/
theorem eventually_fiveNode_transverse_strict_decrement_of_TransverseSign
    {q d a E zeta : ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K)
    (ha : Tendsto a atTop (nhds 0))
    (hE : Tendsto E atTop (nhds 0))
    (hzeta : Tendsto zeta atTop (nhds 0))
    (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hEnonneg : ∀ᶠ n in atTop, 0 ≤ E n)
    (hrecur : ∀ᶠ n in atTop,
      q (n + 1) - q n ≤
        -c * (d n * a n ^ 2 + E n) +
          K * (d n * |a n| ^ 3 + |a n| * E n + E n ^ 2 +
            |zeta n| * E n)) :
    ∀ᶠ n in atTop,
      q (n + 1) - q n ≤ -(c / 2) * (d n * a n ^ 2 + E n) := by
  have haAbs : Tendsto (fun n ↦ |a n|) atTop (nhds 0) := by
    simpa using ha.abs
  have hzetaAbs : Tendsto (fun n ↦ |zeta n|) atTop (nhds 0) := by
    simpa using hzeta.abs
  have hsmallA : ∀ᶠ n in atTop, K * |a n| ≤ c / 8 := by
    have ht : Tendsto (fun n ↦ K * |a n|) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul haAbs
    exact (ht.eventually (eventually_lt_nhds (by linarith))).mono
      fun _ hn ↦ hn.le
  have hsmallE : ∀ᶠ n in atTop, K * E n ≤ c / 8 := by
    have ht : Tendsto (fun n ↦ K * E n) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hE
    exact (ht.eventually (eventually_lt_nhds (by linarith))).mono
      fun _ hn ↦ hn.le
  have hsmallZeta : ∀ᶠ n in atTop, K * |zeta n| ≤ c / 8 := by
    have ht : Tendsto (fun n ↦ K * |zeta n|) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hzetaAbs
    exact (ht.eventually (eventually_lt_nhds (by linarith))).mono
      fun _ hn ↦ hn.le
  filter_upwards [hd, hEnonneg, hrecur, hsmallA, hsmallE, hsmallZeta]
    with n hdn hEn hn hAn hEsmall hZn
  have ha2 : 0 ≤ a n ^ 2 := sq_nonneg _
  have hradial :
      K * (d n * |a n| ^ 3) ≤ (c / 8) * (d n * a n ^ 2) := by
    have habsSq : |a n| ^ 2 = a n ^ 2 := sq_abs _
    calc
      K * (d n * |a n| ^ 3) =
          (K * |a n|) * (d n * a n ^ 2) := by
        rw [show |a n| ^ 3 = |a n| * |a n| ^ 2 by ring, habsSq]
        ring
      _ ≤ (c / 8) * (d n * a n ^ 2) :=
        mul_le_mul_of_nonneg_right hAn (mul_nonneg hdn ha2)
  have haE : K * (|a n| * E n) ≤ (c / 8) * E n := by
    calc
      K * (|a n| * E n) = (K * |a n|) * E n := by ring
      _ ≤ (c / 8) * E n := mul_le_mul_of_nonneg_right hAn hEn
  have hEE : K * E n ^ 2 ≤ (c / 8) * E n := by
    calc
      K * E n ^ 2 = (K * E n) * E n := by ring
      _ ≤ (c / 8) * E n := mul_le_mul_of_nonneg_right hEsmall hEn
  have hzE : K * (|zeta n| * E n) ≤ (c / 8) * E n := by
    calc
      K * (|zeta n| * E n) = (K * |zeta n|) * E n := by ring
      _ ≤ (c / 8) * E n := mul_le_mul_of_nonneg_right hZn hEn
  have herror :
      K * (d n * |a n| ^ 3 + |a n| * E n + E n ^ 2 +
        |zeta n| * E n) ≤
      (c / 8) * (d n * a n ^ 2) + 3 * (c / 8) * E n := by
    calc
      K * (d n * |a n| ^ 3 + |a n| * E n + E n ^ 2 +
          |zeta n| * E n) =
        K * (d n * |a n| ^ 3) + K * (|a n| * E n) +
          K * E n ^ 2 + K * (|zeta n| * E n) := by ring
      _ ≤ (c / 8) * (d n * a n ^ 2) + (c / 8) * E n +
          (c / 8) * E n + (c / 8) * E n :=
        add_le_add (add_le_add (add_le_add hradial haE) hEE) hzE
      _ = (c / 8) * (d n * a n ^ 2) + 3 * (c / 8) * E n := by ring
  have hbudget :
      (c / 8) * (d n * a n ^ 2) + 3 * (c / 8) * E n ≤
        (c / 2) * (d n * a n ^ 2 + E n) := by
    nlinarith [mul_nonneg hdn ha2]
  linarith [herror.trans hbudget]

/-- The decrement, together with completion convergence `q → 0`, gives
the eventual adapted-coordinate sign used in the multiplier cocycle. -/
theorem eventually_nonneg_fiveNode_transverse_of_TransverseSign
    {q d a E zeta : ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K)
    (hq : Tendsto q atTop (nhds 0))
    (ha : Tendsto a atTop (nhds 0))
    (hE : Tendsto E atTop (nhds 0))
    (hzeta : Tendsto zeta atTop (nhds 0))
    (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hEnonneg : ∀ᶠ n in atTop, 0 ≤ E n)
    (hrecur : ∀ᶠ n in atTop,
      q (n + 1) - q n ≤
        -c * (d n * a n ^ 2 + E n) +
          K * (d n * |a n| ^ 3 + |a n| * E n + E n ^ 2 +
            |zeta n| * E n)) :
    ∀ᶠ n in atTop, 0 ≤ q n := by
  have hstrict := eventually_fiveNode_transverse_strict_decrement_of_TransverseSign
    hc hK ha hE hzeta hd hEnonneg hrecur
  have hdec : ∀ᶠ n in atTop, q (n + 1) ≤ q n := by
    filter_upwards [hstrict, hd, hEnonneg] with n hn hdn hEn
    have hbudget : 0 ≤ d n * a n ^ 2 + E n :=
      add_nonneg (mul_nonneg hdn (sq_nonneg _)) hEn
    have hcoef : 0 ≤ c / 2 := div_nonneg hc.le (by norm_num)
    have hproduct : 0 ≤ (c / 2) * (d n * a n ^ 2 + E n) :=
      mul_nonneg hcoef hbudget
    linarith
  exact eventually_nonneg_of_tendsto_zero_of_eventually_succ_le q hq hdec

end

end ProofProject
