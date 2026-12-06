module

public import ProofProject.SixNodeSignedRootIncrement

@[expose] public section


/-!
# Stability of the two separated six-node roots

The two roots of the recovered monic quadratic live in disjoint fixed
spectral intervals.  Evaluating one quadratic at a labelled root of another
therefore controls the displacement of that root with the fixed middle-gap
constant.  This is the elementary perturbation bridge needed when the
completion-face trajectory is only a summable pseudo-orbit.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- The lower labelled root is Lipschitz in the residual evaluation, with
constant given by the separation from the upper-root interval. -/
theorem gap_mul_abs_lowerRoot_sub_le_abs_eval_sub
    {K L : Polynomial ℝ} {rho sigma rho' sigma' lowerHi upperLo : ℝ}
    (hgap : 0 < upperLo - lowerHi)
    (hrho : rho ≤ lowerHi) (hsigma' : upperLo ≤ sigma')
    (hK : K = (X - C rho) * (X - C sigma))
    (hL : L = (X - C rho') * (X - C sigma')) :
    (upperLo - lowerHi) * |rho' - rho| ≤
      |L.eval rho - K.eval rho| := by
  have hlowerUpper : lowerHi ≤ upperLo := (sub_pos.mp hgap).le
  have hsep : upperLo - lowerHi ≤ |rho - sigma'| := by
    rw [abs_of_nonpos
      (sub_nonpos.mpr (hrho.trans (hlowerUpper.trans hsigma')))]
    linarith
  have hnonneg : 0 ≤ |rho - rho'| := abs_nonneg _
  rw [hK, hL]
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    sub_zero, abs_mul]
  calc
    (upperLo - lowerHi) * |rho' - rho| =
        |rho - rho'| * (upperLo - lowerHi) := by
      rw [abs_sub_comm]
      ring
    _ ≤ |rho - rho'| * |rho - sigma'| :=
      mul_le_mul_of_nonneg_left hsep hnonneg

/-- The analogous residual-evaluation estimate for the upper labelled
root. -/
theorem gap_mul_abs_upperRoot_sub_le_abs_eval_sub
    {K L : Polynomial ℝ} {rho sigma rho' sigma' lowerHi upperLo : ℝ}
    (hgap : 0 < upperLo - lowerHi)
    (hrho' : rho' ≤ lowerHi) (hsigma : upperLo ≤ sigma)
    (hK : K = (X - C rho) * (X - C sigma))
    (hL : L = (X - C rho') * (X - C sigma')) :
    (upperLo - lowerHi) * |sigma' - sigma| ≤
      |L.eval sigma - K.eval sigma| := by
  have hlowerUpper : lowerHi ≤ upperLo := (sub_pos.mp hgap).le
  have hsep : upperLo - lowerHi ≤ |sigma - rho'| := by
    rw [abs_of_nonneg
      (sub_nonneg.mpr (hrho'.trans (hlowerUpper.trans hsigma)))]
    linarith
  have hnonneg : 0 ≤ |sigma - sigma'| := abs_nonneg _
  rw [hK, hL]
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
    sub_zero, abs_mul]
  calc
    (upperLo - lowerHi) * |sigma' - sigma| =
        |sigma - sigma'| * (upperLo - lowerHi) := by
      rw [abs_sub_comm]
      ring
    _ ≤ |sigma - sigma'| * |sigma - rho'| :=
      mul_le_mul_of_nonneg_left hsep hnonneg
    _ = |sigma - rho'| * |sigma - sigma'| := mul_comm _ _

/-- Summable residual evaluations of the pseudo-orbit quadratic give
summable errors in both labelled roots.  The estimate is endpoint-safe and
uses only the fixed gap `lam 3 - lam 2`. -/
theorem summable_sixNode_rootErrors_of_summable_evalErrors
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {Knext Kreturn : ℕ → Polynomial ℝ}
    (hrho : ∀ n, rho n ∈ Icc (lam 1) (lam 2))
    (hsigma : ∀ n, sigma n ∈ Icc (lam 3) (lam 4))
    (hrhoReturn : ∀ n, rhoReturn n ∈ Icc (lam 1) (lam 2))
    (hsigmaReturn : ∀ n, sigmaReturn n ∈ Icc (lam 3) (lam 4))
    (hnext : ∀ n, Knext n =
      (X - C (rho (n + 1))) * (X - C (sigma (n + 1))))
    (hreturn : ∀ n, Kreturn n =
      (X - C (rhoReturn n)) * (X - C (sigmaReturn n)))
    (hlowerEval : Summable (fun n ↦
      |(Knext n).eval (rhoReturn n) -
        (Kreturn n).eval (rhoReturn n)|))
    (hupperEval : Summable (fun n ↦
      |(Knext n).eval (sigmaReturn n) -
        (Kreturn n).eval (sigmaReturn n)|)) :
    Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) := by
  let gap := lam 3 - lam 2
  have hgap : 0 < gap := sub_pos.mpr hord.2.2.1
  have hlower (n : ℕ) :
      |rho (n + 1) - rhoReturn n| ≤
        (1 / gap) *
          |(Knext n).eval (rhoReturn n) -
            (Kreturn n).eval (rhoReturn n)| := by
    have hraw := gap_mul_abs_lowerRoot_sub_le_abs_eval_sub
      hgap (hrhoReturn n).2 (hsigma (n + 1)).1
      (hreturn n) (hnext n)
    calc
      |rho (n + 1) - rhoReturn n| ≤
          |(Knext n).eval (rhoReturn n) -
            (Kreturn n).eval (rhoReturn n)| / gap :=
        (le_div_iff₀ hgap).2 (by
          simpa [gap, mul_comm] using hraw)
      _ = (1 / gap) *
          |(Knext n).eval (rhoReturn n) -
            (Kreturn n).eval (rhoReturn n)| := by ring
  have hupper (n : ℕ) :
      |sigma (n + 1) - sigmaReturn n| ≤
        (1 / gap) *
          |(Knext n).eval (sigmaReturn n) -
            (Kreturn n).eval (sigmaReturn n)| := by
    have hraw := gap_mul_abs_upperRoot_sub_le_abs_eval_sub
      hgap (hrho (n + 1)).2 (hsigmaReturn n).1
      (hreturn n) (hnext n)
    calc
      |sigma (n + 1) - sigmaReturn n| ≤
          |(Knext n).eval (sigmaReturn n) -
            (Kreturn n).eval (sigmaReturn n)| / gap :=
        (le_div_iff₀ hgap).2 (by
          simpa [gap, mul_comm] using hraw)
      _ = (1 / gap) *
          |(Knext n).eval (sigmaReturn n) -
            (Kreturn n).eval (sigmaReturn n)| := by ring
  constructor
  · exact Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      hlower (hlowerEval.mul_left (1 / gap))
  · exact Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      hupper (hupperEval.mul_left (1 / gap))

end

end ProofProject
