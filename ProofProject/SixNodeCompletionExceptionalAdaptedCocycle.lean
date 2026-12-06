module

public import ProofProject.SixNodeExceptionalAdaptedTransverse
public import ProofProject.SixNodeCompletionExceptionalFaceRecovery

@[expose] public section


/-!
# Exceptional cocycles from the adapted transverse descent

This file is the final scalar composition in the exceptional-face estimates. The
adapted-coordinate descent supplies the one-sided transverse bound, and the
radial estimate converts that bound and the cancelled
first-variation expansion into the canonical summable cocycle witness.

The only hypotheses left here are the chart-specific adapted-coordinate
facts themselves. In particular, no pointwise nonnegativity of the raw
multiplier is assumed.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology
open Asymptotics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The physical coordinates -/

/-- The affine identity in the exceptional-face estimates: at the upper exceptional face the
full normal at the moving upper root is the five-face shear plus the stated
multiple of the pivot normal. This is stated before any
asymptotic estimate. -/
theorem affine_upperExceptionalPhysicalQ_identity
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {rho sigma alpha : ℝ}
    (hrAlpha : rho ≠ alpha) (hrSigma : rho ≠ sigma) :
    -U.eval sigma / (sigma - rho) =
      -U.eval alpha / (alpha - rho) +
        (alpha - sigma) / ((alpha - rho) * (sigma - rho)) *
          (-U.eval rho) := by
  have hpoly := affinePolynomial_eq_of_two_evals hU hrAlpha
  have heval := congrArg (fun R : Polynomial ℝ ↦ R.eval sigma) hpoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X] at heval
  rw [heval]
  field_simp [hrAlpha, hrSigma]
  ring

/-- Order-reflected affine identity. With the source convention
`e = -U(alpha)/(alpha-theta)`, the oriented lower-face full normal is
`q = -e + O((rho-alpha) a)`, exactly as stated after the exceptional-face estimates. -/
theorem affine_lowerExceptionalPhysicalQ_identity
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1)
    {rho sigma alpha : ℝ}
    (hsAlpha : sigma ≠ alpha) (hrSigma : rho ≠ sigma) :
    -U.eval rho / (sigma - rho) =
      -(-U.eval alpha / (alpha - sigma)) +
        (rho - alpha) / ((sigma - alpha) * (sigma - rho)) *
          (-U.eval sigma) := by
  have hpoly := affinePolynomial_eq_of_two_evals hU hsAlpha
  have heval := congrArg (fun R : Polynomial ℝ ↦ R.eval rho) hpoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X] at heval
  rw [heval]
  field_simp [hsAlpha, hrSigma]
  ring

namespace SixNodePseudoOrbitFactorSequenceData

/-- Source coordinate `a = -U(theta)` at the upper exceptional face. -/
def upperExceptionalPhysicalA
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  -factorData.lowerIncomingNormal n

/-- Full six-root normal `q = -U(sigma)/(sigma-rho)` from the exceptional-face estimates. -/
def upperExceptionalPhysicalQ
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  -factorData.upperIncomingNormal n / (sigma n - rho n)

/-- Five-face shear `e = -U(alpha)/(alpha-rho)` from the exceptional-face estimates. -/
def upperExceptionalFaceE
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (alpha : ℝ) (n : ℕ) : ℝ :=
  -(factorData.block n).normal0.eval alpha / (alpha - rho n)

/-- Reflected source coordinate `a = -U(theta)`, now with `theta = sigma`. -/
def lowerExceptionalPhysicalA
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  -factorData.upperIncomingNormal n

/-- Reflected oriented full normal. -/
def lowerExceptionalPhysicalQ
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  -factorData.lowerIncomingNormal n / (sigma n - rho n)

/-- Reflected five-face shear with the unchanged source convention
`e = -U(alpha)/(alpha-theta)`. -/
def lowerExceptionalFaceE
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (alpha : ℝ) (n : ℕ) : ℝ :=
  -(factorData.block n).normal0.eval alpha / (alpha - sigma n)

/-- Exact specialization of `q = e + delta/(g Delta) a` to the actual
upper completion factor block. -/
theorem upperExceptionalPhysicalQ_eq_completionFaceE_add
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    factorData.upperExceptionalPhysicalQ n =
      factorData.upperExceptionalFaceE
          (orderedCompletionSpectrum hlam completion hcard 4) n +
        (orderedCompletionSpectrum hlam completion hcard 4 - sigma n) /
            ((orderedCompletionSpectrum hlam completion hcard 4 - rho n) *
              (sigma n - rho n)) *
          factorData.upperExceptionalPhysicalA n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hr4 : rho n ≠ mu 4 := by
    have hr2 := (factorData.root0 n).2.1.2
    exact ne_of_lt (hr2.trans (hmono (show (2 : Fin 6) < 4 by decide)))
  have hrs : rho n ≠ sigma n := by
    exact ne_of_lt ((factorData.root0 n).2.1.2.trans
      ((hmono (show (2 : Fin 6) < 3 by decide)).trans
        (factorData.root0 n).2.2.1))
  have h := affine_upperExceptionalPhysicalQ_identity
    (U := (factorData.block n).normal0)
    (factorData.block n).chain.1.1 hr4 hrs
  simpa [mu, upperExceptionalPhysicalQ, upperExceptionalFaceE,
    upperExceptionalPhysicalA, lowerIncomingNormal, upperIncomingNormal] using h

/-- Exact reflected specialization `q = -e + O((rho-alpha)a)`. -/
theorem lowerExceptionalPhysicalQ_eq_completionFaceE_add
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    factorData.lowerExceptionalPhysicalQ n =
      -factorData.lowerExceptionalFaceE
          (orderedCompletionSpectrum hlam completion hcard 1) n +
        (rho n - orderedCompletionSpectrum hlam completion hcard 1) /
            ((sigma n - orderedCompletionSpectrum hlam completion hcard 1) *
              (sigma n - rho n)) *
          factorData.lowerExceptionalPhysicalA n := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hs1 : sigma n ≠ mu 1 := by
    have hs3 := (factorData.root0 n).2.2.1
    exact ne_of_gt ((hmono (show (1 : Fin 6) < 3 by decide)).trans hs3)
  have hrs : rho n ≠ sigma n := by
    exact ne_of_lt ((factorData.root0 n).2.1.2.trans
      ((hmono (show (2 : Fin 6) < 3 by decide)).trans
        (factorData.root0 n).2.2.1))
  have h := affine_lowerExceptionalPhysicalQ_identity
    (U := (factorData.block n).normal0)
    (factorData.block n).chain.1.1 hs1 hrs
  simpa [mu, lowerExceptionalPhysicalQ, lowerExceptionalFaceE,
    lowerExceptionalPhysicalA, lowerIncomingNormal, upperIncomingNormal] using h

end SixNodePseudoOrbitFactorSequenceData

/-- Endpoint-safe pivot factor `d_theta` in the upper dissipation. -/
def sixNodeUpperExceptionalPivotDissipation
    (mu : Fin 6 → ℝ) (rho : ℕ → ℝ) (n : ℕ) : ℝ :=
  (rho n - mu 1) * (mu 2 - rho n)

/-- Reflected endpoint-safe pivot factor. -/
def sixNodeLowerExceptionalPivotDissipation
    (mu : Fin 6 → ℝ) (sigma : ℕ → ℝ) (n : ℕ) : ℝ :=
  (sigma n - mu 3) * (mu 4 - sigma n)

theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalPivotDissipation_nonnegative
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    0 ≤ sixNodeUpperExceptionalPivotDissipation lam rho n := by
  exact mul_nonneg (sub_nonneg.mpr (factorData.root0 n).2.1.1.le)
    (sub_nonneg.mpr (factorData.root0 n).2.1.2.le)

theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPivotDissipation_nonnegative
    {lam w rho sigma rhoReturn sigmaReturn}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    0 ≤ sixNodeLowerExceptionalPivotDissipation lam sigma n := by
  exact mul_nonneg (sub_nonneg.mpr (factorData.root0 n).2.2.1.le)
    (sub_nonneg.mpr (factorData.root0 n).2.2.2.le)

/-- The source variable `v = y²` at the upper root face, written in the
actual ordered completion retraction. -/
def sixNodeUpperExceptionalOmittedMass
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N n : ℕ) : ℝ :=
  orderedCompletionRetraction hlam completion hcard (N + n) 4

/-- Reflected omitted mass. -/
def sixNodeLowerExceptionalOmittedMass
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N n : ℕ) : ℝ :=
  orderedCompletionRetraction hlam completion hcard (N + n) 1

/-- The adapted coordinate `qhat = q + kappa v q` of the exceptional-face estimates. -/
def sixNodeUpperExceptionalAdaptedQ
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (kappa : ℕ → ℝ) (n : ℕ) : ℝ :=
  factorData.upperExceptionalPhysicalQ n +
    kappa n * sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n * factorData.upperExceptionalPhysicalQ n

/-- Reflected adapted coordinate. -/
def sixNodeLowerExceptionalAdaptedQ
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (kappa : ℕ → ℝ) (n : ℕ) : ℝ :=
  factorData.lowerExceptionalPhysicalQ n +
    kappa n * sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n * factorData.lowerExceptionalPhysicalQ n

/-! ## One-step estimate for the adapted transverse coordinate -/

/-- Source dissipation `c (d_theta a² + E)` on the upper face, with `E`
the actual mass outside the completion. -/
def sixNodeUpperExceptionalBoundaryDissipation
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (c : ℝ) (n : ℕ) : ℝ :=
  c * (sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n *
      factorData.upperExceptionalPhysicalA n ^ 2 +
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))))

/-- Reflected source dissipation. -/
def sixNodeLowerExceptionalBoundaryDissipation
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (c : ℝ) (n : ℕ) : ℝ :=
  c * (sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n *
      factorData.lowerExceptionalPhysicalA n ^ 2 +
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n)))))

/-- Exact Lean form of the first unproved upper local inequality, equivalently the tail-ready form. Summability and the
`absoluteTail r = o(X)` conclusion are separate: this
declaration records only the missing pointwise return estimate. -/
def SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (kappa error : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ n,
    sixNodeUpperExceptionalAdaptedQ
          hlam completion hcard N factorData kappa (n + 1) -
        sixNodeUpperExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n ≤
      -sixNodeUpperExceptionalBoundaryDissipation
          hlam completion hcard N factorData c n + error n

/-- Reflected exact inequality. -/
def SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (kappa error : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ n,
    sixNodeLowerExceptionalAdaptedQ
          hlam completion hcard N factorData kappa (n + 1) -
        sixNodeLowerExceptionalAdaptedQ
          hlam completion hcard N factorData kappa n ≤
      -sixNodeLowerExceptionalBoundaryDissipation
          hlam completion hcard N factorData c n + error n

theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalBoundaryDissipation_nonnegative
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ sixNodeUpperExceptionalBoundaryDissipation
      hlam completion hcard N factorData c n := by
  apply mul_nonneg hc
  apply add_nonneg
  · exact mul_nonneg (factorData.upperExceptionalPivotDissipation_nonnegative n)
      (sq_nonneg _)
  · unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalBoundaryDissipation_nonnegative
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) (N : ℕ)
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ sixNodeLowerExceptionalBoundaryDissipation
      hlam completion hcard N factorData c n := by
  apply mul_nonneg hc
  apply add_nonneg
  · exact mul_nonneg (factorData.lowerExceptionalPivotDissipation_nonnegative n)
      (sq_nonneg _)
  · unfold weightOutsideMass
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- The recovered upper omitted mass is exactly the `v → 0` input of the
adapted calculation. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalOmittedMass_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    Tendsto (sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N) atTop (nhds 0) := by
  change Tendsto
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n) 4)
    atTop (nhds 0)
  exact factorData.upperExceptional_omittedWeight_tendsto_zero
    hlam hblock completion hcard hsigma

/-- Reflected `v → 0`. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalOmittedMass_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    Tendsto (sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N) atTop (nhds 0) := by
  change Tendsto
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n) 1)
    atTop (nhds 0)
  exact factorData.lowerExceptional_omittedWeight_tendsto_zero
    hlam hblock completion hcard hrho

/-- Boundedness of the analytic `kappa`, together with `v → 0` and
`q → 0`, discharges `qhat → 0`; no new dynamical inequality is used. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalAdaptedQ_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (kappa : ℕ → ℝ)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hq : Tendsto factorData.upperExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ C : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ C) :
    Tendsto (sixNodeUpperExceptionalAdaptedQ
      hlam completion hcard N factorData kappa) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hkappa
  have hv := factorData.upperExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hsigma
  have hvq : Tendsto (fun n ↦
      sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
        factorData.upperExceptionalPhysicalQ n) atTop (nhds 0) :=
    by simpa only [zero_mul] using hv.mul hq
  have hcorrection := bdd_le_mul_tendsto_zero' C hC hvq
  change Tendsto (fun n ↦
    factorData.upperExceptionalPhysicalQ n +
      kappa n * sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n * factorData.upperExceptionalPhysicalQ n)
    atTop (nhds 0)
  simpa only [mul_assoc, zero_add] using hq.add hcorrection

/-- Reflected adapted convergence. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalAdaptedQ_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (kappa : ℕ → ℝ)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hq : Tendsto factorData.lowerExceptionalPhysicalQ atTop (nhds 0))
    (hkappa : ∃ C : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ C) :
    Tendsto (sixNodeLowerExceptionalAdaptedQ
      hlam completion hcard N factorData kappa) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hkappa
  have hv := factorData.lowerExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hrho
  have hvq : Tendsto (fun n ↦
      sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
        factorData.lowerExceptionalPhysicalQ n) atTop (nhds 0) :=
    by simpa only [zero_mul] using hv.mul hq
  have hcorrection := bdd_le_mul_tendsto_zero' C hC hvq
  change Tendsto (fun n ↦
    factorData.lowerExceptionalPhysicalQ n +
      kappa n * sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n * factorData.lowerExceptionalPhysicalQ n)
    atTop (nhds 0)
  simpa only [mul_assoc, zero_add] using hq.add hcorrection

/-- The chart-independent scalar certificate isolated by
`exceptional-face estimates`, together with the cancelled first variation from
`exceptional-face estimates`. The two exceptional faces differ only in the
specialization of `defect` and `correctedFirstVariation` below. -/
structure SixNodeExceptionalAdaptedCocycleCertificate
    (defect correctedFirstVariation : ℕ → ℝ) where
  adapted : ℕ → ℝ
  transverse : ℕ → ℝ
  dissipation : ℕ → ℝ
  descentError : ℕ → ℝ
  rawError : ℕ → ℝ
  adapted_tendsto_zero : Tendsto adapted atTop (nhds 0)
  dissipation_nonnegative : ∀ n, 0 ≤ dissipation n
  descentError_summable : Summable (fun n ↦ |descentError n|)
  adapted_descent : ∀ n,
    adapted (n + 1) - adapted n ≤
      -dissipation n + descentError n
  descentError_absoluteTail_isLittleO :
    absoluteTail descentError =o[atTop] defect
  transverse_sub_adapted_isLittleO :
    (fun n ↦ transverse n - adapted n) =o[atTop] defect
  rawError_summable : Summable rawError
  correctedFirstVariation_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    |correctedFirstVariation n - transverse n| ≤
      K * defect n ^ 2 + rawError n

/-- The canonical upper-face linear term: the omitted-node first variation
plus the moving-root correction from the exact exceptional cocycle. -/
def sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  (-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
      data.energy * dD.eval (mu 4)) +
    (sixNodeUpperExceptionalCorrection mu (lam external) (rho (n + 1)) -
      sixNodeUpperExceptionalCorrection mu (lam external) (rho n))

/-- The order-reflected canonical lower-face linear term. -/
def sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι) (n : ℕ) : ℝ :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  (-2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
      data.energy * dD.eval (mu 1)) +
    (sixNodeLowerExceptionalCorrection mu (lam external) (sigma (n + 1)) -
      sixNodeLowerExceptionalCorrection mu (lam external) (sigma n))

/-! ## The single completion boundary inequality -/

/-- After the checked deleted-coefficient multiplier expansion, this is the
single eventual inequality needed on the upper exceptional face. In
the source it is obtained by combining the anisotropic cancellation
exceptional-face estimates with the adapted descent. -/
def SixNodeUpperExceptionalBoundaryDissipationInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι) : Prop :=
  ∀ᶠ n in atTop,
    -(fiveNodeCompletionEnergyDefect data (N + n) / data.energy) ≤
      sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
        hlam data hcard N rho external n

/-- Reflected lower-face form of the same residual estimate. -/
def SixNodeLowerExceptionalBoundaryDissipationInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι) : Prop :=
  ∀ᶠ n in atTop,
    -(fiveNodeCompletionEnergyDefect data (N + n) / data.energy) ≤
      sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
        hlam data hcard N sigma external n

/-- The upper boundary estimate implies nonnegativity of the corrected raw log-multiplier. Thus the remaining assertion is not
merely a proxy for the card-six witness: it proves the exact canonical raw
condition already consumed by `SixNodeCompletionExceptionalCocycleCanonical`.
-/
theorem
    sixNodeUpperExceptionalRawMultiplierNonnegative_of_boundaryDissipationBoundaryInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hBoundaryDissipation : SixNodeUpperExceptionalBoundaryDissipationInequality
      hlam data hcard N rho external) :
    SixNodeUpperExceptionalRawMultiplierNonnegative
      hlam data hcard N rho external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeUpperExceptionalBeta mu (lam external)
  let correction := sixNodeUpperExceptionalCorrection mu (lam external)
  have hbound :=
    eventually_sixNodeCompletion_omittedLagrange_correctedRaw_ge_neg_error
      hlam hblock data hcard N 4 hneutral beta
        (sixNodeUpperExceptionalBeta_omitted mu (lam external))
        (by
          intro i hi
          simp [beta, mu, sixNodeUpperExceptionalBeta, hi])
        correction rho
        (sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
          hlam data hcard N rho external)
        (fun _ ↦ 0) hBoundaryDissipation (by
          refine ⟨0, le_rfl, Eventually.of_forall ?_⟩
          intro n
          simp [sixNodeUpperExceptionalCanonicalCorrectedFirstVariation,
            sixNodeUpperExceptionalBetaAlpha, correction, mu])
  simpa [SixNodeUpperExceptionalRawMultiplierNonnegative, mu, beta, correction,
    sixNodeCompletionExceptionalCorrectedRawIncrement,
    sixNodeCompletionRawMultiplierLogSum] using hbound

/-- Order-reflected raw-multiplier consequence. -/
theorem
    sixNodeLowerExceptionalRawMultiplierNonnegative_of_boundaryDissipationBoundaryInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hBoundaryDissipation : SixNodeLowerExceptionalBoundaryDissipationInequality
      hlam data hcard N sigma external) :
    SixNodeLowerExceptionalRawMultiplierNonnegative
      hlam data hcard N sigma external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeLowerExceptionalBeta mu (lam external)
  let correction := sixNodeLowerExceptionalCorrection mu (lam external)
  have hbound :=
    eventually_sixNodeCompletion_omittedLagrange_correctedRaw_ge_neg_error
      hlam hblock data hcard N 1 hneutral beta
        (sixNodeLowerExceptionalBeta_omitted mu (lam external))
        (by
          intro i hi
          simp [beta, mu, sixNodeLowerExceptionalBeta, hi])
        correction sigma
        (sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
          hlam data hcard N sigma external)
        (fun _ ↦ 0) hBoundaryDissipation (by
          refine ⟨0, le_rfl, Eventually.of_forall ?_⟩
          intro n
          simp [sixNodeLowerExceptionalCanonicalCorrectedFirstVariation,
            sixNodeLowerExceptionalBetaAlpha, correction, mu])
  simpa [SixNodeLowerExceptionalRawMultiplierNonnegative, mu, beta, correction,
    sixNodeCompletionExceptionalCorrectedRawIncrement,
    sixNodeCompletionRawMultiplierLogSum] using hbound

/-- The upper boundary inequality feeds the radial
expansion with zero additional error, producing the exceptional
cocycle witness used by the root-selection argument. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_boundaryDissipationBoundaryInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hexternal : lam external ∈ Set.Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (hBoundaryDissipation : SixNodeUpperExceptionalBoundaryDissipationInequality
      hlam data hcard N rho external) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external := by
  exact sixNodeUpperExceptionalSummableCocycleWitness_of_canonicalRawMultiplier
    hlam hblock hnonzero data hcard N rho external hexternal
      (sixNodeUpperExceptionalRawMultiplierNonnegative_of_boundaryDissipationBoundaryInequality
        hlam hblock data hcard N rho external hneutral hBoundaryDissipation)

/-- Reflected completion constructor. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_boundaryDissipationBoundaryInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hexternal : lam external ∈ Set.Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    (hBoundaryDissipation : SixNodeLowerExceptionalBoundaryDissipationInequality
      hlam data hcard N sigma external) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam data hcard N sigma external := by
  exact sixNodeLowerExceptionalSummableCocycleWitness_of_canonicalRawMultiplier
    hlam hblock hnonzero data hcard N sigma external hexternal
      (sixNodeLowerExceptionalRawMultiplierNonnegative_of_boundaryDissipationBoundaryInequality
        hlam hblock data hcard N sigma external hneutral hBoundaryDissipation)

/-- Upper exceptional witness from the exact adapted-transverse data of
`exceptional-face estimates` and the cancelled multiplier first variation. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_adaptedCertificate
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hexternal : lam external ∈ Set.Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (adapted transverse dissipation descentError rawError : ℕ → ℝ)
    (hadaptedZero : Tendsto adapted atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (hdescentError : Summable (fun n ↦ |descentError n|))
    (hstep : ∀ n,
      adapted (n + 1) - adapted n ≤
        -dissipation n + descentError n)
    (htailLittleO : absoluteTail descentError =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect data (N + n)))
    (happrox : (fun n ↦ transverse n - adapted n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect data (N + n)))
    (hrawError : Summable rawError)
    (hcancellation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      |((-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
              data.energy * dD.eval (mu 4)) +
            (sixNodeUpperExceptionalCorrection mu (lam external)
                (rho (n + 1)) -
              sixNodeUpperExceptionalCorrection mu (lam external)
                (rho n))) - transverse n| ≤
        K * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 + rawError n) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external := by
  apply sixNodeUpperExceptionalSummableCocycleWitness_of_radialCertificate
    hlam hblock hnonzero data hcard N rho external hneutral hexternal
      transverse rawError hrawError
  · exact eventually_sixNodeCompletion_transverse_ge_neg_energyDefect_of_adapted
      hblock data N adapted transverse dissipation descentError
        hadaptedZero hdissipation hdescentError hstep htailLittleO happrox
  · exact hcancellation

/-- Reflected lower exceptional witness from the corresponding adapted
transverse descent and cancelled first variation. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_adaptedCertificate
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hexternal : lam external ∈ Set.Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    (adapted transverse dissipation descentError rawError : ℕ → ℝ)
    (hadaptedZero : Tendsto adapted atTop (nhds 0))
    (hdissipation : ∀ n, 0 ≤ dissipation n)
    (hdescentError : Summable (fun n ↦ |descentError n|))
    (hstep : ∀ n,
      adapted (n + 1) - adapted n ≤
        -dissipation n + descentError n)
    (htailLittleO : absoluteTail descentError =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect data (N + n)))
    (happrox : (fun n ↦ transverse n - adapted n) =o[atTop]
      (fun n ↦ fiveNodeCompletionEnergyDefect data (N + n)))
    (hrawError : Summable rawError)
    (hcancellation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      |((-2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
              data.energy * dD.eval (mu 1)) +
            (sixNodeLowerExceptionalCorrection mu (lam external)
                (sigma (n + 1)) -
              sixNodeLowerExceptionalCorrection mu (lam external)
                (sigma n))) - transverse n| ≤
        K * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 + rawError n) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam data hcard N sigma external := by
  apply sixNodeLowerExceptionalSummableCocycleWitness_of_radialCertificate
    hlam hblock hnonzero data hcard N sigma external hneutral hexternal
      transverse rawError hrawError
  · exact eventually_sixNodeCompletion_transverse_ge_neg_energyDefect_of_adapted
      hblock data N adapted transverse dissipation descentError
        hadaptedZero hdissipation hdescentError hstep htailLittleO happrox
  · exact hcancellation

/-- Packaged upper-face form of the adapted certificate.  Supplying this
single object closes the exceptional face all the way to the exact cocycle
witness consumed by the root-convergence argument. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_adaptedCocycleCertificate
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hexternal : lam external ∈ Set.Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (certificate : SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect data (N + n))
      (sixNodeUpperExceptionalCanonicalCorrectedFirstVariation
        hlam data hcard N rho external)) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external := by
  apply sixNodeUpperExceptionalSummableCocycleWitness_of_adaptedCertificate
    hlam hblock hnonzero data hcard N rho external hneutral hexternal
      certificate.adapted certificate.transverse certificate.dissipation
      certificate.descentError certificate.rawError
      certificate.adapted_tendsto_zero
      certificate.dissipation_nonnegative
      certificate.descentError_summable certificate.adapted_descent
      certificate.descentError_absoluteTail_isLittleO
      certificate.transverse_sub_adapted_isLittleO
      certificate.rawError_summable
  simpa [sixNodeUpperExceptionalCanonicalCorrectedFirstVariation] using
    certificate.correctedFirstVariation_bound

/-- Packaged reflected lower-face form of the adapted certificate. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_adaptedCocycleCertificate
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hexternal : lam external ∈ Set.Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    (certificate : SixNodeExceptionalAdaptedCocycleCertificate
      (fun n ↦ fiveNodeCompletionEnergyDefect data (N + n))
      (sixNodeLowerExceptionalCanonicalCorrectedFirstVariation
        hlam data hcard N sigma external)) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam data hcard N sigma external := by
  apply sixNodeLowerExceptionalSummableCocycleWitness_of_adaptedCertificate
    hlam hblock hnonzero data hcard N sigma external hneutral hexternal
      certificate.adapted certificate.transverse certificate.dissipation
      certificate.descentError certificate.rawError
      certificate.adapted_tendsto_zero
      certificate.dissipation_nonnegative
      certificate.descentError_summable certificate.adapted_descent
      certificate.descentError_absoluteTail_isLittleO
      certificate.transverse_sub_adapted_isLittleO
      certificate.rawError_summable
  simpa [sixNodeLowerExceptionalCanonicalCorrectedFirstVariation] using
    certificate.correctedFirstVariation_bound

end

end ProofProject
