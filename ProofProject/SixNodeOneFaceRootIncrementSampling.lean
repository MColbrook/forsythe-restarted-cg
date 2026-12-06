module

public import ProofProject.SixNodeOneFaceMovingNormalJets

@[expose] public section


/-!
# One-face root increments and pseudo-orbit sampling

This module gives the actual current-to-return labelled-root increments in the
one-face signed weight chart. The definitions use the recovered quadratic of
the current and exact three-step returned weights. In particular, they do not
introduce an abstract polynomial root-increment surrogate.

The final sampling identities say that evaluation on the direct
source of a pseudo-orbit weight gives `rhoReturn n - rho n` and
`sigmaReturn n - sigma n`. These identities are the source-coordinate input
needed by any subsequent analytic square/colon construction.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 1600000

/-- Actual lower labelled-root increment from the current one-face chart
weight to its exact three-step returned weight. -/
def sixNodeOneFaceLowerRootIncrement
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceReturnedLowerRoot lam base alpha pivot p -
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p

/-- Actual upper labelled-root increment from the current one-face chart
weight to its exact three-step returned weight. -/
def sixNodeOneFaceUpperRootIncrement
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceReturnedUpperRoot lam base alpha pivot p -
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p

/-- The two root increments are analytic at every regular separated
one-face fixed base. -/
theorem analyticAt_sixNodeOneFaceRootIncrements
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    AnalyticAt ℝ
        (sixNodeOneFaceLowerRootIncrement lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      AnalyticAt ℝ
        (sixNodeOneFaceUpperRootIncrement lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  obtain ⟨hcurrentLower, hcurrentUpper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  obtain ⟨hreturnedLower, hreturnedUpper⟩ :=
    analyticAt_sixNodeOneFaceReturnedRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK hrs
  exact ⟨hreturnedLower.sub hcurrentLower,
    hreturnedUpper.sub hcurrentUpper⟩

/-- Direct source recovery for the two returned labelled roots. -/
theorem sixNodeOneFace_returnedRoots_sourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i) (n : ℕ) :
    let p := sixNodeOneFaceSourceOfWeight base alpha pivot
      hbaseAlpha hap hbaseSum (w n) (hwSum n)
    sixNodeOneFaceReturnedLowerRoot lam base alpha pivot p = rhoReturn n ∧
      sixNodeOneFaceReturnedUpperRoot lam base alpha pivot p = sigmaReturn n := by
  dsimp only
  let p := sixNodeOneFaceSourceOfWeight base alpha pivot
    hbaseAlpha hap hbaseSum (w n) (hwSum n)
  have hweight : sixNodeOneFaceWeight base alpha pivot p = w n :=
    sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap hbaseSum
      (hwSum n) (hwNonneg n alpha)
  have hfactor := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  have hrs : rhoReturn n < sigmaReturn n :=
    (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  constructor
  · apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (sixNodeOneFaceWeight base alpha pivot p))).coeff 0 = _
      rw [hweight, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (sixNodeOneFaceWeight base alpha pivot p))).coeff 1 = _
      rw [hweight, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  · apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (sixNodeOneFaceWeight base alpha pivot p))).coeff 0 = _
      rw [hweight, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (sixNodeOneFaceWeight base alpha pivot p))).coeff 1 = _
      rw [hweight, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs

/-- The lower root-increment source sample is exactly the pseudo-orbit
current-to-return lower root increment. -/
theorem sixNodeOneFaceLowerRootIncrement_sourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i) (n : ℕ) :
    sixNodeOneFaceLowerRootIncrement lam base alpha pivot
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum (w n) (hwSum n)) =
      rhoReturn n - rho n := by
  rw [sixNodeOneFaceLowerRootIncrement]
  rw [(sixNodeOneFace_returnedRoots_sourceOfWeight_eq hord hbaseAlpha hap
    hbaseSum data hwSum hwNonneg n).1]
  rw [(sixNodeOneFace_currentRoots_sourceOfWeight_eq hord hbaseAlpha hap
    hbaseSum data hwSum hwNonneg n).1]

/-- Upper-root analogue of
`sixNodeOneFaceLowerRootIncrement_sourceOfWeight_eq`. -/
theorem sixNodeOneFaceUpperRootIncrement_sourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i) (n : ℕ) :
    sixNodeOneFaceUpperRootIncrement lam base alpha pivot
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum (w n) (hwSum n)) =
      sigmaReturn n - sigma n := by
  rw [sixNodeOneFaceUpperRootIncrement]
  rw [(sixNodeOneFace_returnedRoots_sourceOfWeight_eq hord hbaseAlpha hap
    hbaseSum data hwSum hwNonneg n).2]
  rw [(sixNodeOneFace_currentRoots_sourceOfWeight_eq hord hbaseAlpha hap
    hbaseSum data hwSum hwNonneg n).2]

end

end ProofProject
