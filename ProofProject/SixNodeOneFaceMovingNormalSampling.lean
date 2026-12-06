module

public import ProofProject.SixNodeOneFaceSourceAdapter
public import ProofProject.SixNodeCompletionPseudoOrbitRecurrence
public import ProofProject.SixNodeCompletionRootRecovery
public import ProofProject.SixNodeSignedSourceReturnedNormal

@[expose] public section


/-!
# Moving normals and sampling in the one-face chart

The one-face signed chart is used only as a local source. This file reads
the two current labelled roots and the four current/returned moving normals
directly from the reconstructed weight, and proves that the direct source
of an actual pseudo-orbit recovers the corresponding labelled fields
exactly.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 1600000

def sixNodeOneFaceCurrentQuadraticCoefficients
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : Fin 2 → ℝ :=
  sixNodeExplicitRecoveredQuadraticCoefficients lam
    (sixNodeOneFaceWeight base alpha pivot p)

def sixNodeOneFaceCurrentLowerRoot
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeOneFaceCurrentQuadraticCoefficients lam base alpha pivot p)

def sixNodeOneFaceCurrentUpperRoot
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeOneFaceCurrentQuadraticCoefficients lam base alpha pivot p)

def sixNodeOneFaceCurrentLowerMovingNormal
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  (sixNodeExplicitFactorNormal lam
      (sixNodeOneFaceWeight base alpha pivot p)).eval
    (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)

def sixNodeOneFaceCurrentUpperMovingNormal
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  (sixNodeExplicitFactorNormal lam
      (sixNodeOneFaceWeight base alpha pivot p)).eval
    (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)

def sixNodeOneFaceReturnedLowerMovingNormal
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeActualWeightMovingLowerRootNormalReturn lam
    (sixNodeOneFaceWeight base alpha pivot p)

def sixNodeOneFaceReturnedUpperMovingNormal
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeActualWeightMovingUpperRootNormalReturn lam
    (sixNodeOneFaceWeight base alpha pivot p)

theorem sixNodeOneFace_currentRoots_sourceOfWeight_eq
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
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p = rho n ∧
      sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p = sigma n := by
  dsimp only
  let p := sixNodeOneFaceSourceOfWeight base alpha pivot
    hbaseAlpha hap hbaseSum (w n) (hwSum n)
  have hweight : sixNodeOneFaceWeight base alpha pivot p = w n :=
    sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap hbaseSum
      (hwSum n) (hwNonneg n alpha)
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  constructor
  · apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot p)).coeff 0 = _
      rw [hweight, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot p)).coeff 1 = _
      rw [hweight, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  · apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot p)).coeff 0 = _
      rw [hweight, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot p)).coeff 1 = _
      rw [hweight, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs

namespace SixNodePseudoOrbitFactorSequenceData

theorem sixNodeOneFaceCurrentLowerMovingNormal_sourceOfWeight_eq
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
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum (w n) (hwSum n)) =
      data.lowerIncomingNormal n := by
  let p := sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
    hbaseSum (w n) (hwSum n)
  have hweight : sixNodeOneFaceWeight base alpha pivot p = w n :=
    sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap hbaseSum
      (hwSum n) (hwNonneg n alpha)
  have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
    hbaseAlpha hap hbaseSum data hwSum hwNonneg n
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase0 hphase1
      (data.block n).chain.1
  change (sixNodeExplicitFactorNormal lam
      (sixNodeOneFaceWeight base alpha pivot p)).eval
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p) = _
  rw [hweight, hroots.1, hnormal]
  rfl

theorem sixNodeOneFaceCurrentUpperMovingNormal_sourceOfWeight_eq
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
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum (w n) (hwSum n)) =
      data.upperIncomingNormal n := by
  let p := sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
    hbaseSum (w n) (hwSum n)
  have hweight : sixNodeOneFaceWeight base alpha pivot p = w n :=
    sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap hbaseSum
      (hwSum n) (hwNonneg n alpha)
  have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
    hbaseAlpha hap hbaseSum data hwSum hwNonneg n
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase0 hphase1
      (data.block n).chain.1
  change (sixNodeExplicitFactorNormal lam
      (sixNodeOneFaceWeight base alpha pivot p)).eval
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p) = _
  rw [hweight, hroots.2, hnormal]
  rfl

theorem sixNodeOneFaceReturnedLowerMovingNormal_sourceOfWeight_eq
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
    sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum (w n) (hwSum n)) =
      data.lowerReturnedNormal n := by
  have hweight := sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap
    hbaseSum (hwSum n) (hwNonneg n alpha)
  unfold sixNodeOneFaceReturnedLowerMovingNormal
  rw [hweight]
  exact data.actualWeightMovingLowerRootNormalReturn_eq_returned hord n

theorem sixNodeOneFaceReturnedUpperMovingNormal_sourceOfWeight_eq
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
    sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot
        (sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap
          hbaseSum (w n) (hwSum n)) =
      data.upperReturnedNormal n := by
  have hweight := sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap
    hbaseSum (hwSum n) (hwNonneg n alpha)
  unfold sixNodeOneFaceReturnedUpperMovingNormal
  rw [hweight]
  exact data.actualWeightMovingUpperRootNormalReturn_eq_returned hord n

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
