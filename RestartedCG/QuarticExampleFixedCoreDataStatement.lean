module

public import RestartedCG.QuarticExampleCoreReturnRatioStatement
public import RestartedCG.QuarticExampleLiteralScalingStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

structure PrescribedFixedCorePhase (q a : ℝ) (w : Fin 8 → ℝ) : Prop where
  exteriorFirstZero : w 6 = 0
  exteriorSecondZero : w 7 = 0
  gramNonzero : (prescribedJointGram (q, w)).det ≠ 0
  normalizationNonzero : prescribedJointRawNormalization (q, w) ≠ 0
  slopeNonzero : prescribedCoreResidueSlope (q, w) ≠ 0
  recovery : prescribedCoreRecoveryRoot (q, w) = a + 5
  coreMass : (∑ i : Fin 6, w (rawCoreIndex i)) = 1

/-- Exact regularity and affine recovery data for the two fixed phases,
including the mass cancellation in their recovery-root tangent. -/
def PrescribedFixedCoreData : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a : ℝ, |a - α q| ≤ supplementDyadic (-24) →
    let wP := restartFourEmbeddedWeightP d q a
    let wQ := restartFourEmbeddedWeightQ d q a
    Function.Injective (prescribedCoreNodes q) ∧
    PrescribedFixedCorePhase q a wP ∧ PrescribedFixedCorePhase q a wQ ∧
    (∀ i, prescribedCoreNodes q i - (a + 5) ≠ 0) ∧
    (∑ i : Fin 6, wP (rawCoreIndex i) / (prescribedCoreNodes q i - (a + 5))) = 0 ∧
    prescribedCoreReturnRatioScale (q, wP) = 1

end ForsytheCG