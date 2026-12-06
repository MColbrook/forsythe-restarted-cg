module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import RestartedCG.PrescribedGaugeRealizationStatement
public import RestartedCG.PrescribedVectorFourierActionStatement
public import RestartedCG.QuarticExamplePeriodicInverseBoundStatement

@[expose] public section


namespace ForsytheCG

/-- An operator on the actual normalized real H¹ and volume L² spaces
with the displayed Fourier action has the prescribed inverse. -/
def PrescribedActualFourierInverse : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n)
    (c : PrescribedAugmentedFourierData (PeriodicComplexVector n))
    (a : PeriodicComplexVector n →L[ℝ] ℂ),
    let Z := PeriodicRealVector n
    let E := PeriodicComplexVector n
    let X := (realPeriodicFirstMode C.conj a).ker
    let Y := PrescribedStateL2 Z
    let decoded := fun h : X ↦ periodicDecodedCoefficient periodicH1Weight (h.val.val)
    ∀ (D : (X × ℝ × ℝ) →L[ℝ] Y),
      (∀ v, c.conjugate v = C.conj v) → (∀ v, c.a v = a v) →
      ‖c.v‖ ≤ supplementDyadic 30000 →
      ‖c.Jprime‖ ≤ supplementDyadic 3000010 * (1+ supplementDyadic 21200000) →
      (∀ (u : X × ℝ × ℝ) k, F.coefficient (D u) k =
        augmentedFourierApply c (decoded u.1) u.2.1 u.2.2 k) →
      ∃ D₀ : (X × ℝ × ℝ) ≃L[ℝ] Y,
        D₀.toContinuousLinearMap = D ∧ ‖D₀.symm.toContinuousLinearMap‖ ≤ supplementDyadic 70000000

end ForsytheCG
