module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import RestartedCG.PrescribedVectorFourierActionStatement
public import RestartedCG.PrescribedFourierModeAlgebraStatement
public import RestartedCG.QuarticExampleRealFourierSpaceStatement

@[expose] public section


namespace ForsytheCG

/-- Realize the weak Fourier derivative as a bounded linear map into
the actual vector volume L² space. -/
def PrescribedPeriodicDerivativeSynthesis : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n)
    (a : PeriodicComplexVector n →L[ℝ] ℂ),
    let X := (realPeriodicFirstMode C.conj a).ker
    let Y := PrescribedStateL2 (PeriodicRealVector n)
    ∃ E' : X →L[ℝ] Y, ‖E'‖ ≤ 1 ∧
      ∀ h k, F.coefficient (E' h) k =
        prescribedModeDerivative (periodicDecodedCoefficient periodicH1Weight (h.val.val)) k

end ForsytheCG
