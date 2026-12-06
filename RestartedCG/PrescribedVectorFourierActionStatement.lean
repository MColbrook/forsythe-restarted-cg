module

public import RestartedCG.PrescribedComplexVectorCoordinatesStatement
public import RestartedCG.QuarticExampleLiteralLinearizationStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

/-- The Fourier transform intertwines real scalar operations and the
pointwise real matrix action with their exact coefficient actions. -/
def PrescribedVectorFourierAction : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (F : PrescribedVectorFourier n),
    let Z := PeriodicRealVector n
    let E := PeriodicComplexVector n
    let Y := PrescribedStateL2 Z
    (∀ (f : Y) k, F.coefficient f k = fourierCoeff (C.ofReal ∘ f) k) ∧
    (∀ (f g : Y) k, F.coefficient (f+g) k = F.coefficient f k + F.coefficient g k) ∧
    (∀ (c : ℝ) (f : Y) k, F.coefficient (c • f) k = c • F.coefficient f k) ∧
    ∀ (L : Z →L[ℝ] Z) (Lc : E →L[ℂ] E),
      (∀ v, C.ofReal (L v) = Lc (C.ofReal v)) → ∀ (f : Y) k,
      F.coefficient (prescribedL2Operator L f) k = Lc (F.coefficient f k)

end ForsytheCG
