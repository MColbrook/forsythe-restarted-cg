module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The real coordinates in a finite complex maximum-norm space. -/
noncomputable def finiteRealInclusion (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

noncomputable def finiteRealPart (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ Complex.reCLM.comp (ContinuousLinearMap.proj i))

noncomputable def finiteImaginaryPart (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ Complex.imCLM.comp (ContinuousLinearMap.proj i))

noncomputable def finiteComplexConjugation (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi (fun i ↦
    Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.comp (ContinuousLinearMap.proj i))

def FiniteMaxRealForm : Prop :=
  ∀ n : ℕ,
    let I := finiteRealInclusion n
    let Re := finiteRealPart n
    let C := finiteComplexConjugation n
    (∀ x, Re (I x) = x) ∧ (∀ x, C (I x) = I x) ∧
    (∀ z, C z = z → I (Re z) = z) ∧ ‖I‖ ≤ 1 ∧ ‖Re‖ ≤ 1 ∧
    (∀ a z, C (a • z) = (starRingEnd ℂ a) • C z)

end ForsytheCG
