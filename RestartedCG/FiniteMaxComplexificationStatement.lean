module

public import RestartedCG.FiniteMaxRealFormStatement
public import RestartedCG.RealFloquetRestrictionStatement

@[expose] public section


open NormedSpace

namespace ForsytheCG

/-- Complexification of a real matrix in the maximum norm. -/
noncomputable def complexifyMaxMatrix (n : ℕ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ((LinearMap.toMatrix' A.toLinearMap).map (fun a : ℝ ↦ (a : ℂ))).mulVecLin.toContinuousLinearMap

/-- Complexification is an isometric real algebra map for maximum-norm
matrices and commutes with the standard real form. -/
def FiniteMaxComplexification : Prop :=
  ∀ n : ℕ,
    let E := Fin n → ℝ
    let Z := Fin n → ℂ
    let I := finiteRealInclusion n
    let Re := finiteRealPart n
    let C := finiteComplexConjugation n
    ∃ L : (E →L[ℝ] E) →ₐ[ℝ] (Z →L[ℂ] Z),
      (∀ A, L A = complexifyMaxMatrix n A) ∧ Isometry L ∧
      (∀ A, restrictToRealForm I Re (L A) = A) ∧
      (∀ A z, C (L A z) = L A (C z))

end ForsytheCG
