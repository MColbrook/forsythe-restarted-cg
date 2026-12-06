module

public import RestartedCG.QuarticExampleComplexWeightConjugacyStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem prescribedComplexWeightConjugacy : PrescribedComplexWeightConjugacy := by
  intro A W L hDet hJac hCoord
  let M := L.map Complex.ofRealHom
  let N := L⁻¹.map Complex.ofRealHom
  let D : PrescribedComplexState →L[ℂ] PrescribedComplexState :=
    Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℂ) M
  let P : PrescribedComplexState →L[ℂ] PrescribedComplexState :=
    Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℂ) N
  have hNM : N * M = 1 := by
    dsimp only [N, M]
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hDet]
    simp
  have hMN : M * N = 1 := by
    dsimp only [N, M]
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hDet]
    simp
  have hLeft : Function.LeftInverse P D := by
    intro x
    apply WithLp.ofLp_injective 2
    simp only [P, D, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  have hRight : Function.RightInverse P D := by
    intro x
    apply WithLp.ofLp_injective 2
    simp only [P, D, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  let U := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hLeft.injective) (LinearMap.range_eq_top.mpr hRight.surjective)
  have hU (x : PrescribedComplexState) :
      U x = Matrix.toEuclideanLin (L.map Complex.ofRealHom) x := rfl
  refine ⟨U, hU, ?_, ?_⟩
  · intro x
    have hMap : (W.map Complex.ofRealHom) * M = M * (A.map Complex.ofRealHom) := by
      dsimp only [M]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hJac]
    apply WithLp.ofLp_injective 2
    simp only [hU, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    change ((W.map Complex.ofRealHom) * M).mulVec (WithLp.ofLp x) =
      (M * (A.map Complex.ofRealHom)).mulVec (WithLp.ofLp x)
    rw [hMap]
  · have hRow (j : Fin 7) : L 0 j = (Pi.single j (1 : ℝ) : Fin 7 → ℝ) 0 := by
      have h := hCoord (Pi.single j 1)
      rwa [Matrix.mulVec_single_one] at h
    intro x
    rw [hU, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    change (∑ j : Fin 7, ((L 0 j : ℝ) : ℂ) * WithLp.ofLp x j) = WithLp.ofLp x 0
    simp [hRow, Pi.single_apply, apply_ite, eq_comm]

end ForsytheCG

#print axioms ForsytheCG.prescribedComplexWeightConjugacy
