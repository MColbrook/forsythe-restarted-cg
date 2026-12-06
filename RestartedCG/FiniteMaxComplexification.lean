module

public import RestartedCG.FiniteMaxComplexificationStatement
public import RestartedCG.FiniteMaxRealForm

@[expose] public section


open Set

namespace ForsytheCG

set_option maxHeartbeats 1450000 in
theorem finiteMaxComplexification : FiniteMaxComplexification := by
  classical
  intro n E Z I Re C
  let Im := finiteImaginaryPart n
  let R := E →L[ℝ] E
  let S := Z →L[ℂ] Z
  let L : R → S := complexifyMaxMatrix n
  let M (A : R) := LinearMap.toMatrix' A.toLinearMap
  have hM (A : R) (x : E) : (M A).mulVec x = A x := by
    change Matrix.toLin' (LinearMap.toMatrix' A.toLinearMap) x = A x
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hForm (A : R) (z : Z) (i : Fin n) : L A z i = ∑ j, (M A i j : ℂ)*z j := rfl
  have hRe₁ (A : R) (z : Z) : Re (L A z) = A (Re z) := by
    rw [← hM A (Re z)]
    funext i
    change (L A z i).re = ((M A).mulVec (fun j ↦ (z j).re)) i
    rw [hForm]
    simp [Matrix.mulVec,dotProduct,Complex.mul_re]
  have hIm₁ (A : R) (z : Z) : Im (L A z) = A (Im z) := by
    rw [← hM A (Im z)]
    funext i
    change (L A z i).im = ((M A).mulVec (fun j ↦ (z j).im)) i
    rw [hForm]
    simp [Matrix.mulVec,dotProduct,Complex.mul_im]
  have hExt (u v : Z) (h₁ : Re u = Re v) (h₂ : Im u = Im v) : u = v := by
    funext i
    exact Complex.ext (congrFun h₁ i) (congrFun h₂ i)
  have hImI (x : E) : Im (I x) = 0 := by
    funext i
    exact Complex.ofReal_im (x i)
  have hReI : ∀ x, Re (I x) = x := (finiteMaxRealForm n).1
  have hLI (A : R) (x : E) : L A (I x) = I (A x) := by
    apply hExt
    · rw [hRe₁,hReI,hReI]
    · rw [hIm₁,hImI,hImI,map_zero]
  have hNorm (A : R) : ‖L A‖ = ‖A‖ := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
      intro z
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg z))).2
      intro i
      let s : E := fun j ↦ if 0 ≤ M A i j then 1 else -1
      have hs : ‖s‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
        intro j
        dsimp only [s]
        split_ifs <;> norm_num
      have hRow : ∑ j, ‖M A i j‖ = (A s) i := by
        rw [← hM]
        apply Finset.sum_congr rfl
        intro j _
        rw [Real.norm_eq_abs]
        change |M A i j| = M A i j * s j
        dsimp only [s]
        split_ifs with h
        · rw [abs_of_nonneg h,mul_one]
        · rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
      rw [hForm]
      calc
        _ ≤ ∑ j, ‖(M A i j : ℂ)*z j‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖M A i j‖*‖z‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul,Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (norm_nonneg _)
        _ = (A s) i * ‖z‖ := by rw [← Finset.sum_mul,hRow]
        _ ≤ ‖A‖ * ‖z‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact (le_abs_self _).trans ((norm_le_pi_norm (A s) i).trans ((A.le_opNorm _).trans
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (norm_nonneg _))))
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (L A))
      intro x
      have t := finiteMaxRealForm n
      have hIx : ‖I x‖ ≤ ‖x‖ := (I.le_opNorm x).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2.2.1 (norm_nonneg x))
      calc
        _ = ‖Re (L A (I x))‖ := by rw [hRe₁,hReI]
        _ ≤ ‖L A (I x)‖ := (Re.le_opNorm _).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2.2.2.1 (norm_nonneg _))
        _ ≤ ‖L A‖*‖I x‖ := (L A).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left hIx (norm_nonneg _)
  have hOne : L 1 = 1 := by
    apply ContinuousLinearMap.ext
    intro z
    apply hExt
    · rw [hRe₁]; rfl
    · rw [hIm₁]; rfl
  have hMul (A B : R) : L (A*B) = L A * L B := by
    apply ContinuousLinearMap.ext
    intro z
    change L (A*B) z = L A (L B z)
    apply hExt
    · simp only [hRe₁]; rfl
    · simp only [hIm₁]; rfl
  have hZero : L 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    apply hExt
    · simp only [hRe₁,ContinuousLinearMap.zero_apply,map_zero]
    · simp only [hIm₁,ContinuousLinearMap.zero_apply,map_zero]
  have hAdd (A B : R) : L (A+B) = L A+L B := by
    apply ContinuousLinearMap.ext
    intro z
    apply hExt
    · simp only [hRe₁,ContinuousLinearMap.add_apply,map_add]
    · simp only [hIm₁,ContinuousLinearMap.add_apply,map_add]
  have hScalar (a : ℝ) (A : R) : L (a • A) = a • L A := by
    apply ContinuousLinearMap.ext
    intro z
    apply hExt
    · simp only [hRe₁,ContinuousLinearMap.smul_apply,map_smul]
    · simp only [hIm₁,ContinuousLinearMap.smul_apply,map_smul]
  let H : R →ₐ[ℝ] S :=
    { toFun := L
      map_one' := hOne
      map_mul' := hMul
      map_zero' := hZero
      map_add' := hAdd
      commutes' := fun a ↦ by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hScalar,hOne] }
  refine ⟨H,fun _ ↦ rfl,?_,?_,?_⟩
  · apply Isometry.of_dist_eq
    intro A B
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hNorm _
  · intro A
    apply ContinuousLinearMap.ext
    intro x
    change Re (L A (I x)) = A x
    rw [hLI,hReI]
  · intro A z
    have hCR (w : Z) : Re (C w) = Re w := by
      funext i
      exact Complex.conj_re _
    have hCI (w : Z) : Im (C w) = -Im w := by
      funext i
      exact Complex.conj_im _
    apply hExt
    · change Re (C (L A z)) = Re (L A (C z))
      rw [hCR,hRe₁,hRe₁,hCR]
    · change Im (C (L A z)) = Im (L A (C z))
      rw [hCI,hIm₁,hIm₁,hCI,map_neg]

end ForsytheCG
