module

public import RestartedCG.PrescribedComplexificationOperatorStatement
public import RestartedCG.PrescribedStateComplexification
public import RestartedCG.FiniteMaxComplexification
public import RestartedCG.PrescribedComplexVectorCoordinates

@[expose] public section


namespace ForsytheCG

set_option maxHeartbeats 1400000 in
theorem prescribedComplexificationOperator : PrescribedComplexificationOperator := by
  unfold PrescribedComplexificationOperator
  intro E C
  let Z := Fin 7 → ℂ
  let T := prescribedComplexStateEquiv
  let U := T.conjContinuousAlgEquiv
  have hT : ‖T.toContinuousLinearMap‖ ≤ 3 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    have h : ‖T x‖^2 ≤ 7*‖x‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        _ ≤ ∑ _ : Fin 7, ‖x‖^2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) 2
        _ = _ := by simp
    change ‖T x‖ ≤ 3*‖x‖
    nlinarith only [h,norm_nonneg (T x),norm_nonneg x,sq_nonneg ‖x‖]
  have hTin : ‖T.symm.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_one (norm_nonneg x))).mpr
    intro i
    change ‖x.ofLp i‖ ≤ 1*‖x‖
    rw [one_mul]
    exact PiLp.norm_apply_le x i
  have hUnorm (A : Z →L[ℂ] Z) : ‖U A‖ ≤ 3*‖A‖ := by
    rw [show U A = T.toContinuousLinearMap.comp (A.comp T.symm.toContinuousLinearMap) by
      rfl]
    calc
      _ ≤ ‖T.toContinuousLinearMap‖*‖A.comp T.symm.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 3*(‖A‖*1) := mul_le_mul hT
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left hTin (norm_nonneg _))) (norm_nonneg _) (by norm_num)
      _ = _ := by rw [mul_one]
  obtain ⟨C₀,hC₀,hIso,_,_⟩ := finiteMaxComplexification 7
  let L : (E →L[ℝ] E) →ₗ[ℝ] (C →L[ℂ] C) :=
    (U.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp C₀.toLinearMap
  have hBound (A : E →L[ℝ] E) : ‖L A‖ ≤ 3*‖A‖ := by
    have heq : ‖C₀ A‖ = ‖A‖ := by
      simpa only [map_zero,dist_eq_norm,sub_zero] using hIso.dist_eq A 0
    change ‖U (C₀ A)‖ ≤ _
    exact (hUnorm _).trans_eq (congrArg (fun s : ℝ ↦ 3*s) heq)
  let H := L.mkContinuous 3 hBound
  refine ⟨H,?_,LinearMap.mkContinuous_norm_le L (by norm_num) hBound⟩
  intro A
  apply ContinuousLinearMap.ext
  intro x
  change T (C₀ A (T.symm x)) = _
  rw [hC₀]
  have hT₀ := (prescribedStateComplexification (prescribedComplexVectorCoordinates 7) A).1 (T.symm x)
  rw [T.apply_symm_apply] at hT₀
  exact hT₀.symm

end ForsytheCG
