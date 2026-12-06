module

public import RestartedCG.PrescribedLiteralNewtonFromJointStatement
public import RestartedCG.PrescribedLiteralNewtonBounds

@[expose] public section


open MeasureTheory Set Metric
open scoped Topology

namespace ForsytheCG

private theorem dyadicMul (i j : ℤ) :
    supplementDyadic i * supplementDyadic j = supplementDyadic (i+j) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

set_option maxHeartbeats 950000 in
theorem prescribedLiteralNewtonFromJoint : PrescribedLiteralNewtonFromJoint := by
  intro X Z _ _ _ _ _ G z q ω profiles E U Y H HJ S D₀ DJ hInv hD₀ hCen hDer hLip
  let ρ := supplementDyadic (-350000000)
  let ε := prescribedAmplitude
  let C := supplementDyadic 70000000
  let T := closedBall (0 : E) prescribedHopfRadius
  let I := ContinuousLinearMap.inl ℝ E ℝ
  have hρ : 0 < ρ := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hε : 0 ≤ ε := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hR : prescribedHopfRadius ≤ ρ := by
    unfold prescribedHopfRadius prescribedAmplitude
    rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm,dyadicMul,dyadicMul,dyadicMul]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hερ : ε ≤ ρ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hS₀ : (0 : U) ∈ S := mem_closedBall_self hρ.le
  have hSn : S ∈ 𝓝 (0 : U) := closedBall_mem_nhds _ hρ
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(v,(0 : ℝ))‖ ≤ 1*‖v‖
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
  have hSlice (u : E) (hu : u ∈ T) : (u,ε) ∈ S := by
    apply mem_closedBall_zero_iff.mpr
    rw [Prod.norm_def,Real.norm_of_nonneg hε]
    exact max_le ((mem_closedBall_zero_iff.mp hu).trans hR) hερ
  have hIder (e₀ : ℝ) (u : E) : HasFDerivAt (fun v ↦ (v,e₀)) I u := by
    have hConst : HasFDerivAt (fun _ : E ↦ e₀) (0 : E →L[ℝ] ℝ) u := hasFDerivAt_const _ _
    exact (hasFDerivAt_id u).prodMk hConst
  have hLin₀ : DJ 0 ∘L I = D₀.toContinuousLinearMap := by
    have hF : HasFDerivAt HJ (DJ 0) ((fun v : E ↦ (v,(0 : ℝ))) 0) :=
      (hDer 0 hS₀).2.hasFDerivAt hSn
    have h' := HasFDerivAt.comp (f := fun v : E ↦ (v,(0 : ℝ))) (g := HJ) (g' := DJ 0)
      (0 : E) hF (hIder 0 0)
    exact h'.unique hD₀
  let D := fun u : E ↦ (DJ (u,ε)).comp I
  apply prescribedLiteralNewtonBounds X Z G z q ω profiles D₀ D hInv hCen
    (fun u hu ↦ (hDer (u,ε) (hSlice u hu)).1)
  intro u hu
  have hDiff : HasFDerivWithinAt (fun v ↦ H v ε) (D u) T u := by
    have hOuter : HasFDerivWithinAt HJ (DJ (u,ε)) S ((fun v : E ↦ (v,ε)) u) :=
      (hDer (u,ε) (hSlice u hu)).2
    exact HasFDerivWithinAt.comp (f := fun v : E ↦ (v,ε)) (g := HJ) (g' := DJ (u,ε))
      u hOuter (hIder ε u).hasFDerivWithinAt (fun v hv ↦ hSlice v hv)
  refine ⟨hDiff,?_⟩
  have he : D u-D₀.toContinuousLinearMap = ((DJ (u,ε))-DJ 0).comp I := by
    rw [← hLin₀]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hDist : ‖(u,ε)-(0 : U)‖ ≤ ‖u‖+ε := by
    rw [sub_zero,Prod.norm_def,Real.norm_of_nonneg hε]
    exact max_le (le_add_of_nonneg_right hε) (le_add_of_nonneg_left (norm_nonneg u))
  rw [he]
  calc
    _ ≤ ‖DJ (u,ε)-DJ 0‖*‖I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C*‖(u,ε)-(0 : U)‖)*1 :=
      mul_le_mul (hLip 0 hS₀ (u,ε) (hSlice u hu)) hI (norm_nonneg _)
        (mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le (norm_nonneg _))
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hDist (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le

end ForsytheCG
