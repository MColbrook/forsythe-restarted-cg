module

public import RestartedCG.PrescribedLiteralNewtonBoundsStatement
public import RestartedCG.QuarticExampleContractions

@[expose] public section


open MeasureTheory Set Metric

namespace ForsytheCG

theorem prescribedLiteralNewtonBounds : PrescribedLiteralNewtonBounds := by
  classical
  intro X Z _ _ _ _ _ G z q ω profiles E Y R H S D₀ D hInv hCentre hMem hD
  let ε := prescribedAmplitude
  let C := supplementDyadic 70000000
  let M := C*(prescribedHopfRadius+ε)
  let F : E → Y := fun u ↦ H u ε-D₀ u
  have hε : 0 < ε := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hC : 0 ≤ C := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hCap : supplementDyadic 30000000 ≤ C := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hCentre' : ‖H 0 ε‖ ≤ C*ε := hCentre.trans (mul_le_mul_of_nonneg_right hCap hε.le)
  have hF (u : E) (hu : u ∈ S) :
      HasFDerivWithinAt F (D u-D₀.toContinuousLinearMap) S u :=
    (hD u hu).1.sub D₀.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
  have hD' (u : E) (hu : u ∈ S) : ‖D u-D₀.toContinuousLinearMap‖ ≤ M :=
    ((hD u hu).2).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mem_closedBall_zero_iff.mp hu) le_rfl) hC)
  have hDiff (u v : E) (hu : ‖u‖ ≤ prescribedHopfRadius) (hv : ‖v‖ ≤ prescribedHopfRadius) :
      ‖H u ε-H v ε-D₀ (u-v)‖ ≤ M*‖u-v‖ := by
    have hS : Convex ℝ S := convex_closedBall _ _
    have h := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hD'
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
    have he : H u ε-H v ε-D₀ (u-v) = F u-F v := by
      dsimp only [F]
      rw [map_sub]
      abel
    rw [he]
    exact h
  obtain ⟨u,hu,hUnique⟩ := prescribedHopfNewtonContraction E Y H D₀ hInv hCentre' hDiff
  have hMeas := hMem u (mem_closedBall_zero_iff.mpr hu.1)
  have hR : (H u ε : PrescribedPeriodCircle → Z) =ᵐ[volume] R u ε := by
    change (prescribedHopfOperator G z q ω profiles u ε : PrescribedPeriodCircle → Z) =ᵐ[volume] _
    rw [prescribedHopfOperator,dif_pos hMeas]
    exact hMeas.coeFn_toLp
  have hEq : ∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle), R u ε θ = 0 := by
    rw [show H u ε = 0 from hu.2] at hR
    filter_upwards [hR,Lp.coeFn_zero (E := Z) (p := 2) (μ := (volume : Measure PrescribedPeriodCircle))]
      with θ hθ h₀
    exact hθ.symm.trans h₀
  exact ⟨u,⟨hu.1,hu.2,hEq⟩,fun v hv ↦ hUnique v ⟨hv.1,hv.2.1⟩⟩

end ForsytheCG
