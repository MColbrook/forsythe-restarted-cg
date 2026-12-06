module

public import RestartedCG.PrescribedHopfCenterBoundStatement
public import RestartedCG.PrescribedPeriodicL2Bounds
public import RestartedCG.PrescribedHopfRayBounds

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

private theorem dyadicPos (n : ℤ) : 0 < supplementDyadic n := zpow_pos (by norm_num) _

set_option maxHeartbeats 950000 in
theorem prescribedHopfCenterBound : PrescribedHopfCenterBound := by
  classical
  intro X Z _ _ _ _ _ G z q ω ε profiles f H R W D w hH₀ hM hM₀ hW hI hLip
  have hD : 0 ≤ D := (dyadicPos _).le
  have hw : 0 ≤ w := (dyadicPos _).le
  let C := D*w^2*|ε|
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hD (sq_nonneg _)) (abs_nonneg _)
  have hR (θ : PrescribedPeriodCircle) : ‖R 0 ε θ-R 0 0 θ‖ ≤ C := by
    let U : ℝ → Z := fun s ↦ fderiv ℝ f ((s*ε) • W θ) (W θ)
    let V : ℝ → Z := fun _ ↦ fderiv ℝ f 0 (W θ)
    have hU : IntervalIntegrable U volume 0 1 := hI θ
    have hV : IntervalIntegrable V volume 0 1 := intervalIntegrable_const
    have hEq : R 0 ε θ-R 0 0 θ = -(∫ s in (0 : ℝ)..1, U s-V s) := by
      rw [intervalIntegral.integral_sub hU hV]
      dsimp only [R, prescribedHopfPointwise, Prod.fst_zero, Prod.snd_zero]
      change (_ - ∫ s in (0 : ℝ)..1, U s) -
        (_ - ∫ s in (0 : ℝ)..1, fderiv ℝ f ((s*0) • W θ) (W θ)) = _
      simp only [mul_zero, zero_smul]
      change (_ - ∫ s in (0 : ℝ)..1, U s) - (_ - ∫ s in (0 : ℝ)..1, V s) = _
      abel
    rw [hEq,norm_neg]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (fun s hs ↦ ?_)).trans_eq
      (by simp only [sub_zero,abs_one,mul_one])
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hs
    have hscale : ‖(s*ε) • W θ‖ ≤ |ε| * w := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs'.1]
      exact mul_le_mul (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs'.2 (abs_nonneg ε))
        (hW θ) (norm_nonneg _) (abs_nonneg _)
    change ‖(fderiv ℝ f ((s*ε) • W θ)) (W θ) - (fderiv ℝ f 0) (W θ)‖ ≤ _
    rw [← ContinuousLinearMap.sub_apply]
    calc
      _ ≤ ‖fderiv ℝ f ((s*ε) • W θ)-fderiv ℝ f 0‖*‖W θ‖ := (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (D*‖(s*ε) • W θ‖)*‖W θ‖ :=
        mul_le_mul_of_nonneg_right (hLip θ s hs') (norm_nonneg _)
      _ ≤ (D*(|ε| * w))*w := mul_le_mul (mul_le_mul_of_nonneg_left hscale hD) (hW θ)
        (norm_nonneg _) (mul_nonneg hD (mul_nonneg (abs_nonneg _) hw))
      _ = _ := by dsimp only [C]; ring
  have hRep : (H 0 ε : PrescribedPeriodCircle → Z) =ᵐ[volume] R 0 ε := by
    dsimp only [H,prescribedHopfOperator]
    rw [dif_pos hM]
    exact hM.coeFn_toLp
  have hRep₀ : (H 0 0 : PrescribedPeriodCircle → Z) =ᵐ[volume] R 0 0 := by
    dsimp only [H,prescribedHopfOperator]
    rw [dif_pos hM₀]
    exact hM₀.coeFn_toLp
  have hQ : ∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle), ‖(H 0 ε-H 0 0) θ‖ ≤ C := by
    filter_upwards [Lp.coeFn_sub (H 0 ε) (H 0 0),hRep,hRep₀] with θ hh h₁ h₀
    change (H 0 ε-H 0 0) θ = (H 0 ε) θ-(H 0 0) θ at hh
    rw [hh,h₁,h₀]
    exact hR θ
  have h := prescribedPeriodicL2Bound Z (H 0 ε-H 0 0) C hC hQ
  rw [hH₀,sub_zero] at h
  apply h.trans
  change Real.sqrt (2*Real.pi)*(D*w^2*|ε|) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right prescribedHopfRayBounds.2.2.2.le (abs_nonneg _)

end ForsytheCG
