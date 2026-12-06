module

public import RestartedCG.UniformIntervalJetStatement

@[expose] public section


open Set Metric MeasureTheory

namespace ForsytheCG

private theorem normUnitIntervalIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (C : ℝ) (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ C) :
    ‖∫ s in (0 : ℝ)..1, f s‖ ≤ C := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
    (fun s hs ↦ h s (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hs))
  simpa only [sub_zero, abs_one, mul_one] using he

theorem uniformIntervalJet : UniformIntervalJet := by
  intro X Z _ _ _ _ _ S f L C F DF hS hC hMeas hDer hLip
  constructor
  · intro x hx y hy
    change ‖(∫ s in (0 : ℝ)..1, L s y) - ∫ s in (0 : ℝ)..1, L s x‖ ≤ _
    rw [← intervalIntegral.integral_sub (hMeas y hy).2 (hMeas x hx).2]
    exact normUnitIntervalIntegral _ _ fun s hs ↦ hLip s hs x hx y hy
  · intro x hx y hy
    let d := ‖y-x‖
    let B := S ∩ closedBall x d
    let v := y-x
    have hB : Convex ℝ B := hS.inter (convex_closedBall _ _)
    have hxB : x ∈ B := ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
    have hyB : y ∈ B := ⟨hy, mem_closedBall.mpr (by rw [dist_eq_norm])⟩
    have hTaylor (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        ‖f s y-f s x-L s x (y-x)‖ ≤ C*d^2 := by
      let R := fun w ↦ f s w-f s x-L s x (w-x)
      have hR (w : X) (hw : w ∈ B) :
          HasFDerivWithinAt R (L s w-L s x) B w := by
        have hId : HasFDerivWithinAt (fun y : X ↦ y-x) (ContinuousLinearMap.id ℝ X) B w :=
          ((hasFDerivAt_id w).sub_const x).hasFDerivWithinAt
        have hLinear : HasFDerivWithinAt (fun y : X ↦ L s x (y-x)) (L s x) B w := by
          simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
            ((L s x).hasFDerivAt.comp_hasFDerivWithinAt w hId)
        exact (((hDer s hs w hw.1).mono inter_subset_left).sub_const (f s x)).sub hLinear
      have hR' (w : X) (hw : w ∈ B) : ‖L s w-L s x‖ ≤ C*d := by
        apply (hLip s hs x hx w hw.1).trans
        exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using mem_closedBall.mp hw.2) hC
      have he := hB.norm_image_sub_le_of_norm_hasFDerivWithin_le hR hR' hxB hyB
      have hRx : R x = 0 := by simp [R]
      rw [hRx,sub_zero,mul_assoc,← pow_two] at he
      exact he
    have hEval :
        DF x v = ∫ s in (0 : ℝ)..1, L s x v := by
      let A : (X →L[ℝ] Z) →L[ℝ] Z := ContinuousLinearMap.apply ℝ Z v
      exact (A.intervalIntegral_comp_comm (hMeas x hx).2).symm
    change ‖(∫ s in (0 : ℝ)..1, f s y)-(∫ s in (0 : ℝ)..1, f s x)-DF x v‖ ≤ _
    rw [hEval, ← intervalIntegral.integral_sub (hMeas y hy).1 (hMeas x hx).1]
    have hLI : IntervalIntegrable (fun s ↦ L s x v) volume 0 1 := by
      let A : (X →L[ℝ] Z) →L[ℝ] Z := ContinuousLinearMap.apply ℝ Z v
      exact ⟨A.integrable_comp (hMeas x hx).2.1,A.integrable_comp (hMeas x hx).2.2⟩
    rw [← intervalIntegral.integral_sub ((hMeas y hy).1.sub (hMeas x hx).1) hLI]
    exact normUnitIntervalIntegral _ _ hTaylor

end ForsytheCG
