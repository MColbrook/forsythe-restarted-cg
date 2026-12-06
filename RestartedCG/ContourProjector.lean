module

public import RestartedCG.ContourProjectorStatement
public import RestartedCG.GeneralizedResolvent

@[expose] public section


open Set Metric

namespace ForsytheCG

theorem contourIntegral_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) (x : E) (hr : 0 ≤ r)
    (hR : ContinuousOn R (sphere c r)) :
    (circleIntegral R c r) x = circleIntegral (fun z ↦ R z x) c r := by
  let L : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E x
  have hi : IntervalIntegrable (fun t : ℝ ↦ deriv (circleMap c r) t • R (circleMap c r t))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 r |>.mul continuous_const).continuousOn.smul
      (hR.comp (continuous_circleMap c r).continuousOn (fun t _ ↦ circleMap_mem_sphere c hr t))).intervalIntegrable
  change L (circleIntegral R c r) = _
  simp only [circleIntegral]
  rw [← L.intervalIntegral_comp_comm hi]
  simp only [Function.comp_def, map_smul, L, ContinuousLinearMap.apply_apply]

theorem contourProjector : ContourProjector := by
  classical
  intro E _ _ _ A R c eig r x m N hr hEig hN hR hInv
  by_cases hm : m = 0
  · simp only [hm, pow_zero, ContinuousLinearMap.one_apply] at hN
    subst x
    simp
  have hM : 0 < m := Nat.pos_of_ne_zero hm
  let K : ℕ → ℂ → E := fun j z ↦ ((z-eig)⁻¹)^(j+1) • (N^j) x
  have hK (j : ℕ) : ContinuousOn (K j) (sphere c r) := by
    apply (((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz ↦ ?_)).pow _).smul continuousOn_const
    exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hEig)
  have hSum (n : ℕ) : circleIntegral (fun z ↦ ∑ j ∈ Finset.range n, K j z) c r =
      ∑ j ∈ Finset.range n, circleIntegral (K j) c r := by
    induction n with
    | zero => simp [circleIntegral]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      have hA : CircleIntegrable (fun z ↦ ∑ j ∈ Finset.range m, K j z) c r :=
        (continuousOn_finsetSum _ (fun j _ ↦ hK j)).circleIntegrable hr.le
      rw [circleIntegral.integral_add hA ((hK m).circleIntegrable hr.le), ih]
  have he : circleIntegral (fun z ↦ R z x) c r = ∑ j ∈ Finset.range m, circleIntegral (K j) c r := by
    rw [← hSum m]
    exact circleIntegral.integral_congr hr.le fun z hz ↦
      generalizedResolvent E A (R z) eig z x m (ne_of_mem_of_not_mem hz hEig) hN (hInv z hz)
  have hScalar (j : ℕ) : circleIntegral (fun z : ℂ ↦ ((z-eig)⁻¹)^(j+1)) c r =
      if j = 0 ∧ eig ∈ ball c r then (2* (Real.pi : ℂ)*Complex.I) else 0 := by
    by_cases hj : j = 0
    · subst j
      simp only [Nat.zero_add, pow_one, true_and]
      split_ifs with hIn
      · exact circleIntegral.integral_sub_inv_of_mem_ball hIn
      · have hD : DifferentiableOn ℂ (fun z : ℂ ↦ (z-eig)⁻¹) (closedBall c r) := by
          apply (differentiableOn_id.sub (differentiableOn_const eig)).inv
          intro z hz
          apply sub_ne_zero.mpr
          intro he
          change z = eig at he
          have hz' : eig ∈ closedBall c r := he ▸ hz
          exact hEig (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz') (le_of_not_gt hIn)))
        exact (hD.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
    · rw [if_neg (fun h ↦ hj h.1)]
      have hfun : (fun z : ℂ ↦ ((z-eig)⁻¹)^(j+1)) = (fun z : ℂ ↦ (z-eig)^(-(j+1 : ℕ) : ℤ)) := by
        funext z
        rw [inv_pow, zpow_neg, zpow_natCast]
      rw [hfun]
      exact circleIntegral.integral_sub_zpow_of_ne (by omega) c eig r
  have hTerm (j : ℕ) : circleIntegral (K j) c r =
      if j = 0 ∧ eig ∈ ball c r then (2*(Real.pi : ℂ)*Complex.I) • x else 0 := by
    change circleIntegral (fun z ↦ ((z-eig)⁻¹)^(j+1) • (N^j) x) c r = _
    rw [circleIntegral.integral_smul_const, hScalar]
    split_ifs with hj
    · simp [hj.1]
    · exact zero_smul _ _
  rw [normalizedContourIntegral, ContinuousLinearMap.smul_apply, contourIntegral_apply R c r x hr.le hR, he]
  simp only [hTerm]
  rw [Finset.sum_eq_single 0]
  · simp only [true_and]
    split_ifs
    · have hp : (2*(Real.pi : ℂ)*Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
      rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
    · exact smul_zero _
  · intro j _ hj
    simp [hj]
  · intro hf
    exact (hf (Finset.mem_range.mpr hM)).elim

end ForsytheCG
