module

public import RestartedCG.FiniteAffineWeightChartStatement

@[expose] public section


open scoped BigOperators NNReal

namespace RestartedCG

theorem finiteAffineWeightChart.{u} : FiniteAffineWeightChart.{u} := by
  intro ι _ _ p W D
  let V := {i : ι // i ≠ p} → ℝ
  have hsumOff (w : ι → ℝ) : (∑ i ∈ Finset.univ.erase p, w i) = ∑ i : {i : ι // i ≠ p}, w i :=
    Finset.sum_subtype _ (fun i ↦ by simp) _
  have hWp (v : V) : W v p = 1 - ∑ j, v j := dif_pos rfl
  have hWi (v : V) (i : ι) (hi : i ≠ p) : W v i = v ⟨i, hi⟩ := dif_neg hi
  have hsum (v : V) : (∑ i, W v i) = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), hsumOff]
    simp only [hWp, fun i : {i : ι // i ≠ p} ↦ hWi v i i.property]
    ring
  have hDW (v : V) : D (W v) = v := by
    funext i
    simp [D, W, weightCoordinatesWithout, reconstructUnitWeights, i.property]
  have hWD (w : ι → ℝ) (hw : (∑ i, w i) = 1) : W (D w) = w := by
    funext i
    by_cases hi : i = p
    · subst i
      have h := (Finset.sum_erase_add Finset.univ w (Finset.mem_univ p)).trans hw
      rw [hsumOff] at h
      simp only [W, D, reconstructUnitWeights, weightCoordinatesWithout, dif_pos rfl]
      linarith
    · simp [W, D, reconstructUnitWeights, weightCoordinatesWithout, hi]
  let F : V →L[ℝ] ℝ := ∑ j : {i : ι // i ≠ p}, ContinuousLinearMap.proj j
  have hF (v : V) : F v = ∑ j, v j := by
    simp only [F, ContinuousLinearMap.sum_apply]
    rfl
  have hW (v : V) : AnalyticAt ℝ W v := by
    apply AnalyticAt.pi
    intro i
    by_cases hi : i = p
    · subst i
      have hEq : (fun u ↦ W u p) = ((fun _ : V ↦ (1 : ℝ)) - ⇑F) := by
        funext u
        rw [hWp, Pi.sub_apply, hF]
      rw [hEq]
      exact (analyticAt_const (v := (1 : ℝ))).sub (F.analyticAt v)
    · let proj : V →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨i, hi⟩
      have hEq : (fun u ↦ W u i) = ⇑proj := by
        funext u
        exact hWi u i hi
      rw [hEq]
      exact proj.analyticAt v
  have hD (w : ι → ℝ) : AnalyticAt ℝ D w :=
    AnalyticAt.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (i : ι)).analyticAt w
  let L : NNReal := max 1 ‖F‖₊
  refine ⟨hsum, hDW, hWD, hW, hD, L, fun i ↦ LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  by_cases hi : i = p
  · subst i
    calc
      dist (W u p) (W v p) = dist (F u) (F v) := by
        simp only [hWp, hF, Real.dist_eq]
        rw [show 1 - (∑ j, u j) - (1 - ∑ j, v j) = -((∑ j, u j) - ∑ j, v j) by ring,
          abs_neg]
      _ ≤ (‖F‖₊ : ℝ) * dist u v := F.lipschitz.dist_le_mul u v
      _ ≤ _ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg
  · simp only [fun u ↦ hWi u i hi]
    refine (dist_le_pi_dist u v (⟨i, hi⟩ : {i : ι // i ≠ p})).trans ?_
    exact le_mul_of_one_le_left dist_nonneg (NNReal.coe_one ▸ NNReal.coe_le_coe.mpr (le_max_left _ _))

end RestartedCG
