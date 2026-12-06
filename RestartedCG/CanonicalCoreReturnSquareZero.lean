module

public import RestartedCG.CanonicalCoreReturnSquareZeroStatement
public import RestartedCG.FiniteAffineWeightChart
public import RestartedCG.CanonicalMultiplierFlatness
public import RestartedCG.CanonicalEnergyChangeFlatness

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

theorem canonicalCoreReturnSquareZero.{u} : CanonicalCoreReturnSquareZero.{u} := by
  intro ι _ _ s lam p u W T H P w G hd₀ hd₁ hH₀ hH₁eq hProduct
  let D := weightCoordinatesWithout p
  let V := {i : ι // i ≠ p} → ℝ
  let F := T ∘ T
  let B (v : ι → ℝ) (i : ι) :=
    ((P v).eval (lam i) * (P (T v)).eval (lam i) / H (T v)) ^ 2
  let b (v : V) (i : {i : ι // i ≠ p}) := B (W v) i
  let r (v : V) := H (T (W v)) / H (W v)
  obtain ⟨hSum, hDW, hWD, hW, hD, _⟩ := finiteAffineWeightChart p
  obtain ⟨hFixed, hFlat⟩ := canonicalMultiplierFlatness s lam w hd₀ hd₁ hH₀ hH₁eq hProduct
  have hH₁ : H (T w) ≠ 0 := hH₁eq ▸ hH₀
  have hGfixed : G u = u := by
    change D (T (T (W u))) = u
    rw [show T (T (W u)) = W u from hFixed]
    exact hDW u
  have hT : AnalyticAt ℝ T w := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀
  have hF : AnalyticAt ℝ F w :=
    (analyticAt_generalMonicSquaredWeightMap s lam hd₁ hH₁).comp hT
  have hG : AnalyticAt ℝ G u := by
    have hInner : AnalyticAt ℝ (F ∘ W) u := hF.comp (hW u)
    have hOuter : AnalyticAt ℝ D ((F ∘ W) u) := hD _
    have h := hOuter.comp hInner
    exact h
  have hTsum (v : ι → ℝ) (hv : H v ≠ 0) : (∑ i, T v i) = 1 := by
    simp only [T, generalMonicSquaredWeightMap, ← Finset.sum_div]
    exact div_self hv
  have hH : AnalyticAt ℝ H w := analyticAt_canonicalMonicEnergy s lam hd₀
  have hHT : AnalyticAt ℝ (H ∘ T) w := (analyticAt_canonicalMonicEnergy s lam hd₁).comp hT
  have hHChart : AnalyticAt ℝ (H ∘ W) u := hH.comp (hW u)
  have hHTChart : AnalyticAt ℝ ((H ∘ T) ∘ W) u := hHT.comp (hW u)
  have hReg₀ : ∀ᶠ v in 𝓝 u, H (W v) ≠ 0 := hHChart.continuousAt.eventually_ne hH₀
  have hReg₁ : ∀ᶠ v in 𝓝 u, H (T (W v)) ≠ 0 := hHTChart.continuousAt.eventually_ne hH₁
  have hGerm : ∀ᶠ v in 𝓝 u, W (G v) = F (W v) := by
    filter_upwards [hReg₁] with v hv
    exact hWD _ (hTsum (T (W v)) hv)
  have hB (i : ι) : AnalyticAt ℝ (fun v ↦ B v i) w := by
    have hP : AnalyticAt ℝ (fun v ↦ (P v).eval (lam i)) w :=
      analyticAt_canonicalMonicPolynomial_eval s lam hd₀ (lam i)
    have hPT : AnalyticAt ℝ (fun v ↦ (P (T v)).eval (lam i)) w :=
      (analyticAt_canonicalMonicPolynomial_eval s lam hd₁ (lam i)).comp hT
    exact (((hP.mul hPT).div hHT hH₁).pow 2)
  have hb : AnalyticAt ℝ b u := by
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℝ ((fun v ↦ B v (i : ι)) ∘ W) u
    exact (hB i).comp (hW u)
  have hb₀ (i : {i : ι // i ≠ p}) : b u i = 1 := (hFlat i).1
  have hr₀ : r u = 1 := by
    change H (T w) / H w = 1
    rw [hH₁eq, div_self hH₀]
  have hEnergy := canonicalEnergyChangeFlatness s lam w hd₀ hd₁ hH₀ hH₁ hProduct
  have hrDiff : HasFDerivAt (fun v ↦ H (T (W v)) - H (W v)) (0 : V →L[ℝ] ℝ) u := by
    have h := hEnergy.comp u (hW u).differentiableAt.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun v ↦ by
      change H (T (W v)) - H (W v) = H (T (W v)) * (∑ i, W v i) - H (W v)
      rw [hSum, mul_one]
  have hr : HasFDerivAt r (0 : V →L[ℝ] ℝ) u := by
    have hInv : DifferentiableAt ℝ (fun v ↦ (H (W v))⁻¹) u :=
      hHChart.differentiableAt.inv hH₀
    have h := hrDiff.mul hInv.hasFDerivAt
    change HasFDerivAt (fun v ↦ (H (T (W v)) - H (W v)) * (H (W v))⁻¹) _ u at h
    have hz : H (T (W u)) - H (W u) = 0 := sub_eq_zero.mpr hH₁eq
    have h₀ : HasFDerivAt (fun v ↦ (H (T (W v)) - H (W v)) * (H (W v))⁻¹)
        (0 : V →L[ℝ] ℝ) u := by
      simpa only [hz, zero_smul, smul_zero, add_zero] using h
    have h₁ := h₀.add (hasFDerivAt_const (x := u) (c := (1 : ℝ)))
    rw [add_zero] at h₁
    apply h₁.congr_of_eventuallyEq
    filter_upwards [hReg₀] with v hv
    change H (T (W v)) / H (W v) = (H (T (W v)) - H (W v)) * (H (W v))⁻¹ + 1
    field_simp
    ring
  let g' := fderiv ℝ G u
  let b' := fderiv ℝ b u
  have hgb : HasFDerivAt (fun v ↦ b (G v) - b v) (0 : V →L[ℝ] V) u := by
    apply hasFDerivAt_pi'.2
    intro i
    rw [ContinuousLinearMap.comp_zero]
    have h := (hFlat (i : ι)).2.comp u (hW u).differentiableAt.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hGerm] with v hv
    change B (W (G v)) i - B (W v) i = B (F (W v)) i - B (W v) i
    rw [hv]
  have hbG : HasFDerivAt b b' (G u) := hGfixed.symm ▸ hb.differentiableAt.hasFDerivAt
  have hComp := (hbG.comp u hG.differentiableAt.hasFDerivAt).sub hb.differentiableAt.hasFDerivAt
  change HasFDerivAt (fun v ↦ b (G v) - b v) (b'.comp g' - b') u at hComp
  have hCompZero := hComp.fderiv.symm.trans hgb.fderiv
  have hCancel (z : V) : b' ((g' - 1) z) = 0 := by
    have he := DFunLike.congr_fun hCompZero z
    simpa only [sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, zero_apply, map_sub] using he
  have hRow (i : {i : ι // i ≠ p}) : HasFDerivAt (fun v ↦ G v i)
      (ContinuousLinearMap.proj i + u i • (ContinuousLinearMap.proj i).comp b') u := by
    have hi := hasFDerivAt_apply (𝕜 := ℝ) i u
    have hbi := (hasFDerivAt_pi'.1 hb.differentiableAt.hasFDerivAt) i
    have h := (hi.mul hbi).mul hr
    change HasFDerivAt (fun v ↦ v i * b v i * r v) _ u at h
    have h' : HasFDerivAt (fun v ↦ v i * b v i * r v)
        (ContinuousLinearMap.proj i + u i • (ContinuousLinearMap.proj i).comp b') u := by
      simpa only [hb₀, hr₀, one_smul, smul_zero, zero_add, add_zero, add_comm] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [hReg₀, hReg₁] with v hv hv'
    have hWeight : W v i = v i := dif_neg i.property
    change T (T (W v)) i = v i * b v i * r v
    rw [show T (T (W v)) i = T (W v) i * (P (T (W v))).eval (lam i) ^ 2 / H (T (W v)) from rfl,
      show T (W v) i = W v i * (P (W v)).eval (lam i) ^ 2 / H (W v) from rfl, hWeight]
    dsimp only [b, B, r]
    field_simp [hv, hv'] <;> ring
  have hN (z : V) (i : {i : ι // i ≠ p}) : ((g' - 1) z) i = u i * (b' z) i := by
    have ha := (hasFDerivAt_apply (𝕜 := ℝ) i (G u)).comp u hG.differentiableAt.hasFDerivAt
    have he := DFunLike.congr_fun (ha.fderiv.symm.trans (hRow i).fderiv) z
    change (g' z) i = z i + u i * (b' z) i at he
    change (g' z) i - z i = _
    linarith
  refine ⟨hGfixed, ?_⟩
  rw [show fderiv ℝ G u = g' from rfl, pow_two]
  ext z i
  change ((g' - 1) ((g' - 1) z)) i = 0
  rw [hN, hCancel, Pi.zero_apply, mul_zero]

end RestartedCG
