module

public import RestartedCG.ContourCalculusStepStatement
public import RestartedCG.ContourProjector

@[expose] public section


open Set Metric

namespace ForsytheCG

theorem contourDslopeAnalytic (a : ℂ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (dslope f a) U := by
  intro z hz
  by_cases h : z = a
  · subst z
    obtain ⟨p, hp⟩ := hf a hz
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have ha : AnalyticAt ℂ (slope f a) z := by
      change AnalyticAt ℂ (fun z ↦ (z-a)⁻¹ • (f z-f a)) z
      exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)).smul
        ((hf z hz).sub analyticAt_const)
    exact ha.congr (dslope_eventuallyEq_slope_of_ne f h).symm

theorem normalizedContourIntegral_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (u v : ℂ → E) (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hu : ContinuousOn u (sphere c r)) (hv : ContinuousOn v (sphere c r)) :
    normalizedContourIntegral (u+v) c r =
      normalizedContourIntegral u c r + normalizedContourIntegral v c r := by
  change normalizedContourIntegral (fun z ↦ u z+v z) c r = _
  simp only [normalizedContourIntegral]
  rw [circleIntegral.integral_add (hu.circleIntegrable hr) (hv.circleIntegrable hr), smul_add]

theorem normalizedContourIntegral_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (u : ℂ → E) (c : ℂ) (r : ℝ) (b : ℂ) :
    normalizedContourIntegral (b • u) c r = b • normalizedContourIntegral u c r := by
  change normalizedContourIntegral (fun z ↦ b • u z) c r = _
  simp only [normalizedContourIntegral, circleIntegral.integral_smul]
  exact smul_comm _ _ _

theorem normalizedContourIntegral_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u v : ℂ → E) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) (h : EqOn u v (sphere c r)) :
    normalizedContourIntegral u c r = normalizedContourIntegral v c r := by
  rw [normalizedContourIntegral, normalizedContourIntegral, circleIntegral.integral_congr hr h]

theorem normalizedContourIntegral_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hR : ContinuousOn R (sphere c r)) (x : E) :
    normalizedContourIntegral R c r x = normalizedContourIntegral (fun z ↦ R z x) c r := by
  simp only [normalizedContourIntegral, ContinuousLinearMap.smul_apply, contourIntegral_apply R c r x hr hR]

theorem contourCalculusStep : ContourCalculusStep := by
  intro E _ _ _ A R c a r f x F P N hr hf hR hInv
  let g := dslope f a
  have hg : AnalyticOnNhd ℂ g (closedBall c r) := contourDslopeAnalytic a hf
  have hfc := hf.continuousOn.mono (sphere_subset_closedBall : sphere c r ⊆ closedBall c r)
  have hgc := hg.continuousOn.mono (sphere_subset_closedBall : sphere c r ⊆ closedBall c r)
  have hRx : ContinuousOn (fun z ↦ R z x) (sphere c r) := hR.clm_apply continuousOn_const
  have hRN : ContinuousOn (fun z ↦ R z (N x)) (sphere c r) := hR.clm_apply continuousOn_const
  let u : ℂ → E := fun z ↦ f a • R z x
  let v : ℂ → E := fun z ↦ g z • R z (N x)
  let w : ℂ → E := fun z ↦ g z • x
  have hu : ContinuousOn u (sphere c r) := continuousOn_const.smul hRx
  have hv : ContinuousOn v (sphere c r) := hgc.smul hRN
  have hw : ContinuousOn w (sphere c r) := hgc.smul continuousOn_const
  have hz₀ : circleIntegral g c r = 0 :=
    (hg.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr
  have hw₀ : normalizedContourIntegral w c r = 0 := by
    rw [normalizedContourIntegral, show w = fun z ↦ g z • x from rfl,
      circleIntegral.integral_smul_const, hz₀, zero_smul, smul_zero]
  have hpoint : EqOn (fun z ↦ f z • R z x) ((u+v)+w) (sphere c r) := by
    intro z hz
    have hLin : (z • (1 : E →L[ℂ] E)-A) x = (z-a) • x - N x := by
      simp only [N, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, sub_smul]
      abel
    have he := hInv z hz x
    rw [hLin, map_sub, map_smul] at he
    have hN' : (z-a) • R z x = R z (N x) + x :=
      ((sub_eq_iff_eq_add).mp he).trans (add_comm _ _)
    change f z • R z x = u z + v z + w z
    calc
      _ = ((z-a) • dslope f a z + f a) • R z x := by rw [sub_smul_dslope, sub_add_cancel]
      _ = _ := by
        rw [add_smul, smul_eq_mul, mul_comm (z-a), mul_smul, hN', smul_add]
        change g z • R z (N x) + g z • x + f a • R z x = _
        dsimp only [u,v,w]
        abel
  change contourFunction R c r f x = f a • normalizedContourIntegral R c r x +
    contourFunction R c r g (N x)
  simp only [contourFunction]
  rw [normalizedContourIntegral_apply (fun z ↦ f z • R z) c r hr (hfc.smul hR) x,
    normalizedContourIntegral_apply R c r hr hR x,
    normalizedContourIntegral_apply (fun z ↦ g z • R z) c r hr (hgc.smul hR) (N x)]
  simp only [ContinuousLinearMap.smul_apply]
  rw [normalizedContourIntegral_congr _ _ c r hr hpoint,
    normalizedContourIntegral_add _ _ c r hr (hu.add hv) hw, hw₀, add_zero,
    normalizedContourIntegral_add _ _ c r hr hu hv]
  rw [show u = f a • (fun z ↦ R z x) from rfl, normalizedContourIntegral_smul]

end ForsytheCG
