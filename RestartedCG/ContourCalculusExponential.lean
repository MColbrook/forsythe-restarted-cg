module

public import RestartedCG.ContourCalculusExponentialStatement
public import RestartedCG.FiniteContourCalculus
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section


open Set Metric NormedSpace Filter
open scoped Topology

namespace ForsytheCG

theorem normContourFunction_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) (f : ℂ → ℂ)
    (C D : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hf : ∀ z ∈ sphere c r, ‖f z‖ ≤ C) (hR : ∀ z ∈ sphere c r, ‖R z‖ ≤ D) :
    ‖contourFunction R c r f‖ ≤ r*(C*D) := by
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr
  intro z hz
  rw [norm_smul]
  exact mul_le_mul (hf _ hz) (hR _ hz) (norm_nonneg _) hC

private theorem contourFunction_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) (f g : ℂ → ℂ)
    (hR : ContinuousOn R (sphere c r)) (hf : ContinuousOn f (sphere c r))
    (hg : ContinuousOn g (sphere c r)) :
    contourFunction R c r (f-g) = contourFunction R c r f - contourFunction R c r g := by
  simp only [contourFunction, normalizedContourIntegral, Pi.sub_apply, sub_smul]
  have hF : ContinuousOn (fun z ↦ f z • R z) (sphere c r) := hf.smul hR
  have hG : ContinuousOn (fun z ↦ g z • R z) (sphere c r) := hg.smul hR
  rw [circleIntegral.integral_sub (hF.circleIntegrable hr) (hG.circleIntegrable hr), smul_sub]

private theorem boundedExpSeriesOn (f : ℂ → ℂ) (S : Set ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ z ∈ S, ‖f z‖ ≤ B) :
    TendstoUniformlyOn
      (fun n z ↦ ∑ j ∈ Finset.range n, ((j.factorial : ℂ)⁻¹) • (f z)^j)
      (Complex.exp ∘ f) atTop S := by
  let m : ℕ → ℝ := fun j ↦ ‖((j.factorial : ℝ)⁻¹) • B^j‖
  have hm : Summable m := norm_expSeries_summable' (𝕂 := ℝ) B
  have hMajor (j : ℕ) (z : ℂ) (hz : z ∈ S) : ‖((j.factorial : ℂ)⁻¹) • (f z)^j‖ ≤ m j := by
    dsimp only [m]
    rw [norm_smul, norm_smul, norm_pow, norm_pow, Real.norm_of_nonneg hB,
      norm_inv, norm_inv, Complex.norm_natCast, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf z hz) _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hu := tendstoUniformlyOn_tsum_nat (f := fun j z ↦ ((j.factorial : ℂ)⁻¹) • (f z)^j) hm hMajor
  have he : (fun z ↦ ∑' j, ((j.factorial : ℂ)⁻¹) • (f z)^j) = Complex.exp ∘ f := by
    funext z
    rw [(exp_series_hasSum_exp' (𝕂 := ℂ) (f z)).tsum_eq]
    rw [Complex.exp_eq_exp_ℂ]
    rfl
  rwa [he] at hu

set_option maxHeartbeats 1600000 in
theorem contourCalculusExponential : ContourCalculusExponential := by
  classical
  intro E _ _ _ _ ι _ A R c r F hr hDisj hR hOutside f hf
  obtain ⟨hOne, _, hAdd, hSmul, hMul, _⟩ := finiteContourCalculus E ι A R c r hr hDisj hR hOutside
  let P : ℕ → ℂ → ℂ := fun n ↦ ∑ j ∈ Finset.range n, ((j.factorial : ℂ)⁻¹) • f^j
  let p : ℂ → ℂ := Complex.exp ∘ f
  let H := fun f : ℂ → ℂ ↦ ∀ i, AnalyticOnNhd ℂ f (closedBall (c i) (r i))
  have hA (u v : ℂ → ℂ) (hu : H u) (hv : H v) : F (u+v) = F u+F v := hAdd u v hu hv
  have hM (u v : ℂ → ℂ) (hu : H u) (hv : H v) : F (u*v) = F u*F v := hMul u v hu hv
  have hS (u : ℂ → ℂ) (b : ℂ) : F (b • u) = b • F u := hSmul u b
  have hTerm (j : ℕ) (i : ι) : AnalyticOnNhd ℂ (((j.factorial : ℂ)⁻¹) • f^j)
      (closedBall (c i) (r i)) := by
    intro z hz
    exact (show AnalyticAt ℂ (fun _ : ℂ ↦ (j.factorial : ℂ)⁻¹) z from analyticAt_const).smul
      ((hf i z hz).pow j)
  have hAn (n : ℕ) (i : ι) : AnalyticOnNhd ℂ (P n) (closedBall (c i) (r i)) := by
    intro z hz
    change AnalyticAt ℂ (∑ j ∈ Finset.range n, ((j.factorial : ℂ)⁻¹) • f^j) z
    induction n with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
        (show AnalyticAt ℂ (0 : ℂ → ℂ) z from analyticAt_const)
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (hTerm n i z hz)
  have hPow (j : ℕ) : F (f^j) = (F f)^j := by
    induction j with
    | zero => simpa only [pow_zero] using hOne
    | succ j ih =>
      rw [pow_succ, hM _ _ (fun i ↦ (hf i).pow j) hf, ih, pow_succ]
  have hEval (n : ℕ) : F (P n) = ∑ j ∈ Finset.range n, ((j.factorial : ℂ)⁻¹) • (F f)^j := by
    induction n with
    | zero =>
      change F 0 = 0
      simpa only [zero_smul] using hS f 0
    | succ n ih =>
      change F (∑ j ∈ Finset.range (n+1), ((j.factorial : ℂ)⁻¹) • f^j) = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        hA (P n) _ (hAn n) (hTerm n), hS, hPow, ← ih]
  have hIndividual (i : ι) :
      Tendsto (fun n ↦ contourFunction R (c i) (r i) (P n)) atTop
        (𝓝 (contourFunction R (c i) (r i) p)) := by
    let S := sphere (c i) (r i)
    have hComp : IsCompact S := isCompact_sphere _ _
    have hfc : ContinuousOn f S := (hf i).continuousOn.mono sphere_subset_closedBall
    obtain ⟨B₀, hB₀⟩ := hComp.bddAbove_image hfc.norm
    obtain ⟨C₀, hC₀⟩ := hComp.bddAbove_image (hR i).norm
    let B := max 0 B₀
    let C := max 0 C₀
    have hB : 0 ≤ B := le_max_left _ _
    have hC : 0 ≤ C := le_max_left _ _
    have hFb (z : ℂ) (hz : z ∈ S) : ‖f z‖ ≤ B := (hB₀ ⟨z,hz,rfl⟩).trans (le_max_right _ _)
    have hRb (z : ℂ) (hz : z ∈ S) : ‖R z‖ ≤ C := (hC₀ ⟨z,hz,rfl⟩).trans (le_max_right _ _)
    have hUnif := boundedExpSeriesOn f S B hB hFb
    have hPC (n : ℕ) : ContinuousOn (P n) S := (hAn n i).continuousOn.mono sphere_subset_closedBall
    have hpc : ContinuousOn p S := Complex.continuous_exp.comp_continuousOn hfc
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let δ := ε/(r i*C+1)
    have hDen : 0 < r i*C+1 := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (mul_nonneg (hr i).le hC))
    have hδ : 0 < δ := div_pos hε hDen
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUnif δ hδ] with n hn
    rw [dist_eq_norm, ← contourFunction_sub R (c i) (r i) (hr i).le _ _ (hR i) (hPC n) hpc]
    have hN := normContourFunction_le R (c i) (r i) (P n-p) δ C (hr i).le hδ.le
      (fun z hz ↦ by
        have he := (hn z hz).le
        rw [dist_eq_norm, norm_sub_rev] at he
        simpa only [P, p, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Function.comp_def] using he)
      hRb
    exact hN.trans_lt (by
      rw [show r i*(δ*C) = (r i*C)*δ by ring]
      have he : (r i*C)*δ < (r i*C+1)*δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      have hEq : (r i*C+1)*δ = ε := by dsimp only [δ]; field_simp [hDen.ne']
      exact he.trans_eq hEq)
  have hP := tendsto_finset_sum (Finset.univ : Finset ι) (fun i _ ↦ hIndividual i)
  change Tendsto (fun n ↦ F (P n)) atTop (𝓝 (F p)) at hP
  simp_rw [hEval] at hP
  exact tendsto_nhds_unique hP ((exp_series_hasSum_exp' (𝕂 := ℂ) (F f)).tendsto_sum_nat)

end ForsytheCG
