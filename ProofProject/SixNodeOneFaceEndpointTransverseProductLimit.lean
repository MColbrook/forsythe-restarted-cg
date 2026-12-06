module

public import ProofProject.SixNodeOneFaceTransverseProductCoprime

@[expose] public section


/-!
# One-face endpoint limits

This module treats the calculus step used at a one-face endpoint. Along an
actual fixed-sheet path whose missing signed amplitude is `q`, the reduced
colon coefficient has the form `q * a q`. Its vertical derivative at the
endpoint is therefore the limiting scalar `a 0`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

/-- The selected lower recovery unit stays strictly positive when only the
lower root is on its endpoint and the upper root remains in its open gap. -/
theorem sixNodeExplicitLowerEndpointRecoveryUnit_oneFace_base_pos
    {lam base : Fin 6 → ℝ} {alpha : Fin 6} {sigma : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hC : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeExplicitLowerEndpointRecoveryUnit alpha lam base
      (lam alpha) sigma := by
  rcases halpha with rfl | rfl
  · rw [sixNodeExplicitLowerEndpointRecoveryUnit, if_pos rfl]
    unfold sixNodeExplicitLowerLeftEndpointRecoveryUnit
    have h1sigma : lam 1 < sigma :=
      (hord.2.1.trans hord.2.2.1).trans hsigma.1
    exact div_pos
      (div_pos
        (mul_pos (mul_pos hC (sixNodeNodalWeight_one_pos hord))
          (sub_pos.mpr h1sigma)) hP.2.1)
      (sub_pos.mpr hord.2.1)
  · rw [sixNodeExplicitLowerEndpointRecoveryUnit,
      if_neg (by decide : (2 : Fin 6) ≠ 1)]
    unfold sixNodeExplicitLowerRightEndpointRecoveryUnit
    have h2sigma : lam 2 < sigma := hord.2.2.1.trans hsigma.1
    exact div_pos
      (div_pos
        (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg hC (sixNodeNodalWeight_two_neg hord))
          (sub_neg.mpr h2sigma)) hP.2.2.1)
      (sub_pos.mpr hord.2.1)

/-- The selected upper recovery unit stays strictly positive when only the
upper root is on its endpoint and the lower root remains in its open gap. -/
theorem sixNodeExplicitUpperEndpointRecoveryUnit_oneFace_base_pos
    {lam base : Fin 6 → ℝ} {alpha : Fin 6} {rho : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hC : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hrho : rho ∈ Ioo (lam 1) (lam 2)) :
    0 < sixNodeExplicitUpperEndpointRecoveryUnit alpha lam base
      rho (lam alpha) := by
  rcases halpha with rfl | rfl
  · rw [sixNodeExplicitUpperEndpointRecoveryUnit, if_pos rfl]
    unfold sixNodeExplicitUpperLeftEndpointRecoveryUnit
    have hrho3 : rho < lam 3 :=
      hrho.2.trans (hord.2.2.1)
    exact div_pos
      (div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg
          (mul_pos hC (sixNodeNodalWeight_three_pos hord))
          (sub_neg.mpr hrho3)) hP.2.2.2.1)
      (sub_pos.mpr hord.2.2.2.1)
  · rw [sixNodeExplicitUpperEndpointRecoveryUnit,
      if_neg (by decide : (4 : Fin 6) ≠ 3)]
    unfold sixNodeExplicitUpperRightEndpointRecoveryUnit
    have hrho4 : rho < lam 4 :=
      (hrho.2.trans hord.2.2.1).trans hord.2.2.2.1
    exact div_pos
      (div_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hC (sixNodeNodalWeight_four_neg hord))
          (sub_pos.mpr hrho4)) hP.2.2.2.2.1)
      (sub_pos.mpr hord.2.2.2.1)

/-- Equality on a punctured right germ extends to the base point for two
continuous scalar germs. -/
theorem oneFace_rightGerm_eq_at_zero
    {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (heq : ∀ᶠ q in nhds 0, 0 < q → f q = g q) :
    f 0 = g 0 := by
  let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hs : Tendsto s atTop (nhds 0) := by
    simpa only [s, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heqAlong : ∀ᶠ n in atTop, f (s n) = g (s n) := by
    have hpull := hs.eventually heq
    filter_upwards [hpull] with n hn
    exact hn (by dsimp only [s]; positivity)
  have hlimF : Tendsto (fun n ↦ f (s n)) atTop (nhds (f 0)) :=
    hf.tendsto.comp hs
  have hlimG : Tendsto (fun n ↦ f (s n)) atTop (nhds (g 0)) := by
    apply (hg.tendsto.comp hs).congr'
    exact heqAlong.mono fun _ h ↦ h.symm
  exact tendsto_nhds_unique hlimF hlimG

/-- A right-hand factor identity identifies the vertical derivative of a
one-face colon coefficient.  The path is required to have first jet exactly
the missing-amplitude direction; all retained coordinates are therefore
second order. -/
theorem oneFaceColon_vertical_fderiv_eq_of_right_factor_path
    {alpha : Fin 6}
    {colonAmp : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolon : DifferentiableAt ℝ colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    {p : ℝ → SixNodeOneFaceWeightChartSpace alpha}
    (hp : HasDerivAt p (0, 1) 0)
    (hpzero : p 0 = sixNodeOneFaceWeightChartOrigin alpha)
    {a : ℝ → ℝ}
    (ha : ContinuousAt a 0)
    (heq : ∀ᶠ q in nhds 0, 0 < q →
      colonAmp (p q) = q * a q) :
    fderiv ℝ colonAmp (sixNodeOneFaceWeightChartOrigin alpha) (0, 1) =
      a 0 := by
  let g : ℝ → ℝ := fun q ↦ colonAmp (p q)
  have hpcont : ContinuousAt p 0 := hp.continuousAt
  have hgcont : ContinuousAt g 0 := by
    simpa only [g, Function.comp_def] using
      hcolon.continuousAt.comp_of_eq hpcont hpzero
  have hrhs : ContinuousAt (fun q : ℝ ↦ q * a q) 0 :=
    continuousAt_id.mul ha
  have hgzero : g 0 = 0 := by
    have hzero := oneFace_rightGerm_eq_at_zero hgcont hrhs (by
      simpa only [g] using heq)
    simpa using hzero
  have hgderiv : HasDerivAt g
      (fderiv ℝ colonAmp (sixNodeOneFaceWeightChartOrigin alpha) (0, 1))
      0 := by
    have hraw := hcolon.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hpzero.symm
    simpa only [g, Function.comp_def] using hraw
  have heqRight : ∀ᶠ q in nhdsWithin (0 : ℝ) (Ioi 0),
      g q = q * a q := by
    filter_upwards [heq.filter_mono inf_le_left,
      self_mem_nhdsWithin] with q hq hqpos
    exact hq hqpos
  have hslope : ∀ᶠ q in nhdsWithin (0 : ℝ) (Ioi 0),
      q⁻¹ • (g (0 + q) - g 0) = a q := by
    filter_upwards [heqRight, self_mem_nhdsWithin] with q hq hqpos
    rw [zero_add, hgzero, hq, sub_zero]
    change q⁻¹ * (q * a q) = a q
    have hq0 : q ≠ 0 := ne_of_gt hqpos
    field_simp [hq0]
  have hlimDeriv : Tendsto a (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (fderiv ℝ colonAmp
        (sixNodeOneFaceWeightChartOrigin alpha) (0, 1))) := by
    exact hgderiv.tendsto_slope_zero_right.congr' hslope
  have hlimA : Tendsto a (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (a 0)) :=
    ha.tendsto.mono_left inf_le_left
  exact tendsto_nhds_unique hlimDeriv hlimA

/-- Positive limiting scalar gives the endpoint colon sign required
by the fixed-forward barrier. -/
theorem oneFaceColon_vertical_fderiv_pos_of_right_factor_path
    {alpha : Fin 6}
    {colonAmp : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hcolon : DifferentiableAt ℝ colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha))
    {p : ℝ → SixNodeOneFaceWeightChartSpace alpha}
    (hp : HasDerivAt p (0, 1) 0)
    (hpzero : p 0 = sixNodeOneFaceWeightChartOrigin alpha)
    {a : ℝ → ℝ}
    (ha : ContinuousAt a 0) (haPos : 0 < a 0)
    (heq : ∀ᶠ q in nhds 0, 0 < q →
      colonAmp (p q) = q * a q) :
    0 < fderiv ℝ colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) (0, 1) := by
  rw [oneFaceColon_vertical_fderiv_eq_of_right_factor_path
    hcolon hp hpzero ha heq]
  exact haPos

end

end ProofProject
