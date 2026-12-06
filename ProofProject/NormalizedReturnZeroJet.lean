module

public import ProofProject.AnalyticNormalizedReturnSquare
public import ProofProject.AnalyticPairSquareZeroJet

@[expose] public section


/-!
# The first jet after exact return-gap normalization

At a fixed state the current normal is zero and the two gaps agree.
Consequently the first jet of the normalized increment vanishes as soon
as the first jet of the unnormalized increment vanishes.  No estimate for
the gap increment, and no coprimality hypothesis, is needed for this step.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalizedReturn_hasFDerivAt_zero_of_zero_jet
    {returned current gapReturn gap : E → ℝ} {x : E}
    (hr : DifferentiableAt ℝ returned x)
    (hc : DifferentiableAt ℝ current x)
    (hgr : DifferentiableAt ℝ gapReturn x)
    (hg : DifferentiableAt ℝ gap x)
    (hc0 : current x = 0) (hr0 : returned x - current x = 0)
    (hd : fderiv ℝ (fun y ↦ returned y - current y) x = 0)
    (hgEq : gapReturn x = gap x) (hgNe : gap x ≠ 0) :
    (-(returned x) / gapReturn x + current x / gap x = 0) ∧
      HasFDerivAt (fun y ↦ -returned y / gapReturn y + current y / gap y)
        (0 : E →L[ℝ] ℝ) x := by
  have hrZero : returned x = 0 := by simpa [hc0] using hr0
  have hdr : fderiv ℝ returned x = fderiv ℝ current x := by
    rw [fderiv_fun_sub hr hc] at hd
    exact sub_eq_zero.mp hd
  have hgrNe : gapReturn x ≠ 0 := hgEq.trans_ne hgNe
  refine ⟨by simp [hrZero, hc0], ?_⟩
  have h := ((hr.hasFDerivAt.neg.mul (hgr.inv hgrNe).hasFDerivAt).add
    (hc.hasFDerivAt.mul (hg.inv hgNe).hasFDerivAt))
  change HasFDerivAt
    (fun y ↦ -returned y * (gapReturn y)⁻¹ + current y * (gap y)⁻¹)
    (-returned x • fderiv ℝ gapReturn⁻¹ x +
      (gapReturn x)⁻¹ • -fderiv ℝ returned x +
      (current x • fderiv ℝ gap⁻¹ x + (gap x)⁻¹ • fderiv ℝ current x)) x at h
  simpa only [hrZero, hc0, neg_zero, zero_smul, zero_add, hgEq, hdr,
    smul_neg, neg_add_cancel, div_eq_mul_inv] using h

theorem eventually_normalizedReturn_zeroJet_on_common_zero
    {returned primary opposite gapReturn gap : E → ℝ} {x₀ : E}
    (hr : AnalyticAt ℝ returned x₀)
    (hc : AnalyticAt ℝ primary x₀)
    (hgr : AnalyticAt ℝ gapReturn x₀)
    (hg : AnalyticAt ℝ gap x₀)
    (hgNe : gap x₀ ≠ 0)
    (hraw : ∀ᶠ x in nhds x₀, primary x = 0 → opposite x = 0 →
      returned x - primary x = 0 ∧
        fderiv ℝ (fun y ↦ returned y - primary y) x = 0)
    (hgapEq : ∀ᶠ x in nhds x₀, primary x = 0 → opposite x = 0 →
      gapReturn x = gap x) :
    ∀ᶠ x in nhds x₀, primary x = 0 → opposite x = 0 →
      -returned x / gapReturn x + primary x / gap x = 0 ∧
        HasFDerivAt (fun y ↦ -returned y / gapReturn y + primary y / gap y)
          (0 : E →L[ℝ] ℝ) x := by
  have hrDiff := hr.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hcDiff := hc.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hgrDiff := hgr.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hgDiff := hg.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hgAway := hg.continuousAt.eventually_ne hgNe
  filter_upwards [hrDiff, hcDiff, hgrDiff, hgDiff, hgAway, hraw, hgapEq] with
    x hrx hcx hgrx hgx hgne hx hgeq
  intro hp hq
  obtain ⟨hv, hd⟩ := hx hp hq
  exact normalizedReturn_hasFDerivAt_zero_of_zero_jet
    hrx hcx hgrx hgx hp hv hd (hgeq hp hq) hgne

end

end ProofProject
