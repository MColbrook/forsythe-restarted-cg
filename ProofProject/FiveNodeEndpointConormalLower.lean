module

public import ProofProject.FiveNodeEndpointResponseLower
public import ProofProject.FiveNodeActualExternalMonotonicity

@[expose] public section


/-!
# Endpoint-uniform lower bounds for the five-node conormal coefficient

This file combines the two cancellations which are needed for the endpoint estimate:
the moment-curvature times nodal-factor bound, and the reciprocal lower
bound for the affine external response.  The result is coefficient-free
except for an upper bound on the harmless continuous product
`|h - theta| * |Q(theta)|`.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

set_option maxHeartbeats 5000000

/-- Quantitative lower-pivot form of the endpoint-safe estimate. -/
theorem fiveNodeActualExternalReturnedNormalCoefficient_lower_abs_lower_bound
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    {rho sigma a b c A B f s0 M : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (hw : ∀ i, 0 ≤ w i)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hs0 : 0 < s0) (hM : 0 < M)
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hratio : ∀ i, s0 ≤ |w i / (lam i - rho)|)
    (hh : eta k ≠ rho)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval (eta k) = -C0)
    (hharmless :
      |eta k - rho| *
          |(fiveNodeAffinePhaseCubic rho sigma A B f).eval rho| ≤ M)
    (hconormal :
      fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k =
        fiveNodeMomentCurvature lam w rho *
            (Lagrange.nodal Finset.univ lam).eval rho / C0 *
          (fiveNodeAffineExternalResponse
            rho sigma a b c A B f (eta k)).eval rho) :
    4 *
          (s0 * ((lam 1 - lam 0) * (lam 3 - lam 2) *
            (lam 4 - lam 2)) * ((lam 2 - lam 1) / 2)) / M ≤
      |fiveNodeActualExternalReturnedNormalCoefficient
        lam eta w C0 k| := by
  let D := (Lagrange.nodal Finset.univ lam).eval rho
  let curv := fiveNodeMomentCurvature lam w rho
  let response := (fiveNodeAffineExternalResponse
    rho sigma a b c A B f (eta k)).eval rho
  let d := |eta k - rho| *
    |(fiveNodeAffinePhaseCubic rho sigma A B f).eval rho|
  let m := s0 * ((lam 1 - lam 0) * (lam 3 - lam 2) *
    (lam 4 - lam 2)) * ((lam 2 - lam 1) / 2)
  have hcurv : 0 ≤ curv := by
    dsimp [curv, fiveNodeMomentCurvature]
    exact Finset.sum_nonneg fun i _ ↦ div_nonneg (hw i) (sq_nonneg _)
  have hmpos : 0 < m := by
    rcases hord with ⟨h01, h12, h23, h34⟩
    dsimp [m]
    have h42 : lam 2 < lam 4 := lt_trans h23 h34
    positivity
  have hQrho :
      (fiveNodeAffinePhaseCubic rho sigma A B f).eval rho =
        (sigma - rho) ^ 3 * (B * f) := by
    have h := fiveNodeAffinePhaseCubic_eval_normalized
      rho sigma A B f 0
    simpa [fiveNodeNormalizedPhaseCubic_eval] using h
  have hdpos : 0 < d := by
    dsimp [d]
    rw [hQrho]
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hh))
      (abs_pos.mpr (mul_ne_zero
        (pow_ne_zero 3 (sub_ne_zero.mpr (ne_of_gt hrhosigma)))
        (mul_ne_zero hB.ne' hf.ne')))
  have hBD : m ≤ curv * |D| := by
    simpa [m, curv, D] using
      fiveNode_lowerGap_momentCurvature_mul_abs_nodal_lower_bound
        hord hw hs0 hrho hratio
  have hresponse : 4 * C0 / d ≤ |response| := by
    simpa [d, response] using
      fiveNodeAffineExternalResponse_eval_rho_abs_lower_bound
        hrhosigma hb hc hc1 hB hf hf1 hC0 hh hneutral
  have hfirst : 4 * m / M ≤ 4 * m / d := by
    apply (div_le_div_iff₀ hM hdpos).2
    exact mul_le_mul_of_nonneg_left hharmless (by positivity)
  have hsecond : 4 * m / d ≤ 4 * (curv * |D|) / d := by
    apply (div_le_div_iff_of_pos_right hdpos).2
    nlinarith
  have hscale : 0 ≤ curv * |D| / C0 :=
    div_nonneg (mul_nonneg hcurv (abs_nonneg D)) hC0.le
  have halgebra :
      4 * (curv * |D|) / d =
        (curv * |D| / C0) * (4 * C0 / d) := by
    field_simp [hC0.ne', hdpos.ne']
  have habsFactor : |curv * D / C0| = curv * |D| / C0 := by
    rw [abs_div, abs_mul, abs_of_nonneg hcurv, abs_of_pos hC0]
  calc
    4 * m / M ≤ 4 * m / d := hfirst
    _ ≤ 4 * (curv * |D|) / d := hsecond
    _ = (curv * |D| / C0) * (4 * C0 / d) := halgebra
    _ ≤ (curv * |D| / C0) * |response| :=
      mul_le_mul_of_nonneg_left hresponse hscale
    _ = |fiveNodeActualExternalReturnedNormalCoefficient
        lam eta w C0 k| := by
      rw [hconormal, abs_mul, habsFactor]

/-- Quantitative upper-pivot form of the endpoint-safe estimate. -/
theorem fiveNodeActualExternalReturnedNormalCoefficient_upper_abs_lower_bound
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    {rho sigma a b c A B f s0 M : ℝ}
    (hord : FiveNodeStrictOrder lam)
    (hw : ∀ i, 0 ≤ w i)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hs0 : 0 < s0) (hM : 0 < M)
    (hsigma : sigma ∈ Icc (lam 2) (lam 3))
    (hratio : ∀ i, s0 ≤ |w i / (lam i - sigma)|)
    (hh : eta k ≠ sigma)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval (eta k) = -C0)
    (hharmless :
      |eta k - sigma| *
          |(fiveNodeAffinePhaseCubic rho sigma A B f).eval sigma| ≤ M)
    (hconormal :
      fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k =
        fiveNodeMomentCurvature lam w sigma *
            (Lagrange.nodal Finset.univ lam).eval sigma / C0 *
          (fiveNodeAffineExternalResponse
            rho sigma a b c A B f (eta k)).eval sigma) :
    4 *
          (s0 * ((lam 2 - lam 0) * (lam 2 - lam 1) *
            (lam 4 - lam 3)) * ((lam 3 - lam 2) / 2)) / M ≤
      |fiveNodeActualExternalReturnedNormalCoefficient
        lam eta w C0 k| := by
  let D := (Lagrange.nodal Finset.univ lam).eval sigma
  let curv := fiveNodeMomentCurvature lam w sigma
  let response := (fiveNodeAffineExternalResponse
    rho sigma a b c A B f (eta k)).eval sigma
  let d := |eta k - sigma| *
    |(fiveNodeAffinePhaseCubic rho sigma A B f).eval sigma|
  let m := s0 * ((lam 2 - lam 0) * (lam 2 - lam 1) *
    (lam 4 - lam 3)) * ((lam 3 - lam 2) / 2)
  have hcurv : 0 ≤ curv := by
    dsimp [curv, fiveNodeMomentCurvature]
    exact Finset.sum_nonneg fun i _ ↦ div_nonneg (hw i) (sq_nonneg _)
  have hmpos : 0 < m := by
    rcases hord with ⟨h01, h12, h23, h34⟩
    dsimp [m]
    have h02 : lam 0 < lam 2 := lt_trans h01 h12
    positivity
  have hQsigma :
      (fiveNodeAffinePhaseCubic rho sigma A B f).eval sigma =
        -((sigma - rho) ^ 3 * (B * (1 - f))) := by
    have h := fiveNodeAffinePhaseCubic_eval_normalized
      rho sigma A B f 1
    simpa [fiveNodeNormalizedPhaseCubic_eval] using h
  have hdpos : 0 < d := by
    dsimp [d]
    rw [hQsigma, abs_neg]
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hh))
      (abs_pos.mpr (mul_ne_zero
        (pow_ne_zero 3 (sub_ne_zero.mpr (ne_of_gt hrhosigma)))
        (mul_ne_zero hB.ne' (sub_ne_zero.mpr (ne_of_gt hf1)))))
  have hBD : m ≤ curv * |D| := by
    simpa [m, curv, D] using
      fiveNode_upperGap_momentCurvature_mul_abs_nodal_lower_bound
        hord hw hs0 hsigma hratio
  have hresponse : 4 * C0 / d ≤ |response| := by
    simpa [d, response] using
      fiveNodeAffineExternalResponse_eval_sigma_abs_lower_bound
        hrhosigma hb hc hc1 hB hf hf1 hC0 hh hneutral
  have hfirst : 4 * m / M ≤ 4 * m / d := by
    apply (div_le_div_iff₀ hM hdpos).2
    exact mul_le_mul_of_nonneg_left hharmless (by positivity)
  have hsecond : 4 * m / d ≤ 4 * (curv * |D|) / d := by
    apply (div_le_div_iff_of_pos_right hdpos).2
    nlinarith
  have hscale : 0 ≤ curv * |D| / C0 :=
    div_nonneg (mul_nonneg hcurv (abs_nonneg D)) hC0.le
  have halgebra :
      4 * (curv * |D|) / d =
        (curv * |D| / C0) * (4 * C0 / d) := by
    field_simp [hC0.ne', hdpos.ne']
  have habsFactor : |curv * D / C0| = curv * |D| / C0 := by
    rw [abs_div, abs_mul, abs_of_nonneg hcurv, abs_of_pos hC0]
  calc
    4 * m / M ≤ 4 * m / d := hfirst
    _ ≤ 4 * (curv * |D|) / d := hsecond
    _ = (curv * |D| / C0) * (4 * C0 / d) := halgebra
    _ ≤ (curv * |D| / C0) * |response| :=
      mul_le_mul_of_nonneg_left hresponse hscale
    _ = |fiveNodeActualExternalReturnedNormalCoefficient
        lam eta w C0 k| := by
      rw [hconormal, abs_mul, habsFactor]

end

end ProofProject
