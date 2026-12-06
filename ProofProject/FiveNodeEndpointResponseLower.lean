module

public import ProofProject.FiveNodeEndpointPrefactor
public import ProofProject.FiveNodeAffineJacobiKernelBridge

@[expose] public section


/-!
# Quantitative endpoint bounds for the five-node affine response

The strict endpoint signs of the affine Uvarov response admit a useful
parameter-free lower bound.  The potentially degenerating Jacobi parameters
are absorbed into the value of the partner cubic at the selected endpoint.
This is the response-side companion to the curvature--nodal cancellation in
`FiveNodeEndpointPrefactor`.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

/-- At the lower common second-kind root, the neutral affine response is
bounded below by the reciprocal external-node distance and partner-cubic
endpoint value. -/
theorem fiveNodeAffineExternalResponse_eval_rho_abs_lower_bound
    {rho sigma a b c A B f h C0 : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hh : h ≠ rho)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval h *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval h = -C0) :
    4 * C0 /
        (|h - rho| *
          |(fiveNodeAffinePhaseCubic rho sigma A B f).eval rho|) ≤
      |(fiveNodeAffineExternalResponse
        rho sigma a b c A B f h).eval rho| := by
  let delta := sigma - rho
  let eta := (h - rho) / delta
  let Pn := fiveNodeNormalizedPhaseCubic a b c
  let Qn := fiveNodeNormalizedPhaseCubic A B f
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have heta0 : eta ≠ 0 := by
    exact div_ne_zero (sub_ne_zero.mpr hh) hdelta.ne'
  have hP := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma a b c eta
  have hQ := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma A B f eta
  have heta : rho + delta * eta = h := by
    dsimp [eta]
    field_simp [hdelta.ne'] <;> ring
  rw [heta] at hP hQ
  have hneutral' :
      Pn.eval eta * Qn.eval eta = -(C0 / delta ^ 6) := by
    calc
      Pn.eval eta * Qn.eval eta =
          ((delta ^ 3 * Pn.eval eta) *
            (delta ^ 3 * Qn.eval eta)) / delta ^ 6 := by
              field_simp [hdelta.ne']
      _ = -C0 / delta ^ 6 := by
        rw [← hP, ← hQ, hneutral]
      _ = -(C0 / delta ^ 6) := by ring
  have hCscale : 0 < C0 / delta ^ 6 :=
    div_pos hC0 (pow_pos hdelta 6)
  have hnorm := fiveNodeNormalizedExternalResponse_eval_zero_of_neutral
    hb.ne' hc.ne' (sub_ne_zero.mpr (ne_of_gt hc1))
    hB.ne' hf.ne' (sub_ne_zero.mpr (ne_of_gt hf1))
    heta0 hneutral'
  have hcov := fiveNodeAffineExternalResponse_eval_normalized
    (rho := rho) (sigma := sigma) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f) (h := h) (x := 0)
    hrhosigma hb hc hc1 hB hf hf1
  have hresponse :
      (fiveNodeAffineExternalResponse
          rho sigma a b c A B f h).eval rho =
        delta ^ 2 *
          (fiveNodeNormalizedExternalResponse a b c A B f eta).eval 0 := by
    simpa [delta, eta] using hcov
  have hQrho :
      (fiveNodeAffinePhaseCubic rho sigma A B f).eval rho =
        delta ^ 3 * (B * f) := by
    have h := fiveNodeAffinePhaseCubic_eval_normalized
      rho sigma A B f 0
    simpa [delta, fiveNodeNormalizedPhaseCubic_eval] using h
  have hQrhoPos : 0 <
      (fiveNodeAffinePhaseCubic rho sigma A B f).eval rho := by
    rw [hQrho]
    positivity
  let x := Pn.eval eta ^ 2 / (b * c)
  let y := (C0 / delta ^ 6) / (B * f)
  have hx : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg (sq_nonneg _) (mul_pos hb hc).le
  have hy : 0 < y := by
    dsimp [y]
    exact div_pos hCscale (mul_pos hB hf)
  have hnorm' :
      (fiveNodeNormalizedExternalResponse a b c A B f eta).eval 0 =
        4 / eta * (x + y) := by
    simpa [Pn, Qn, x, y] using hnorm
  have hsharp :
      delta ^ 2 * (|4 / eta| * y) =
        4 * C0 /
          (|h - rho| *
            |(fiveNodeAffinePhaseCubic rho sigma A B f).eval rho|) := by
    rw [hQrho]
    dsimp [eta, y]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_div, abs_of_pos hdelta]
    rw [abs_of_pos (mul_pos (pow_pos hdelta 3) (mul_pos hB hf))]
    field_simp [hdelta.ne', hh, hB.ne', hf.ne', hC0.ne'] <;> ring
  rw [hresponse, hnorm', abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg delta), abs_of_pos (add_pos_of_nonneg_of_pos hx hy)]
  rw [← hsharp]
  gcongr
  linarith

/-- Upper-root counterpart of
`fiveNodeAffineExternalResponse_eval_rho_abs_lower_bound`. -/
theorem fiveNodeAffineExternalResponse_eval_sigma_abs_lower_bound
    {rho sigma a b c A B f h C0 : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hh : h ≠ sigma)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval h *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval h = -C0) :
    4 * C0 /
        (|h - sigma| *
          |(fiveNodeAffinePhaseCubic rho sigma A B f).eval sigma|) ≤
      |(fiveNodeAffineExternalResponse
        rho sigma a b c A B f h).eval sigma| := by
  let delta := sigma - rho
  let eta := (h - rho) / delta
  let Pn := fiveNodeNormalizedPhaseCubic a b c
  let Qn := fiveNodeNormalizedPhaseCubic A B f
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have heta1 : eta - 1 ≠ 0 := by
    intro heta
    apply hh
    have heta' : eta = 1 := sub_eq_zero.mp heta
    calc
      h = rho + delta * eta := by
        dsimp [eta]
        field_simp [hdelta.ne'] <;> ring
      _ = sigma := by rw [heta']; dsimp [delta]; ring
  have hP := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma a b c eta
  have hQ := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma A B f eta
  have heta : rho + delta * eta = h := by
    dsimp [eta]
    field_simp [hdelta.ne'] <;> ring
  rw [heta] at hP hQ
  have hneutral' :
      Pn.eval eta * Qn.eval eta = -(C0 / delta ^ 6) := by
    calc
      Pn.eval eta * Qn.eval eta =
          ((delta ^ 3 * Pn.eval eta) *
            (delta ^ 3 * Qn.eval eta)) / delta ^ 6 := by
              field_simp [hdelta.ne']
      _ = -C0 / delta ^ 6 := by
        rw [← hP, ← hQ, hneutral]
      _ = -(C0 / delta ^ 6) := by ring
  have hCscale : 0 < C0 / delta ^ 6 :=
    div_pos hC0 (pow_pos hdelta 6)
  have hnorm := fiveNodeNormalizedExternalResponse_eval_one_of_neutral
    hb.ne' hc.ne' (sub_ne_zero.mpr (ne_of_gt hc1))
    hB.ne' hf.ne' (sub_ne_zero.mpr (ne_of_gt hf1))
    heta1 hneutral'
  have hcov := fiveNodeAffineExternalResponse_eval_normalized
    (rho := rho) (sigma := sigma) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f) (h := h) (x := 1)
    hrhosigma hb hc hc1 hB hf hf1
  have hresponse :
      (fiveNodeAffineExternalResponse
          rho sigma a b c A B f h).eval sigma =
        delta ^ 2 *
          (fiveNodeNormalizedExternalResponse a b c A B f eta).eval 1 := by
    simpa [delta, eta] using hcov
  have hQsigma :
      (fiveNodeAffinePhaseCubic rho sigma A B f).eval sigma =
        -(delta ^ 3 * (B * (1 - f))) := by
    have h := fiveNodeAffinePhaseCubic_eval_normalized
      rho sigma A B f 1
    simpa [delta, fiveNodeNormalizedPhaseCubic_eval] using h
  have hQsigmaNeg :
      (fiveNodeAffinePhaseCubic rho sigma A B f).eval sigma < 0 := by
    rw [hQsigma]
    exact neg_neg_of_pos
      (mul_pos (pow_pos hdelta 3) (mul_pos hB (sub_pos.mpr hf1)))
  let x := Pn.eval eta ^ 2 / (b * (1 - c))
  let y := (C0 / delta ^ 6) / (B * (1 - f))
  have hx : 0 ≤ x := by
    dsimp [x]
    exact div_nonneg (sq_nonneg _)
      (mul_pos hb (sub_pos.mpr hc1)).le
  have hy : 0 < y := by
    dsimp [y]
    exact div_pos hCscale (mul_pos hB (sub_pos.mpr hf1))
  have hnorm' :
      (fiveNodeNormalizedExternalResponse a b c A B f eta).eval 1 =
        -(4 / (eta - 1)) * (x + y) := by
    simpa [Pn, Qn, x, y] using hnorm
  have hsharp :
      delta ^ 2 * (|-(4 / (eta - 1))| * y) =
        4 * C0 /
          (|h - sigma| *
            |(fiveNodeAffinePhaseCubic rho sigma A B f).eval sigma|) := by
    rw [hQsigma, abs_neg, abs_neg]
    dsimp [eta, y]
    have hhsigma : h - sigma ≠ 0 := sub_ne_zero.mpr hh
    have hetaSub : (h - rho) / delta - 1 = (h - sigma) / delta := by
      field_simp [hdelta.ne']
      dsimp [delta]
      ring
    rw [hetaSub, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_div, abs_of_pos hdelta]
    rw [abs_of_pos
      (mul_pos (pow_pos hdelta 3) (mul_pos hB (sub_pos.mpr hf1)))]
    field_simp [hdelta.ne', hhsigma, hB.ne',
      (sub_pos.mpr hf1).ne', hC0.ne'] <;> ring
  rw [hresponse, hnorm', abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg delta), abs_of_pos (add_pos_of_nonneg_of_pos hx hy)]
  rw [← hsharp]
  gcongr
  linarith

end

end ProofProject
