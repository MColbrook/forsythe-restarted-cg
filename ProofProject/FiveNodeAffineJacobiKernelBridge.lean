module

public import ProofProject.FiveNodeJacobiKernelBridge

@[expose] public section


/-!
# Affine covariance of the positive five-node Jacobi chart

The source normalizes the two common second-kind roots `rho < sigma` to
`0,1`.  This file keeps the finite measure and its inverse-Gram kernels in
the original spectral coordinate, but parametrizes the last Jacobi
coefficients by that normalized interval.  Thus no change-of-basis matrix
for the moment Gram matrix is needed: the two Christoffel--Darboux
identities remain the already kernel-checked physical identities.
-/

namespace ProofProject

noncomputable section

set_option maxHeartbeats 5000000

open scoped BigOperators
open Polynomial

/-! ## Physical polynomials written in normalized Jacobi parameters -/

/-- The common second-kind quadratic before the affine normalization. -/
def fiveNodeAffineSecondKind (rho sigma : ℝ) : ℝ[X] :=
  (X - C rho) * (X - C sigma)

/-- The phase cubic pulled back from the normalized `0,1` chart. -/
def fiveNodeAffinePhaseCubic
    (rho sigma a b c : ℝ) : ℝ[X] :=
  let delta := sigma - rho
  (X - C (rho + delta * a)) * fiveNodeAffineSecondKind rho sigma -
    C (delta ^ 2 * b) * (X - C (rho + delta * c))

/-- The preceding monic quadratic in the physical spectral coordinate. -/
def fiveNodeAffinePrecedingQuadratic
    (rho sigma a b c : ℝ) : ℝ[X] :=
  let delta := sigma - rho
  (X - C (rho + delta * (1 - c))) *
      (X - C (rho + delta * a)) - C (delta ^ 2 * b)

/-- The squared norm of the physical preceding quadratic. -/
def fiveNodeAffinePrecedingNorm
    (rho sigma b c : ℝ) : ℝ :=
  (sigma - rho) ^ 4 * fiveNodeNormalizedPrecedingNorm b c

@[simp]
theorem fiveNodeAffineSecondKind_eval_normalized
    (rho sigma x : ℝ) :
    (fiveNodeAffineSecondKind rho sigma).eval
        (rho + (sigma - rho) * x) =
      (sigma - rho) ^ 2 * fiveNodeNormalizedSecondKind.eval x := by
  simp [fiveNodeAffineSecondKind, fiveNodeNormalizedSecondKind]
  ring

@[simp]
theorem fiveNodeAffinePhaseCubic_eval_normalized
    (rho sigma a b c x : ℝ) :
    (fiveNodeAffinePhaseCubic rho sigma a b c).eval
        (rho + (sigma - rho) * x) =
      (sigma - rho) ^ 3 *
        (fiveNodeNormalizedPhaseCubic a b c).eval x := by
  simp [fiveNodeAffinePhaseCubic, fiveNodeNormalizedPhaseCubic,
    fiveNodeAffineSecondKind, fiveNodeNormalizedSecondKind]
  ring

@[simp]
theorem fiveNodeAffinePrecedingQuadratic_eval_normalized
    (rho sigma a b c x : ℝ) :
    (fiveNodeAffinePrecedingQuadratic rho sigma a b c).eval
        (rho + (sigma - rho) * x) =
      (sigma - rho) ^ 2 *
        (fiveNodeNormalizedPrecedingQuadratic a b c).eval x := by
  simp [fiveNodeAffinePrecedingQuadratic,
    fiveNodeNormalizedPrecedingQuadratic]
  ring

theorem fiveNodeAffinePrecedingNorm_eq
    (rho sigma b c : ℝ) :
    fiveNodeAffinePrecedingNorm rho sigma b c =
      (sigma - rho) ^ 4 * b * c * (1 - c) := by
  simp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
  ring

/-- The physical-coordinate leading coefficient in the kernel difference. -/
def fiveNodeAffineExternalResponseSlope
    (rho sigma a b c A B f h : ℝ) : ℝ :=
  (fiveNodeAffinePrecedingQuadratic rho sigma A B f).eval h /
      fiveNodeAffinePrecedingNorm rho sigma B f -
    (fiveNodeAffinePrecedingQuadratic rho sigma a b c).eval h /
      fiveNodeAffinePrecedingNorm rho sigma b c

/-- The affine returned response in the physical spectral coordinate.  Its
constant term uses only the sum of the two second-kind roots, so it covers
either assignment of the moving pivot. -/
def fiveNodeAffineExternalResponse
    (rho sigma a b c A B f h : ℝ) : ℝ[X] :=
  let P := fiveNodeAffinePhaseCubic rho sigma a b c
  let Q := fiveNodeAffinePhaseCubic rho sigma A B f
  let HP := fiveNodeAffinePrecedingNorm rho sigma b c
  let HQ := fiveNodeAffinePrecedingNorm rho sigma B f
  let s₅ := fiveNodeAffineExternalResponseSlope
    rho sigma a b c A B f h
  C (4 * P.eval h) *
    (C s₅ * X +
      C ((h - rho - sigma) * s₅ + P.eval h / HP - Q.eval h / HQ))

/-- Exact affine covariance of the returned response.  The physical
response is `delta²` times the normalized response after
`x=(t-rho)/delta`; hence neither endpoint sign changes. -/
theorem fiveNodeAffineExternalResponse_eval_normalized
    {rho sigma a b c A B f h x : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1) :
    (fiveNodeAffineExternalResponse rho sigma a b c A B f h).eval
        (rho + (sigma - rho) * x) =
      (sigma - rho) ^ 2 *
        (fiveNodeNormalizedExternalResponse a b c A B f
          ((h - rho) / (sigma - rho))).eval x := by
  let delta := sigma - rho
  let eta := (h - rho) / delta
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have heta : rho + delta * eta = h := by
    dsimp [eta]
    field_simp [hdelta.ne'] <;> ring
  have hP := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma a b c eta
  have hQ := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma A B f eta
  have hRP := fiveNodeAffinePrecedingQuadratic_eval_normalized
    rho sigma a b c eta
  have hRQ := fiveNodeAffinePrecedingQuadratic_eval_normalized
    rho sigma A B f eta
  rw [heta] at hP hQ hRP hRQ
  have hHP : fiveNodeNormalizedPrecedingNorm b c ≠ 0 := by
    unfold fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
      (sub_ne_zero.mpr (ne_of_gt hc1))
  have hHQ : fiveNodeNormalizedPrecedingNorm B f ≠ 0 := by
    unfold fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
      (sub_ne_zero.mpr (ne_of_gt hf1))
  have hslope :
      fiveNodeAffineExternalResponseSlope rho sigma a b c A B f h =
        fiveNodeNormalizedExternalResponseSlope a b c A B f eta /
          delta ^ 2 := by
    dsimp [fiveNodeAffineExternalResponseSlope,
      fiveNodeNormalizedExternalResponseSlope,
      fiveNodeAffinePrecedingNorm]
    rw [hRP, hRQ]
    change
      (delta ^ 2 *
          (fiveNodeNormalizedPrecedingQuadratic A B f).eval eta) /
            (delta ^ 4 * fiveNodeNormalizedPrecedingNorm B f) -
        (delta ^ 2 *
          (fiveNodeNormalizedPrecedingQuadratic a b c).eval eta) /
            (delta ^ 4 * fiveNodeNormalizedPrecedingNorm b c) =
      ((fiveNodeNormalizedPrecedingQuadratic A B f).eval eta /
          fiveNodeNormalizedPrecedingNorm B f -
        (fiveNodeNormalizedPrecedingQuadratic a b c).eval eta /
          fiveNodeNormalizedPrecedingNorm b c) / delta ^ 2
    field_simp [hdelta.ne', hHP, hHQ]
  simp only [fiveNodeAffineExternalResponse,
    fiveNodeNormalizedExternalResponse, eval_mul, eval_C, eval_add, eval_X]
  change
    (4 * (fiveNodeAffinePhaseCubic rho sigma a b c).eval h) *
        (fiveNodeAffineExternalResponseSlope rho sigma a b c A B f h *
            (rho + delta * x) +
          ((h - rho - sigma) *
              fiveNodeAffineExternalResponseSlope
                rho sigma a b c A B f h +
            (fiveNodeAffinePhaseCubic rho sigma a b c).eval h /
              fiveNodeAffinePrecedingNorm rho sigma b c -
            (fiveNodeAffinePhaseCubic rho sigma A B f).eval h /
              fiveNodeAffinePrecedingNorm rho sigma B f)) = _
  rw [hP, hQ, hslope]
  dsimp [fiveNodeAffinePrecedingNorm]
  change _ = delta ^ 2 *
    ((4 * (fiveNodeNormalizedPhaseCubic a b c).eval eta) *
      (fiveNodeNormalizedExternalResponseSlope a b c A B f eta * x +
        ((eta - 1) *
            fiveNodeNormalizedExternalResponseSlope a b c A B f eta +
          (fiveNodeNormalizedPhaseCubic a b c).eval eta /
            fiveNodeNormalizedPrecedingNorm b c -
          (fiveNodeNormalizedPhaseCubic A B f).eval eta /
            fiveNodeNormalizedPrecedingNorm B f)))
  have heta' : h = rho + delta * eta := heta.symm
  rw [heta']
  dsimp [delta]
  field_simp [hdelta.ne', hHP, hHQ]
  ring

/-- The lower-root sign in physical coordinates. The neutral constant
rescales by the positive factor `(sigma-rho)^6`, while the response itself
rescales by `(sigma-rho)^2`; consequently the normalized sign is
unchanged. -/
theorem fiveNodeAffineExternalResponse_eval_rho_sign
    {rho sigma a b c A B f h C₀ : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC₀ : 0 < C₀) (hh : h ≠ rho)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval h *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval h = -C₀) :
    ((rho < h →
        0 < (fiveNodeAffineExternalResponse
          rho sigma a b c A B f h).eval rho) ∧
      (h < rho →
        (fiveNodeAffineExternalResponse
          rho sigma a b c A B f h).eval rho < 0)) := by
  let delta := sigma - rho
  let eta := (h - rho) / delta
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have heta : rho + delta * eta = h := by
    dsimp [eta]
    field_simp [hdelta.ne'] <;> ring
  have hP := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma a b c eta
  have hQ := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma A B f eta
  rw [heta] at hP hQ
  have hneutral' :
      (fiveNodeNormalizedPhaseCubic a b c).eval eta *
        (fiveNodeNormalizedPhaseCubic A B f).eval eta =
          -(C₀ / delta ^ 6) := by
    calc
      (fiveNodeNormalizedPhaseCubic a b c).eval eta *
          (fiveNodeNormalizedPhaseCubic A B f).eval eta =
          ((delta ^ 3 *
              (fiveNodeNormalizedPhaseCubic a b c).eval eta) *
            (delta ^ 3 *
              (fiveNodeNormalizedPhaseCubic A B f).eval eta)) /
                delta ^ 6 := by
                  field_simp [hdelta.ne']
      _ = -C₀ / delta ^ 6 := by rw [← hP, ← hQ, hneutral]
      _ = -(C₀ / delta ^ 6) := by ring
  have heta0 : eta ≠ 0 := by
    intro hetaZero
    apply hh
    calc
      h = rho + delta * eta := heta.symm
      _ = rho := by rw [hetaZero]; ring
  have hCscale : 0 < C₀ / delta ^ 6 :=
    div_pos hC₀ (pow_pos hdelta 6)
  have hsign := fiveNodeNormalizedExternalResponse_eval_zero_sign
    hb hc hc1 hB hf hf1 hCscale heta0 hneutral'
  have hcov := fiveNodeAffineExternalResponse_eval_normalized
    (rho := rho) (sigma := sigma) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f) (h := h) (x := 0)
    hrhosigma hb hc hc1 hB hf hf1
  have hcov' :
      (fiveNodeAffineExternalResponse
          rho sigma a b c A B f h).eval rho =
        delta ^ 2 *
          (fiveNodeNormalizedExternalResponse a b c A B f eta).eval 0 := by
    simpa [delta, eta] using hcov
  constructor
  · intro hrhoh
    have hetaPos : 0 < eta :=
      div_pos (sub_pos.mpr hrhoh) hdelta
    rw [hcov']
    exact mul_pos (sq_pos_of_pos hdelta) (hsign.1 hetaPos)
  · intro hhrho
    have hetaNeg : eta < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hhrho) hdelta
    rw [hcov']
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hdelta)
      (hsign.2 hetaNeg)

/-- The upper-root sign in physical coordinates. -/
theorem fiveNodeAffineExternalResponse_eval_sigma_sign
    {rho sigma a b c A B f h C₀ : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC₀ : 0 < C₀) (hh : h ≠ sigma)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval h *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval h = -C₀) :
    ((h < sigma →
        0 < (fiveNodeAffineExternalResponse
          rho sigma a b c A B f h).eval sigma) ∧
      (sigma < h →
        (fiveNodeAffineExternalResponse
          rho sigma a b c A B f h).eval sigma < 0)) := by
  let delta := sigma - rho
  let eta := (h - rho) / delta
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have heta : rho + delta * eta = h := by
    dsimp [eta]
    field_simp [hdelta.ne'] <;> ring
  have hP := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma a b c eta
  have hQ := fiveNodeAffinePhaseCubic_eval_normalized
    rho sigma A B f eta
  rw [heta] at hP hQ
  have hneutral' :
      (fiveNodeNormalizedPhaseCubic a b c).eval eta *
        (fiveNodeNormalizedPhaseCubic A B f).eval eta =
          -(C₀ / delta ^ 6) := by
    calc
      (fiveNodeNormalizedPhaseCubic a b c).eval eta *
          (fiveNodeNormalizedPhaseCubic A B f).eval eta =
          ((delta ^ 3 *
              (fiveNodeNormalizedPhaseCubic a b c).eval eta) *
            (delta ^ 3 *
              (fiveNodeNormalizedPhaseCubic A B f).eval eta)) /
                delta ^ 6 := by
                  field_simp [hdelta.ne']
      _ = -C₀ / delta ^ 6 := by rw [← hP, ← hQ, hneutral]
      _ = -(C₀ / delta ^ 6) := by ring
  have heta1 : eta ≠ 1 := by
    intro hetaOne
    apply hh
    calc
      h = rho + delta * eta := heta.symm
      _ = sigma := by rw [hetaOne]; dsimp [delta]; ring
  have hCscale : 0 < C₀ / delta ^ 6 :=
    div_pos hC₀ (pow_pos hdelta 6)
  have hsign := fiveNodeNormalizedExternalResponse_eval_one_sign
    hb hc hc1 hB hf hf1 hCscale heta1 hneutral'
  have hcov := fiveNodeAffineExternalResponse_eval_normalized
    (rho := rho) (sigma := sigma) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f) (h := h) (x := 1)
    hrhosigma hb hc hc1 hB hf hf1
  have hcov' :
      (fiveNodeAffineExternalResponse
          rho sigma a b c A B f h).eval sigma =
        delta ^ 2 *
          (fiveNodeNormalizedExternalResponse a b c A B f eta).eval 1 := by
    simpa [delta, eta] using hcov
  constructor
  · intro hhsigma
    have hetaLt : eta < 1 := by
      apply (div_lt_one hdelta).2
      dsimp [delta]
      linarith
    rw [hcov']
    exact mul_pos (sq_pos_of_pos hdelta) (hsign.1 hetaLt)
  · intro hsigmah
    have hetaGt : 1 < eta := by
      apply (one_lt_div hdelta).2
      dsimp [delta]
      linarith
    rw [hcov']
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hdelta)
      (hsign.2 hetaGt)

theorem fiveNodeAffineSecondKind_isMonicOfDegree
    (rho sigma : ℝ) :
    (fiveNodeAffineSecondKind rho sigma).IsMonicOfDegree 2 := by
  exact (Polynomial.isMonicOfDegree_X_sub_one rho).mul
    (Polynomial.isMonicOfDegree_X_sub_one sigma)

theorem fiveNodeAffinePhaseCubic_isMonicOfDegree
    (rho sigma a b c : ℝ) :
    (fiveNodeAffinePhaseCubic rho sigma a b c).IsMonicOfDegree 3 := by
  apply ((Polynomial.isMonicOfDegree_X_sub_one
    (rho + (sigma - rho) * a)).mul
      (fiveNodeAffineSecondKind_isMonicOfDegree rho sigma)).sub
  calc
    (C ((sigma - rho) ^ 2 * b) *
        (X - C (rho + (sigma - rho) * c))).natDegree ≤
        (X - C (rho + (sigma - rho) * c)).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ = 1 := Polynomial.natDegree_X_sub_C _
    _ < 3 := by omega

theorem fiveNodeAffinePrecedingQuadratic_isMonicOfDegree
    (rho sigma a b c : ℝ) :
    (fiveNodeAffinePrecedingQuadratic rho sigma a b c).IsMonicOfDegree 2 := by
  apply ((Polynomial.isMonicOfDegree_X_sub_one
    (rho + (sigma - rho) * (1 - c))).mul
      (Polynomial.isMonicOfDegree_X_sub_one
        (rho + (sigma - rho) * a))).sub
  rw [Polynomial.natDegree_C]
  omega

/-- The coefficient-quotient bridge in physical coordinates.  Together
with `fiveNodeAffineExternalResponse_eval_normalized`, this is the exact
affine-covariant replacement for assuming the whole spectrum was already
normalized. -/
theorem fiveNode_affineExternalResponse_eq_kernelQuotient
    {rho sigma a b c A B f h C0 theta alpha : ℝ}
    {D kP kQ : ℝ[X]}
    (hD : D.IsMonicOfDegree 5)
    (hHP : fiveNodeAffinePrecedingNorm rho sigma b c ≠ 0)
    (hHQ : fiveNodeAffinePrecedingNorm rho sigma B f ≠ 0)
    (hkP : kP.natDegree ≤ 2)
    (hkQ : kQ.natDegree ≤ 2)
    (hthetaAlpha : theta + alpha = rho + sigma)
    (hfactor :
      fiveNodeAffinePhaseCubic rho sigma a b c *
            fiveNodeAffinePhaseCubic rho sigma A B f - C C0 =
        D * (X - C alpha))
    (hCDP :
      C (fiveNodeAffinePrecedingNorm rho sigma b c) * (X - C h) * kP =
        fiveNodeAffinePhaseCubic rho sigma a b c *
            C ((fiveNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          fiveNodeAffinePrecedingQuadratic rho sigma a b c *
            C ((fiveNodeAffinePhaseCubic rho sigma a b c).eval h))
    (hCDQ :
      C (fiveNodeAffinePrecedingNorm rho sigma B f) * (X - C h) * kQ =
        fiveNodeAffinePhaseCubic rho sigma A B f *
            C ((fiveNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          fiveNodeAffinePrecedingQuadratic rho sigma A B f *
            C ((fiveNodeAffinePhaseCubic rho sigma A B f).eval h)) :
    C (4 * (fiveNodeAffinePhaseCubic rho sigma a b c).eval h) *
        (((X - C theta) *
          (fiveNodeAffinePhaseCubic rho sigma a b c * kQ -
            fiveNodeAffinePhaseCubic rho sigma A B f * kP)) /ₘ D) =
      fiveNodeAffineExternalResponse rho sigma a b c A B f h := by
  let P := fiveNodeAffinePhaseCubic rho sigma a b c
  let Q := fiveNodeAffinePhaseCubic rho sigma A B f
  let RP := fiveNodeAffinePrecedingQuadratic rho sigma a b c
  let RQ := fiveNodeAffinePrecedingQuadratic rho sigma A B f
  let HP := fiveNodeAffinePrecedingNorm rho sigma b c
  let HQ := fiveNodeAffinePrecedingNorm rho sigma B f
  let S := P * kQ - Q * kP
  let G := (X - C theta) * S
  let s5 := RQ.eval h / HQ - RP.eval h / HP
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using
      fiveNodeAffinePhaseCubic_isMonicOfDegree rho sigma a b c
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using
      fiveNodeAffinePhaseCubic_isMonicOfDegree rho sigma A B f
  have hRP : RP.IsMonicOfDegree 2 := by
    simpa [RP] using
      fiveNodeAffinePrecedingQuadratic_isMonicOfDegree rho sigma a b c
  have hRQ : RQ.IsMonicOfDegree 2 := by
    simpa [RQ] using
      fiveNodeAffinePrecedingQuadratic_isMonicOfDegree rho sigma A B f
  have htop :
      S.coeff 5 = s5 ∧
        S.coeff 4 =
          (h + P.coeff 2 + Q.coeff 2) * s5 +
            P.eval h / HP - Q.eval h / HQ := by
    exact fiveNode_cdDifference_top_coefficients
      hP hQ hRP hRQ hkP hkQ hHP hHQ
        (by simpa [P, RP, HP] using hCDP)
        (by simpa [Q, RQ, HQ] using hCDQ)
  have hSdeg : S.natDegree ≤ 5 := by
    have hPkQ : (P * kQ).natDegree ≤ 5 := by
      calc
        (P * kQ).natDegree ≤ P.natDegree + kQ.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 3 + 2 := Nat.add_le_add hP.natDegree_eq.le hkQ
        _ = 5 := by omega
    have hQkP : (Q * kP).natDegree ≤ 5 := by
      calc
        (Q * kP).natDegree ≤ Q.natDegree + kP.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 3 + 2 := Nat.add_le_add hQ.natDegree_eq.le hkP
        _ = 5 := by omega
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hPkQ hQkP)
  have hGdeg : G.natDegree ≤ 6 := by
    calc
      G.natDegree ≤ (X - C theta).natDegree + S.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 + 5 := by
        rw [Polynomial.natDegree_X_sub_C]
        omega
      _ = 6 := by omega
  have hS6 : S.coeff 6 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hSdeg.trans_lt (by omega))
  have hG6 : G.coeff 6 = S.coeff 5 := by
    have hc := Polynomial.coeff_X_sub_C_mul
      (p := S) (r := theta) (a := 5)
    simpa [G, hS6] using hc
  have hG5 : G.coeff 5 = S.coeff 4 - theta * S.coeff 5 := by
    simpa [G] using (Polynomial.coeff_X_sub_C_mul
      (p := S) (r := theta) (a := 4))
  have hD4 : D.coeff 4 = P.coeff 2 + Q.coeff 2 + alpha := by
    exact fiveNode_completedFactor_quintic_coeff_four hP hQ hD
      (by simpa [P, Q] using hfactor)
  rw [show (X - C theta) *
      (fiveNodeAffinePhaseCubic rho sigma a b c * kQ -
        fiveNodeAffinePhaseCubic rho sigma A B f * kP) = G by rfl,
    fiveNode_divByMonic_quintic_eq_topQuotient hD hGdeg]
  simp only [fiveNodeMonicQuinticTopQuotient]
  rw [hG6, hG5, htop.1, htop.2, hD4]
  dsimp [fiveNodeAffineExternalResponse,
    fiveNodeAffineExternalResponseSlope]
  change C (4 * P.eval h) *
      (C s5 * X +
        C (((h + P.coeff 2 + Q.coeff 2) * s5 +
              P.eval h / HP - Q.eval h / HQ) - theta * s5 -
            (P.coeff 2 + Q.coeff 2 + alpha) * s5)) =
    C (4 * P.eval h) *
      (C s5 * X +
        C ((h - rho - sigma) * s5 +
          P.eval h / HP - Q.eval h / HQ))
  congr 3
  have hsum : h - rho - sigma = h - (theta + alpha) := by
    linarith [hthetaAlpha]
  rw [hsum]
  ring

/-! ## Positive physical Jacobi chart -/

/-- A positive unit-mass five-node measure with common second-kind roots
`rho < sigma` has the affine pullback of the normalized chart.

The parameters `a,b,c` are dimensionless. In particular, `b>0` and
`0<c<1` are invariant under the affine normalization. -/
theorem finitePositiveThreeStep_exists_affineJacobiChart
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hdet2 : (finiteMomentGram 2 lam w).det ≠ 0)
    (hdet3 : (finiteMomentGram 3 lam w).det ≠ 0)
    {rho sigma : ℝ} (hrhosigma : rho < sigma)
    (hsecond : fiveNodeSecondKindPolynomial lam w
        (threeStepWeightPolynomial lam w) =
      fiveNodeAffineSecondKind rho sigma) :
    ∃ a b c : ℝ,
      0 < b ∧ 0 < c ∧ c < 1 ∧
      threeStepWeightPolynomial lam w =
        fiveNodeAffinePhaseCubic rho sigma a b c ∧
      twoStepWeightPolynomial lam w =
        fiveNodeAffinePrecedingQuadratic rho sigma a b c ∧
      twoStepWeightPolynomialEnergy lam w =
        fiveNodeAffinePrecedingNorm rho sigma b c := by
  obtain ⟨a₀, a₁, a₂, b₁, b₂, hb₁, hb₂, hL, hR, hP, hH⟩ :=
    finitePositiveThreeStep_exists_jacobiRecurrence
      hlam hw hmass hdet2 hdet3
  have hLzero : ∑ i,
      w i * (oneStepWeightPolynomial lam w).eval (lam i) = 0 := by
    simpa [finitePolynomialMoment] using
      oneStepWeightPolynomial_moment_zero hmass
  have hRzero : ∑ i,
      w i * (twoStepWeightPolynomial lam w).eval (lam i) = 0 := by
    simpa [finitePolynomialMoment] using
      twoStepWeightPolynomial_orthogonal lam w hdet2 (0 : Fin 2)
  have hKrec := fiveNodeSecondKindPolynomial_eq_of_jacobiRecurrence
    hlam hmass hL hR hP hLzero hRzero
  have hK :
      (X - C a₂) * (X - C a₁) - C b₂ =
        fiveNodeAffineSecondKind rho sigma := by
    rw [← hsecond]
    exact hKrec.symm
  have hcoeff1 := congrArg (fun S : ℝ[X] ↦ S.coeff 1) hK
  have hcoeff0 := congrArg (fun S : ℝ[X] ↦ S.coeff 0) hK
  simp only [fiveNodeAffineSecondKind] at hcoeff1 hcoeff0
  norm_num [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Polynomial.coeff_X] at hcoeff1 hcoeff0
  have haSum : a₁ + a₂ = rho + sigma := by linarith
  have ha₁eq : a₁ = rho + sigma - a₂ := by linarith
  have hb₂eq : b₂ = (a₂ - rho) * (sigma - a₂) := by
    rw [ha₁eq] at hcoeff0
    nlinarith
  have ha₂lo : rho < a₂ := by
    rw [hb₂eq] at hb₂
    nlinarith
  have ha₂hi : a₂ < sigma := by
    rw [hb₂eq] at hb₂
    nlinarith
  let delta := sigma - rho
  let a := (a₀ - rho) / delta
  let b := b₁ / delta ^ 2
  let c := (a₂ - rho) / delta
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have hb : 0 < b := div_pos hb₁ (sq_pos_of_pos hdelta)
  have hc : 0 < c := div_pos (sub_pos.mpr ha₂lo) hdelta
  have hc1 : c < 1 := by
    apply (div_lt_one hdelta).2
    dsimp [delta]
    linarith
  have ha₀scale : rho + delta * a = a₀ := by
    dsimp [a]
    field_simp [hdelta.ne'] <;> ring
  have hb₁scale : delta ^ 2 * b = b₁ := by
    dsimp [b]
    field_simp [pow_ne_zero 2 hdelta.ne']
  have hcscale : delta * c = a₂ - rho := by
    dsimp [c]
    exact mul_div_cancel₀ _ hdelta.ne'
  have ha₂scale : rho + delta * c = a₂ := by
    rw [hcscale]
    ring
  have honeCscale : delta * (1 - c) = sigma - a₂ := by
    calc
      delta * (1 - c) = delta - delta * c := by ring
      _ = delta - (a₂ - rho) := by rw [hcscale]
      _ = sigma - a₂ := by dsimp [delta]; ring
  have ha₁scale : rho + delta * (1 - c) = a₁ := by
    rw [honeCscale, ha₁eq]
    ring
  have hb₂scale : b₂ = delta ^ 2 * c * (1 - c) := by
    rw [hb₂eq]
    calc
      (a₂ - rho) * (sigma - a₂) =
          (delta * c) * (delta * (1 - c)) := by
            rw [hcscale, honeCscale]
      _ = delta ^ 2 * c * (1 - c) := by ring
  have hRchart : twoStepWeightPolynomial lam w =
      fiveNodeAffinePrecedingQuadratic rho sigma a b c := by
    rw [hR, hL]
    dsimp [fiveNodeAffinePrecedingQuadratic]
    rw [ha₀scale, ha₁scale, hb₁scale]
  have hPchart : threeStepWeightPolynomial lam w =
      fiveNodeAffinePhaseCubic rho sigma a b c := by
    rw [hP, hR, hL]
    dsimp [fiveNodeAffinePhaseCubic]
    rw [ha₀scale, ha₂scale, hb₁scale]
    have hK' :
        (X - C a₂) * (X - C a₁) - C b₂ =
          fiveNodeAffineSecondKind rho sigma := hK
    calc
      (X - C a₂) * ((X - C a₁) * (X - C a₀) - C b₁) -
          C b₂ * (X - C a₀) =
        (X - C a₀) *
            ((X - C a₂) * (X - C a₁) - C b₂) -
          C b₁ * (X - C a₂) := by ring
      _ = (X - C a₀) * fiveNodeAffineSecondKind rho sigma -
          C b₁ * (X - C a₂) := by rw [hK']
  have hHchart : twoStepWeightPolynomialEnergy lam w =
      fiveNodeAffinePrecedingNorm rho sigma b c := by
    rw [hH, hb₂scale]
    dsimp [fiveNodeAffinePrecedingNorm,
      fiveNodeNormalizedPrecedingNorm]
    rw [← hb₁scale]
    ring
  exact ⟨a, b, c, hb, hc, hc1, hPchart, hRchart, hHchart⟩

/-! ## The paired physical-coordinate package -/

/-- The total mass of the unnormalized partner is exactly the canonical
cubic energy.  This removes the scalar normalization hypothesis that was
temporarily explicit in the normalized local package. -/
theorem sum_threeStepUnnormalizedNextWeight_eq_threeStepWeightEnergy
    (lam w : Fin 5 → ℝ) :
    ∑ i, threeStepUnnormalizedNextWeight lam w i =
      threeStepWeightEnergy lam w := by
  simp only [threeStepUnnormalizedNextWeight, threeStepWeightEnergy,
    cubicMonicEnergy, threeStepWeightPolynomial_eval, threeStepWeightEval]

/-- Orbit affine fixed-pair package. The common second-kind roots
are kept in physical coordinates, while all six Jacobi parameters are
dimensionless parameters of the normalized `0,1` chart. The kernels and
their CD identities remain in the physical coordinate.

No raw-partner-mass assumption is
present: it follows from `henergy` and the definition of the cubic energy. -/
theorem fiveNodePositiveAffineFixedPair_exists_jacobiKernelData
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {C0 alpha h rho sigma : ℝ}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hC0 : 0 < C0)
    (henergy : threeStepWeightEnergy lam w = C0)
    (hrhosigma : rho < sigma)
    (hfactor :
      threeStepWeightPolynomial lam w *
            threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hsecondP : fiveNodeSecondKindPolynomial lam w
        (threeStepWeightPolynomial lam w) =
      fiveNodeAffineSecondKind rho sigma)
    (hsecondQ : fiveNodeSecondKindPolynomial lam
        (threeStepNormalizedPartnerWeight lam w C0)
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)) =
      fiveNodeAffineSecondKind rho sigma) :
    ∃ a b c A B f : ℝ,
      0 < b ∧ 0 < c ∧ c < 1 ∧
      0 < B ∧ 0 < f ∧ f < 1 ∧
      threeStepWeightPolynomial lam w =
        fiveNodeAffinePhaseCubic rho sigma a b c ∧
      threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) =
        fiveNodeAffinePhaseCubic rho sigma A B f ∧
      twoStepWeightPolynomial lam w =
        fiveNodeAffinePrecedingQuadratic rho sigma a b c ∧
      twoStepWeightPolynomialEnergy lam w =
        fiveNodeAffinePrecedingNorm rho sigma b c ∧
      C (fiveNodeAffinePrecedingNorm rho sigma b c) * (X - C h) *
          threeStepReproducingKernelPolynomial lam w h =
        threeStepWeightPolynomial lam w *
            C ((fiveNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          fiveNodeAffinePrecedingQuadratic rho sigma a b c *
            C ((threeStepWeightPolynomial lam w).eval h) ∧
      C (fiveNodeAffinePrecedingNorm rho sigma B f) * (X - C h) *
          threeStepNormalizedPartnerReproducingKernel lam w C0 h =
        threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) *
            C ((fiveNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          fiveNodeAffinePrecedingQuadratic rho sigma A B f *
            C ((threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)).eval h) ∧
      (Lagrange.nodal Finset.univ lam).IsMonicOfDegree 5 := by
  let raw := threeStepUnnormalizedNextWeight lam w
  let wQ := threeStepNormalizedPartnerWeight lam w C0
  let P := threeStepWeightPolynomial lam w
  let Q := threeStepWeightPolynomial lam raw
  have hrawMass : ∑ i, raw i = C0 := by
    dsimp [raw]
    rw [sum_threeStepUnnormalizedNextWeight_eq_threeStepWeightEnergy,
      henergy]
  have hprod : ∀ i, P.eval (lam i) * Q.eval (lam i) = C0 := by
    simpa [P, Q, raw] using
      fiveNode_product_at_nodes_of_completedFactor hfactor
  have hPne : ∀ i, P.eval (lam i) ≠ 0 := by
    intro i hz
    have hi := hprod i
    rw [hz, zero_mul] at hi
    exact hC0.ne' hi.symm
  have hwQ : ∀ i, 0 < wQ i := by
    simpa [wQ, P] using
      threeStepNormalizedPartnerWeight_pos hw hC0 hPne
  have hmassQ : ∑ i, wQ i = 1 := by
    dsimp [wQ, threeStepNormalizedPartnerWeight]
    rw [← Finset.sum_div, show ∑ i, raw i = C0 by exact hrawMass]
    exact div_self hC0.ne'
  have hdetP2 := finiteMomentGram_two_det_ne_zero_of_positive_five hlam hw
  have hdetP3 := finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hdetQ2 := finiteMomentGram_two_det_ne_zero_of_positive_five hlam hwQ
  have hdetQ3 := finiteMomentGram_three_det_ne_zero_of_positive_five hlam hwQ
  have hrawPos : ∀ i, 0 < raw i := by
    intro i
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))
  have hdetRaw3 := finiteMomentGram_three_det_ne_zero_of_positive_five
    hlam hrawPos
  have hQeq : threeStepWeightPolynomial lam wQ = Q := by
    exact threeStepWeightPolynomial_normalizedPartner_eq_raw
      hC0.ne' hdetRaw3 hdetQ3
  obtain ⟨a, b, c, hb, hc, hc1, hPchart, hRPchart, hHPchart⟩ :=
    finitePositiveThreeStep_exists_affineJacobiChart
      hlam hw hmass hdetP2 hdetP3 hrhosigma hsecondP
  have hsecondQ' : fiveNodeSecondKindPolynomial lam wQ
      (threeStepWeightPolynomial lam wQ) =
        fiveNodeAffineSecondKind rho sigma := by
    rw [hQeq]
    simpa [wQ, Q, raw] using hsecondQ
  obtain ⟨A, B, f, hB, hf, hf1, hQchartNorm, hRQchart, hHQchart⟩ :=
    finitePositiveThreeStep_exists_affineJacobiChart
      hlam hwQ hmassQ hdetQ2 hdetQ3 hrhosigma hsecondQ'
  have hQchart : Q = fiveNodeAffinePhaseCubic rho sigma A B f := by
    rw [← hQeq]
    exact hQchartNorm
  have hCDP := threeStepWeightPolynomial_christoffelDarboux
    lam w h hdetP3 hdetP2
  have hCDP' :
      C (fiveNodeAffinePrecedingNorm rho sigma b c) * (X - C h) *
          threeStepReproducingKernelPolynomial lam w h =
        threeStepWeightPolynomial lam w *
            C ((fiveNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          fiveNodeAffinePrecedingQuadratic rho sigma a b c *
            C ((threeStepWeightPolynomial lam w).eval h) := by
    simpa [hRPchart, hHPchart] using hCDP
  let kQ := threeStepNormalizedPartnerReproducingKernel lam w C0 h
  have hkQdeg : kQ.natDegree ≤ 2 := by
    dsimp [kQ, threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two lam raw h)
  have hQorth : ∀ j : Fin 3,
      finitePolynomialMoment lam wQ
        (threeStepWeightPolynomial lam wQ) (j : ℕ) = 0 := by
    intro j
    simpa [finitePolynomialMoment, threeStepWeightPolynomial_eval,
      threeStepWeightEval] using
      generalMonicCoefficients_orthogonal 3 lam wQ hdetQ3 j
  have hRQorth : ∀ j : Fin 2,
      finitePolynomialMoment lam wQ
        (twoStepWeightPolynomial lam wQ) (j : ℕ) = 0 :=
    twoStepWeightPolynomial_orthogonal lam wQ hdetQ2
  have hCDQraw := finite_threeStep_christoffelDarboux
    hdetQ3
    (threeStepWeightPolynomial_isMonicOfDegree lam wQ)
    (twoStepWeightPolynomial_isMonicOfDegree lam wQ)
    hkQdeg hQorth hRQorth
    (threeStepNormalizedPartnerKernel_moment hC0.ne' hdetRaw3)
    (H := twoStepWeightPolynomialEnergy lam wQ)
    (h := h) rfl
  have hCDQ' :
      C (fiveNodeAffinePrecedingNorm rho sigma B f) * (X - C h) *
          threeStepNormalizedPartnerReproducingKernel lam w C0 h =
        Q * C ((fiveNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          fiveNodeAffinePrecedingQuadratic rho sigma A B f * C (Q.eval h) := by
    simpa [kQ, hQeq, hRQchart, hHQchart] using hCDQraw
  have hD : (Lagrange.nodal Finset.univ lam).IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [Lagrange.natDegree_nodal]
  refine ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
    hPchart, ?_, hRPchart, hHPchart, hCDP', ?_, hD⟩
  · simpa [Q, raw] using hQchart
  · simpa [Q, raw] using hCDQ'

end

end ProofProject
