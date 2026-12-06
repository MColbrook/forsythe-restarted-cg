module

public import ProofProject.FiveNodeExternalNormalizedResponseBridge

@[expose] public section


/-!
# The six-node external affine response

This is the polynomial-division and endpoint-sign part of (equivalently six-node normal form). The positive Jacobi chart and its
Christoffel--Darboux coefficient calculation are shared with the five-node
boundary argument. The new point here is that the common second-kind
quadratic multiplies the kernel difference before division by a monic
sextic, rather than one linear factor multiplying it before division by a
monic quintic.

No resultant or root-separation hypothesis occurs in the quotient. In
particular, the statement is insensitive to simple or tied allocations of
the cubic factors away from the six spectral nodes.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-! ## The physical positive-Jacobi chart -/

/-- The common second-kind quadratic in physical spectral coordinates. -/
def sixNodeAffineSecondKind (rho sigma : ℝ) : ℝ[X] :=
  (X - C rho) * (X - C sigma)

/-- The normalized positive-Jacobi phase cubic pulled back to the physical
spectral coordinate. -/
def sixNodeAffinePhaseCubic
    (rho sigma a b c : ℝ) : ℝ[X] :=
  let delta := sigma - rho
  (X - C (rho + delta * a)) * sixNodeAffineSecondKind rho sigma -
    C (delta ^ 2 * b) * (X - C (rho + delta * c))

/-- The preceding monic quadratic in physical coordinates. -/
def sixNodeAffinePrecedingQuadratic
    (rho sigma a b c : ℝ) : ℝ[X] :=
  let delta := sigma - rho
  (X - C (rho + delta * (1 - c))) *
      (X - C (rho + delta * a)) - C (delta ^ 2 * b)

/-- The squared norm of the physical preceding quadratic. -/
def sixNodeAffinePrecedingNorm
    (rho sigma b c : ℝ) : ℝ :=
  (sigma - rho) ^ 4 * fiveNodeNormalizedPrecedingNorm b c

@[simp]
theorem sixNodeAffineSecondKind_eval_normalized
    (rho sigma x : ℝ) :
    (sixNodeAffineSecondKind rho sigma).eval
        (rho + (sigma - rho) * x) =
      (sigma - rho) ^ 2 * fiveNodeNormalizedSecondKind.eval x := by
  simp [sixNodeAffineSecondKind, fiveNodeNormalizedSecondKind]
  ring

@[simp]
theorem sixNodeAffinePhaseCubic_eval_normalized
    (rho sigma a b c x : ℝ) :
    (sixNodeAffinePhaseCubic rho sigma a b c).eval
        (rho + (sigma - rho) * x) =
      (sigma - rho) ^ 3 *
        (fiveNodeNormalizedPhaseCubic a b c).eval x := by
  simp [sixNodeAffinePhaseCubic, fiveNodeNormalizedPhaseCubic,
    sixNodeAffineSecondKind, fiveNodeNormalizedSecondKind]
  ring

@[simp]
theorem sixNodeAffinePrecedingQuadratic_eval_normalized
    (rho sigma a b c x : ℝ) :
    (sixNodeAffinePrecedingQuadratic rho sigma a b c).eval
        (rho + (sigma - rho) * x) =
      (sigma - rho) ^ 2 *
        (fiveNodeNormalizedPrecedingQuadratic a b c).eval x := by
  simp [sixNodeAffinePrecedingQuadratic,
    fiveNodeNormalizedPrecedingQuadratic]
  ring

/-- The physical-coordinate leading coefficient in the kernel
difference. -/
def sixNodeAffineExternalResponseSlope
    (rho sigma a b c A B f h : ℝ) : ℝ :=
  (sixNodeAffinePrecedingQuadratic rho sigma A B f).eval h /
      sixNodeAffinePrecedingNorm rho sigma B f -
    (sixNodeAffinePrecedingQuadratic rho sigma a b c).eval h /
      sixNodeAffinePrecedingNorm rho sigma b c

/-- The affine response in physical spectral coordinates. -/
def sixNodeAffineExternalResponse
    (rho sigma a b c A B f h : ℝ) : ℝ[X] :=
  let P := sixNodeAffinePhaseCubic rho sigma a b c
  let Q := sixNodeAffinePhaseCubic rho sigma A B f
  let HP := sixNodeAffinePrecedingNorm rho sigma b c
  let HQ := sixNodeAffinePrecedingNorm rho sigma B f
  let s5 := sixNodeAffineExternalResponseSlope
    rho sigma a b c A B f h
  C (4 * P.eval h) *
    (C s5 * X +
      C ((h - rho - sigma) * s5 + P.eval h / HP - Q.eval h / HQ))

/-- Exact affine covariance of the response.  Its positive square scaling
is the uniform endpoint-sign transport used after normalizing
`rho,sigma` to `0,1`. -/
theorem sixNodeAffineExternalResponse_eval_normalized
    {rho sigma a b c A B f h x : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1) :
    (sixNodeAffineExternalResponse rho sigma a b c A B f h).eval
        (rho + (sigma - rho) * x) =
      (sigma - rho) ^ 2 *
        (fiveNodeNormalizedExternalResponse a b c A B f
          ((h - rho) / (sigma - rho))).eval x := by
  let delta := sigma - rho
  let eta := (h - rho) / delta
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have heta : rho + delta * eta = h := by
    dsimp [eta]
    field_simp [hdelta.ne']
    ring
  have hP := sixNodeAffinePhaseCubic_eval_normalized
    rho sigma a b c eta
  have hQ := sixNodeAffinePhaseCubic_eval_normalized
    rho sigma A B f eta
  have hRP := sixNodeAffinePrecedingQuadratic_eval_normalized
    rho sigma a b c eta
  have hRQ := sixNodeAffinePrecedingQuadratic_eval_normalized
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
      sixNodeAffineExternalResponseSlope rho sigma a b c A B f h =
        fiveNodeNormalizedExternalResponseSlope a b c A B f eta /
          delta ^ 2 := by
    dsimp [sixNodeAffineExternalResponseSlope,
      fiveNodeNormalizedExternalResponseSlope,
      sixNodeAffinePrecedingNorm]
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
  simp only [sixNodeAffineExternalResponse,
    fiveNodeNormalizedExternalResponse, eval_mul, eval_C, eval_add, eval_X]
  change
    (4 * (sixNodeAffinePhaseCubic rho sigma a b c).eval h) *
        (sixNodeAffineExternalResponseSlope rho sigma a b c A B f h *
            (rho + delta * x) +
          ((h - rho - sigma) *
              sixNodeAffineExternalResponseSlope
                rho sigma a b c A B f h +
            (sixNodeAffinePhaseCubic rho sigma a b c).eval h /
              sixNodeAffinePrecedingNorm rho sigma b c -
            (sixNodeAffinePhaseCubic rho sigma A B f).eval h /
              sixNodeAffinePrecedingNorm rho sigma B f)) = _
  rw [hP, hQ, hslope]
  dsimp [sixNodeAffinePrecedingNorm]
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

/-- Normal derivative at the lower physical second-kind root. -/
theorem sixNodeAffineExternalResponse_eval_rho_sign
    {rho sigma a b c A B f h C0 : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hh : h ≠ rho)
    (hneutral :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval h *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval h = -C0) :
    ((rho < h →
        0 < (sixNodeAffineExternalResponse
          rho sigma a b c A B f h).eval rho) ∧
      (h < rho →
        (sixNodeAffineExternalResponse
          rho sigma a b c A B f h).eval rho < 0)) := by
  let delta := sigma - rho
  let eta := (h - rho) / delta
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have heta : rho + delta * eta = h := by
    dsimp [eta]
    field_simp [hdelta.ne']
    ring
  have hP := sixNodeAffinePhaseCubic_eval_normalized
    rho sigma a b c eta
  have hQ := sixNodeAffinePhaseCubic_eval_normalized
    rho sigma A B f eta
  rw [heta] at hP hQ
  have hneutral' :
      (fiveNodeNormalizedPhaseCubic a b c).eval eta *
        (fiveNodeNormalizedPhaseCubic A B f).eval eta =
          -(C0 / delta ^ 6) := by
    calc
      (fiveNodeNormalizedPhaseCubic a b c).eval eta *
          (fiveNodeNormalizedPhaseCubic A B f).eval eta =
          ((delta ^ 3 *
              (fiveNodeNormalizedPhaseCubic a b c).eval eta) *
            (delta ^ 3 *
              (fiveNodeNormalizedPhaseCubic A B f).eval eta)) /
                delta ^ 6 := by
                  field_simp [hdelta.ne']
      _ = -C0 / delta ^ 6 := by rw [← hP, ← hQ, hneutral]
      _ = -(C0 / delta ^ 6) := by ring
  have heta0 : eta ≠ 0 := by
    intro hetaZero
    apply hh
    calc
      h = rho + delta * eta := heta.symm
      _ = rho := by rw [hetaZero]; ring
  have hCscale : 0 < C0 / delta ^ 6 :=
    div_pos hC0 (pow_pos hdelta 6)
  have hsign := fiveNodeNormalizedExternalResponse_eval_zero_sign
    hb hc hc1 hB hf hf1 hCscale heta0 hneutral'
  have hcov := sixNodeAffineExternalResponse_eval_normalized
    (rho := rho) (sigma := sigma) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f) (h := h) (x := 0)
    hrhosigma hb hc hc1 hB hf hf1
  have hcov' :
      (sixNodeAffineExternalResponse
          rho sigma a b c A B f h).eval rho =
        delta ^ 2 *
          (fiveNodeNormalizedExternalResponse a b c A B f eta).eval 0 := by
    simpa [delta, eta] using hcov
  constructor
  · intro hrhoh
    have hetaPos : 0 < eta := div_pos (sub_pos.mpr hrhoh) hdelta
    rw [hcov']
    exact mul_pos (sq_pos_of_pos hdelta) (hsign.1 hetaPos)
  · intro hhrho
    have hetaNeg : eta < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hhrho) hdelta
    rw [hcov']
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hdelta) (hsign.2 hetaNeg)

/-- Normal derivative at the upper physical second-kind root. -/
theorem sixNodeAffineExternalResponse_eval_sigma_sign
    {rho sigma a b c A B f h C0 : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hh : h ≠ sigma)
    (hneutral :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval h *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval h = -C0) :
    ((h < sigma →
        0 < (sixNodeAffineExternalResponse
          rho sigma a b c A B f h).eval sigma) ∧
      (sigma < h →
        (sixNodeAffineExternalResponse
          rho sigma a b c A B f h).eval sigma < 0)) := by
  let delta := sigma - rho
  let eta := (h - rho) / delta
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have heta : rho + delta * eta = h := by
    dsimp [eta]
    field_simp [hdelta.ne']
    ring
  have hP := sixNodeAffinePhaseCubic_eval_normalized
    rho sigma a b c eta
  have hQ := sixNodeAffinePhaseCubic_eval_normalized
    rho sigma A B f eta
  rw [heta] at hP hQ
  have hneutral' :
      (fiveNodeNormalizedPhaseCubic a b c).eval eta *
        (fiveNodeNormalizedPhaseCubic A B f).eval eta =
          -(C0 / delta ^ 6) := by
    calc
      (fiveNodeNormalizedPhaseCubic a b c).eval eta *
          (fiveNodeNormalizedPhaseCubic A B f).eval eta =
          ((delta ^ 3 *
              (fiveNodeNormalizedPhaseCubic a b c).eval eta) *
            (delta ^ 3 *
              (fiveNodeNormalizedPhaseCubic A B f).eval eta)) /
                delta ^ 6 := by
                  field_simp [hdelta.ne']
      _ = -C0 / delta ^ 6 := by rw [← hP, ← hQ, hneutral]
      _ = -(C0 / delta ^ 6) := by ring
  have heta1 : eta ≠ 1 := by
    intro hetaOne
    apply hh
    calc
      h = rho + delta * eta := heta.symm
      _ = sigma := by rw [hetaOne]; dsimp [delta]; ring
  have hCscale : 0 < C0 / delta ^ 6 :=
    div_pos hC0 (pow_pos hdelta 6)
  have hsign := fiveNodeNormalizedExternalResponse_eval_one_sign
    hb hc hc1 hB hf hf1 hCscale heta1 hneutral'
  have hcov := sixNodeAffineExternalResponse_eval_normalized
    (rho := rho) (sigma := sigma) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f) (h := h) (x := 1)
    hrhosigma hb hc hc1 hB hf hf1
  have hcov' :
      (sixNodeAffineExternalResponse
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
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hdelta) (hsign.2 hetaGt)

theorem sixNodeAffineSecondKind_isMonicOfDegree
    (rho sigma : ℝ) :
    (sixNodeAffineSecondKind rho sigma).IsMonicOfDegree 2 := by
  exact (Polynomial.isMonicOfDegree_X_sub_one rho).mul
    (Polynomial.isMonicOfDegree_X_sub_one sigma)

theorem sixNodeAffinePhaseCubic_isMonicOfDegree
    (rho sigma a b c : ℝ) :
    (sixNodeAffinePhaseCubic rho sigma a b c).IsMonicOfDegree 3 := by
  apply ((Polynomial.isMonicOfDegree_X_sub_one
    (rho + (sigma - rho) * a)).mul
      (sixNodeAffineSecondKind_isMonicOfDegree rho sigma)).sub
  calc
    (C ((sigma - rho) ^ 2 * b) *
        (X - C (rho + (sigma - rho) * c))).natDegree ≤
        (X - C (rho + (sigma - rho) * c)).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ = 1 := Polynomial.natDegree_X_sub_C _
    _ < 3 := by omega

theorem sixNodeAffinePrecedingQuadratic_isMonicOfDegree
    (rho sigma a b c : ℝ) :
    (sixNodeAffinePrecedingQuadratic rho sigma a b c).IsMonicOfDegree 2 := by
  apply ((Polynomial.isMonicOfDegree_X_sub_one
    (rho + (sigma - rho) * (1 - c))).mul
      (Polynomial.isMonicOfDegree_X_sub_one
        (rho + (sigma - rho) * a))).sub
  rw [Polynomial.natDegree_C]
  omega

/-! ## Division of a degree-seven numerator by a monic sextic -/

/-- The affine quotient determined by the top two coefficients of a
degree-at-most-seven numerator and a monic sextic divisor. -/
def sixNodeMonicSexticAffineTopQuotient
    (D G : ℝ[X]) : ℝ[X] :=
  C (G.coeff 7) * X + C (G.coeff 6 - D.coeff 5 * G.coeff 7)

@[simp]
theorem sixNodeMonicSexticAffineTopQuotient_coeff_one
    (D G : ℝ[X]) :
    (sixNodeMonicSexticAffineTopQuotient D G).coeff 1 = G.coeff 7 := by
  simp [sixNodeMonicSexticAffineTopQuotient]

@[simp]
theorem sixNodeMonicSexticAffineTopQuotient_coeff_zero
    (D G : ℝ[X]) :
    (sixNodeMonicSexticAffineTopQuotient D G).coeff 0 =
      G.coeff 6 - D.coeff 5 * G.coeff 7 := by
  simp [sixNodeMonicSexticAffineTopQuotient]

/-- Top coefficients of a monic sextic times an affine-bounded
polynomial. -/
theorem sixNode_monicSextic_mul_affine_top_coefficients
    {D T : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hT : T.natDegree ≤ 1) :
    (D * T).coeff 7 = T.coeff 1 ∧
      (D * T).coeff 6 = D.coeff 5 * T.coeff 1 + T.coeff 0 := by
  have hD6 : D.coeff 6 = 1 :=
    (Polynomial.isMonicOfDegree_iff D 6).mp hD |>.2
  have hDzero (n : ℕ) (hn : 6 < n) : D.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hD.natDegree_eq.trans_lt hn)
  have hTzero (n : ℕ) (hn : 1 < n) : T.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hT.trans_lt hn)
  constructor <;>
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hDzero, hTzero, hD6]

/-- A monic-sextic factorization with a degree-at-most-five remainder is
recovered exactly by the two affine top coefficients. -/
theorem sixNodeMonicSexticAffineTopQuotient_eq_of_factor
    {D G T R : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hT : T.natDegree ≤ 1)
    (hR : R.natDegree ≤ 5)
    (hfactor : G = D * T + R) :
    sixNodeMonicSexticAffineTopQuotient D G = T := by
  have hR6 : R.coeff 6 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hR7 : R.coeff 7 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hmul := sixNode_monicSextic_mul_affine_top_coefficients hD hT
  have hG7 : G.coeff 7 = T.coeff 1 := by
    rw [hfactor, Polynomial.coeff_add, hR7, add_zero, hmul.1]
  have hG6 : G.coeff 6 = D.coeff 5 * T.coeff 1 + T.coeff 0 := by
    rw [hfactor, Polynomial.coeff_add, hR6, add_zero, hmul.2]
  apply Polynomial.ext
  intro n
  by_cases h0 : n = 0
  · subst n
    simp [hG6, hG7]
  by_cases h1 : n = 1
  · subst n
    simp [hG7]
  have hn : 1 < n := by omega
  have h1' : 1 ≠ n := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hT.trans_lt hn)]
  simp [sixNodeMonicSexticAffineTopQuotient, Polynomial.coeff_X,
    Polynomial.coeff_C, h0, h1']

/-- Mathlib's monic quotient of a degree-at-most-seven numerator by a monic
sextic is its affine top-coefficient quotient. -/
theorem sixNode_divByMonic_sextic_eq_affineTopQuotient
    {D G : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hG : G.natDegree ≤ 7) :
    G /ₘ D = sixNodeMonicSexticAffineTopQuotient D G := by
  let T := G /ₘ D
  let R := G %ₘ D
  have hT : T.natDegree ≤ 1 := by
    dsimp [T]
    rw [Polynomial.natDegree_divByMonic G hD.monic, hD.natDegree_eq]
    omega
  have hR : R.natDegree ≤ 5 := by
    by_cases hz : R = 0
    · simp [hz]
    · have hdegree := Polynomial.degree_modByMonic_lt G hD.monic
      rw [Polynomial.degree_eq_natDegree hz,
        Polynomial.degree_eq_natDegree hD.monic.ne_zero,
        hD.natDegree_eq] at hdegree
      have hnat : R.natDegree < 6 := by
        exact_mod_cast hdegree
      omega
  have hfactor : G = D * T + R := by
    have hdivision := Polynomial.modByMonic_add_div G D
    change R + D * T = G at hdivision
    rw [add_comm] at hdivision
    exact hdivision.symm
  exact (sixNodeMonicSexticAffineTopQuotient_eq_of_factor
    hD hT hR hfactor).symm

/-- Constant polynomial multiplication commutes with the restricted
degree-seven/degree-six monic quotient used by the external response. -/
theorem sixNode_divByMonic_sextic_C_mul
    {D G : ℝ[X]} (scalar : ℝ)
    (hD : D.IsMonicOfDegree 6)
    (hG : G.natDegree ≤ 7) :
    (C scalar * G) /ₘ D = C scalar * (G /ₘ D) := by
  have hscaled : (C scalar * G).natDegree ≤ 7 :=
    (Polynomial.natDegree_C_mul_le scalar G).trans hG
  rw [sixNode_divByMonic_sextic_eq_affineTopQuotient hD hscaled,
    sixNode_divByMonic_sextic_eq_affineTopQuotient hD hG]
  simp only [sixNodeMonicSexticAffineTopQuotient,
    Polynomial.coeff_C_mul]
  simp only [map_mul, map_sub]
  ring

/-! ## The sextic quotient is the signed affine Jacobi response -/

/-- The completed six-node factor identity fixes the subleading
coefficient of the monic nodal sextic. -/
theorem sixNode_completedFactor_sextic_coeff_five
    {P Q D : ℝ[X]} {C0 : ℝ}
    (hP : P.IsMonicOfDegree 3)
    (hQ : Q.IsMonicOfDegree 3)
    (hfactor : P * Q - C C0 = D) :
    D.coeff 5 = P.coeff 2 + Q.coeff 2 := by
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 5) hfactor
  rw [Polynomial.coeff_sub, Polynomial.coeff_C,
    if_neg (by omega : (5 : ℕ) ≠ 0), sub_zero,
    fiveNode_monicCubic_mul_monicCubic_coeff_five hP hQ] at hcoeff
  exact hcoeff.symm

/-- Normal derivative in a physical positive-Jacobi chart, before substituting the
returned Uvarov jet. The response notation is shared with the five-node
boundary chart because the affine polynomial and its endpoint formulas are
the same; only the divisor and the common factor in the numerator
have changed. -/
theorem sixNode_affineExternalResponse_eq_kernelQuotient
    {rho sigma a b c A B f h C0 : ℝ}
    {D kP kQ : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0)
    (hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0)
    (hkP : kP.natDegree ≤ 2)
    (hkQ : kQ.natDegree ≤ 2)
    (hfactor :
      sixNodeAffinePhaseCubic rho sigma a b c *
            sixNodeAffinePhaseCubic rho sigma A B f - C C0 = D)
    (hCDP :
      C (sixNodeAffinePrecedingNorm rho sigma b c) * (X - C h) * kP =
        sixNodeAffinePhaseCubic rho sigma a b c *
            C ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            C ((sixNodeAffinePhaseCubic rho sigma a b c).eval h))
    (hCDQ :
      C (sixNodeAffinePrecedingNorm rho sigma B f) * (X - C h) * kQ =
        sixNodeAffinePhaseCubic rho sigma A B f *
            C ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            C ((sixNodeAffinePhaseCubic rho sigma A B f).eval h)) :
    C (4 * (sixNodeAffinePhaseCubic rho sigma a b c).eval h) *
        ((sixNodeAffineSecondKind rho sigma *
          (sixNodeAffinePhaseCubic rho sigma a b c * kQ -
            sixNodeAffinePhaseCubic rho sigma A B f * kP)) /ₘ D) =
      sixNodeAffineExternalResponse rho sigma a b c A B f h := by
  let P := sixNodeAffinePhaseCubic rho sigma a b c
  let Q := sixNodeAffinePhaseCubic rho sigma A B f
  let K := sixNodeAffineSecondKind rho sigma
  let RP := sixNodeAffinePrecedingQuadratic rho sigma a b c
  let RQ := sixNodeAffinePrecedingQuadratic rho sigma A B f
  let HP := sixNodeAffinePrecedingNorm rho sigma b c
  let HQ := sixNodeAffinePrecedingNorm rho sigma B f
  let S := P * kQ - Q * kP
  let G := K * S
  let s5 := RQ.eval h / HQ - RP.eval h / HP
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using
      sixNodeAffinePhaseCubic_isMonicOfDegree rho sigma a b c
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using
      sixNodeAffinePhaseCubic_isMonicOfDegree rho sigma A B f
  have hK : K.IsMonicOfDegree 2 := by
    simpa [K] using sixNodeAffineSecondKind_isMonicOfDegree rho sigma
  have hRP : RP.IsMonicOfDegree 2 := by
    simpa [RP] using
      sixNodeAffinePrecedingQuadratic_isMonicOfDegree rho sigma a b c
  have hRQ : RQ.IsMonicOfDegree 2 := by
    simpa [RQ] using
      sixNodeAffinePrecedingQuadratic_isMonicOfDegree rho sigma A B f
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
  have hGdeg : G.natDegree ≤ 7 := by
    calc
      G.natDegree ≤ K.natDegree + S.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 2 + 5 := Nat.add_le_add hK.natDegree_eq.le hSdeg
      _ = 7 := by omega
  have hS6 : S.coeff 6 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hSdeg.trans_lt (by omega))
  have hS7 : S.coeff 7 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hSdeg.trans_lt (by omega))
  have hK2 : K.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff K 2).mp hK |>.2
  have hKzero (n : ℕ) (hn : 2 < n) : K.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hK.natDegree_eq.trans_lt hn)
  have hK1 : K.coeff 1 = -(rho + sigma) := by
    dsimp [K, sixNodeAffineSecondKind]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    ring
  have hG7 : G.coeff 7 = S.coeff 5 := by
    dsimp [G]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hS6, hS7, hK2, hKzero]
  have hG6 : G.coeff 6 = S.coeff 4 - (rho + sigma) * S.coeff 5 := by
    dsimp [G]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hS6, hK2, hK1, hKzero]
    ring
  have hD5 : D.coeff 5 = P.coeff 2 + Q.coeff 2 := by
    exact sixNode_completedFactor_sextic_coeff_five hP hQ
      (by simpa [P, Q] using hfactor)
  rw [show sixNodeAffineSecondKind rho sigma *
      (sixNodeAffinePhaseCubic rho sigma a b c * kQ -
        sixNodeAffinePhaseCubic rho sigma A B f * kP) = G by rfl,
    sixNode_divByMonic_sextic_eq_affineTopQuotient hD hGdeg]
  simp only [sixNodeMonicSexticAffineTopQuotient]
  rw [hG7, hG6, htop.1, htop.2, hD5]
  dsimp [sixNodeAffineExternalResponse,
    sixNodeAffineExternalResponseSlope]
  change C (4 * P.eval h) *
      (C s5 * X +
        C (((h + P.coeff 2 + Q.coeff 2) * s5 +
              P.eval h / HP - Q.eval h / HQ) -
            (rho + sigma) * s5 -
            (P.coeff 2 + Q.coeff 2) * s5)) =
    C (4 * P.eval h) *
      (C s5 * X +
        C ((h - rho - sigma) * s5 + P.eval h / HP - Q.eval h / HQ))
  congr 3
  ring

/-- The physical lower endpoint sign of the actual sextic kernel quotient.
The external point need only be distinct from the endpoint being evaluated. -/
theorem sixNode_affineKernelQuotient_eval_rho_sign
    {rho sigma a b c A B f h C0 : ℝ}
    {D kP kQ : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hh : h ≠ rho)
    (hkP : kP.natDegree ≤ 2)
    (hkQ : kQ.natDegree ≤ 2)
    (hfactor :
      sixNodeAffinePhaseCubic rho sigma a b c *
            sixNodeAffinePhaseCubic rho sigma A B f - C C0 = D)
    (hCDP :
      C (sixNodeAffinePrecedingNorm rho sigma b c) * (X - C h) * kP =
        sixNodeAffinePhaseCubic rho sigma a b c *
            C ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            C ((sixNodeAffinePhaseCubic rho sigma a b c).eval h))
    (hCDQ :
      C (sixNodeAffinePrecedingNorm rho sigma B f) * (X - C h) * kQ =
        sixNodeAffinePhaseCubic rho sigma A B f *
            C ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            C ((sixNodeAffinePhaseCubic rho sigma A B f).eval h))
    (hneutral :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval h *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval h = -C0) :
    let A_h := C (4 *
        (sixNodeAffinePhaseCubic rho sigma a b c).eval h) *
      ((sixNodeAffineSecondKind rho sigma *
        (sixNodeAffinePhaseCubic rho sigma a b c * kQ -
          sixNodeAffinePhaseCubic rho sigma A B f * kP)) /ₘ D)
    (rho < h → 0 < A_h.eval rho) ∧
      (h < rho → A_h.eval rho < 0) := by
  dsimp only
  have hdelta : sigma - rho ≠ 0 := sub_ne_zero.mpr hrhosigma.ne'
  have hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  rw [sixNode_affineExternalResponse_eq_kernelQuotient
    hD hHP hHQ hkP hkQ hfactor hCDP hCDQ]
  exact sixNodeAffineExternalResponse_eval_rho_sign
    hrhosigma hb hc hc1 hB hf hf1 hC0 hh hneutral

/-- The physical upper endpoint sign of the actual sextic kernel quotient.
The external point need only be distinct from the endpoint being evaluated. -/
theorem sixNode_affineKernelQuotient_eval_sigma_sign
    {rho sigma a b c A B f h C0 : ℝ}
    {D kP kQ : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hh : h ≠ sigma)
    (hkP : kP.natDegree ≤ 2)
    (hkQ : kQ.natDegree ≤ 2)
    (hfactor :
      sixNodeAffinePhaseCubic rho sigma a b c *
            sixNodeAffinePhaseCubic rho sigma A B f - C C0 = D)
    (hCDP :
      C (sixNodeAffinePrecedingNorm rho sigma b c) * (X - C h) * kP =
        sixNodeAffinePhaseCubic rho sigma a b c *
            C ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            C ((sixNodeAffinePhaseCubic rho sigma a b c).eval h))
    (hCDQ :
      C (sixNodeAffinePrecedingNorm rho sigma B f) * (X - C h) * kQ =
        sixNodeAffinePhaseCubic rho sigma A B f *
            C ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            C ((sixNodeAffinePhaseCubic rho sigma A B f).eval h))
    (hneutral :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval h *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval h = -C0) :
    let A_h := C (4 *
        (sixNodeAffinePhaseCubic rho sigma a b c).eval h) *
      ((sixNodeAffineSecondKind rho sigma *
        (sixNodeAffinePhaseCubic rho sigma a b c * kQ -
          sixNodeAffinePhaseCubic rho sigma A B f * kP)) /ₘ D)
    (h < sigma → 0 < A_h.eval sigma) ∧
      (sigma < h → A_h.eval sigma < 0) := by
  dsimp only
  have hdelta : sigma - rho ≠ 0 := sub_ne_zero.mpr hrhosigma.ne'
  have hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  rw [sixNode_affineExternalResponse_eq_kernelQuotient
    hD hHP hHQ hkP hkQ hfactor hCDP hCDQ]
  exact sixNodeAffineExternalResponse_eval_sigma_sign
    hrhosigma hb hc hc1 hB hf hf1 hC0 hh hneutral

end

end ProofProject
