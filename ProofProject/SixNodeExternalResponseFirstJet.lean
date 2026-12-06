module

public import ProofProject.SixNodeExternalResponse

@[expose] public section


/-!
# The returned six-node normal first variation

This module completes the bridge. The differentiated
factor identity has one degree-six multiple, whose coefficient is the
affine completion-normal first variation, and a brace of degree at most two.
Uniqueness of monic polynomial division therefore extracts the normal
variation exactly. Substitution of the returned Uvarov
cubic jets identifies it with the kernel quotient.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

/-! ## Quotient extraction from the differentiated factor identity -/

/-- A displayed factorization by a monic sextic with a low-degree remainder
identifies the Mathlib monic quotient.  No bound on the quotient itself is
needed. -/
theorem sixNode_divByMonic_eq_of_factor_lowDegree
    {D G T R : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hR : R.natDegree ≤ 5)
    (hfactor : G = D * T + R) :
    G /ₘ D = T := by
  have hdegree : R.degree < D.degree := by
    by_cases hRzero : R = 0
    · rw [hRzero, Polynomial.degree_zero,
        Polynomial.degree_eq_natDegree hD.monic.ne_zero,
        hD.natDegree_eq]
      exact WithBot.bot_lt_coe 6
    · rw [Polynomial.degree_eq_natDegree hRzero,
        Polynomial.degree_eq_natDegree hD.monic.ne_zero,
        hD.natDegree_eq]
      exact_mod_cast hR.trans_lt (by omega : 5 < 6)
  exact (Polynomial.div_modByMonic_unique T R hD.monic
    ⟨by rw [add_comm]; exact hfactor.symm, hdegree⟩).1

/-- The affine normal first variation is the quotient of the
returned cubic variation.  The three terms in braces are retained exactly;
only their degree, not their values, is used. -/
theorem sixNode_returnedNormalVariation_eq_quotient_of_factorJet
    {D K P Q pOut qOut deltaU deltaK deltaK1 : ℝ[X]}
    {deltaH C0 : ℝ}
    (hD : D.IsMonicOfDegree 6)
    (hK : K.natDegree ≤ 2)
    (hdeltaK : deltaK.natDegree ≤ 1)
    (hdeltaK1 : deltaK1.natDegree ≤ 1)
    (hfactorJet :
      K * (pOut * Q + P * qOut) =
        D * deltaU +
          (C deltaH * K + C C0 * (deltaK1 - deltaK))) :
    deltaU = (K * (P * qOut + Q * pOut)) /ₘ D := by
  let R := C deltaH * K + C C0 * (deltaK1 - deltaK)
  have hR : R.natDegree ≤ 2 := by
    have hfirst : (C deltaH * K).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le deltaH K).trans hK
    have hdiff : (deltaK1 - deltaK).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hdeltaK1 hdeltaK)
    have hsecond : (C C0 * (deltaK1 - deltaK)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le C0 (deltaK1 - deltaK)).trans hdiff
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le hfirst (hsecond.trans (by omega)))
  have hfactor :
      K * (P * qOut + Q * pOut) = D * deltaU + R := by
    calc
      K * (P * qOut + Q * pOut) = K * (pOut * Q + P * qOut) := by ring
      _ = D * deltaU + R := by simpa [R] using hfactorJet
  exact (sixNode_divByMonic_eq_of_factor_lowDegree hD
    (hR.trans (by omega)) hfactor).symm

/-! ## Substitution of the returned Uvarov jets -/

/-- A returned cubic combination satisfying six-node normal form has sextic
quotient equal to the signed affine response. -/
theorem sixNode_affineExternalResponse_eq_returnedKernelQuotient
    {rho sigma a b c A B f h C0 : ℝ}
    {D kP kQ pOut qOut : ℝ[X]}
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
            C ((sixNodeAffinePhaseCubic rho sigma A B f).eval h))
    (hreturned :
      sixNodeAffinePhaseCubic rho sigma a b c * qOut +
          sixNodeAffinePhaseCubic rho sigma A B f * pOut =
        C (4 * (sixNodeAffinePhaseCubic rho sigma a b c).eval h) *
          (sixNodeAffinePhaseCubic rho sigma a b c * kQ -
            sixNodeAffinePhaseCubic rho sigma A B f * kP)) :
    (sixNodeAffineSecondKind rho sigma *
        (sixNodeAffinePhaseCubic rho sigma a b c * qOut +
          sixNodeAffinePhaseCubic rho sigma A B f * pOut)) /ₘ D =
      sixNodeAffineExternalResponse rho sigma a b c A B f h := by
  let P := sixNodeAffinePhaseCubic rho sigma a b c
  let Q := sixNodeAffinePhaseCubic rho sigma A B f
  let K := sixNodeAffineSecondKind rho sigma
  let S := P * kQ - Q * kP
  let G := K * S
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using
      sixNodeAffinePhaseCubic_isMonicOfDegree rho sigma a b c
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using
      sixNodeAffinePhaseCubic_isMonicOfDegree rho sigma A B f
  have hK : K.IsMonicOfDegree 2 := by
    simpa [K] using sixNodeAffineSecondKind_isMonicOfDegree rho sigma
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
  have hnum :
      K * (C (4 * P.eval h) * S) = C (4 * P.eval h) * G := by
    dsimp [G]
    ring
  rw [show sixNodeAffineSecondKind rho sigma *
      (sixNodeAffinePhaseCubic rho sigma a b c * qOut +
        sixNodeAffinePhaseCubic rho sigma A B f * pOut) =
      K * (P * qOut + Q * pOut) by rfl,
    hreturned]
  change (K * (C (4 * P.eval h) * S)) /ₘ D = _
  rw [hnum, sixNode_divByMonic_sextic_C_mul
    (4 * P.eval h) hD hGdeg]
  exact sixNode_affineExternalResponse_eq_kernelQuotient
    hD hHP hHQ hkP hkQ hfactor hCDP hCDQ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The orbit bridge. Here `deltaU` is the
coefficientwise first derivative of the returned affine completion normal;
`deltaK,deltaK1,deltaH` are the other factor-coordinate derivatives in the
exact differentiated factor identity. The conclusion identifies that
derivative with the normal derivative, using the Uvarov insertion and returned
directions rather than postulating the cubic jets. -/
theorem threeStep_externalReturnedSixNodeNormalVariation_eq_affineResponse
    {lam w : ι → ℝ} (e : ι)
    {C0 rho sigma a b c A B f deltaH : ℝ}
    {D deltaU deltaK deltaK1 : ℝ[X]}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwe : w e = 0)
    (hcore : ∀ i, i ≠ e →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam e) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam e) = -C0)
    (hD : D.IsMonicOfDegree 6)
    (hdeltaK : deltaK.natDegree ≤ 1)
    (hdeltaK1 : deltaK1.natDegree ≤ 1)
    (hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0)
    (hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0)
    (hPchart : threeStepWeightPolynomial lam w =
      sixNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) =
      sixNodeAffinePhaseCubic rho sigma A B f)
    (hfactor :
      threeStepWeightPolynomial lam w *
            threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) - C C0 = D)
    (hCDP :
      C (sixNodeAffinePrecedingNorm rho sigma b c) * (X - C (lam e)) *
          threeStepReproducingKernelPolynomial lam w (lam e) =
        threeStepWeightPolynomial lam w *
            C ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval
              (lam e)) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            C ((threeStepWeightPolynomial lam w).eval (lam e)))
    (hCDQ :
      C (sixNodeAffinePrecedingNorm rho sigma B f) * (X - C (lam e)) *
          threeStepNormalizedPartnerReproducingKernel lam w C0 (lam e) =
        threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) *
            C ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval
              (lam e)) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            C ((threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)).eval (lam e)))
    (hfactorJet :
      let P := threeStepWeightPolynomial lam w
      let Q := threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w)
      let pOut := threeStepWeightPolynomialVariation lam w
        (threeStepExternalReturnedCoreDirection lam w
          (threeStepExternalInsertionDirection w e) C0)
      let qOut := threeStepWeightPolynomialVariation lam
        (threeStepUnnormalizedNextWeight lam w)
        (threeStepExternalReturnedPartnerDirection lam w
          (threeStepExternalInsertionDirection w e) C0)
      sixNodeAffineSecondKind rho sigma * (pOut * Q + P * qOut) =
        D * deltaU +
          (C deltaH * sixNodeAffineSecondKind rho sigma +
            C C0 * (deltaK1 - deltaK))) :
    deltaU =
      sixNodeAffineExternalResponse rho sigma a b c A B f (lam e) := by
  let P := threeStepWeightPolynomial lam w
  let Q := threeStepWeightPolynomial lam
    (threeStepUnnormalizedNextWeight lam w)
  let K := sixNodeAffineSecondKind rho sigma
  let kP := threeStepReproducingKernelPolynomial lam w (lam e)
  let kQ := threeStepNormalizedPartnerReproducingKernel lam w C0 (lam e)
  let pOut := threeStepWeightPolynomialVariation lam w
    (threeStepExternalReturnedCoreDirection lam w
      (threeStepExternalInsertionDirection w e) C0)
  let qOut := threeStepWeightPolynomialVariation lam
    (threeStepUnnormalizedNextWeight lam w)
    (threeStepExternalReturnedPartnerDirection lam w
      (threeStepExternalInsertionDirection w e) C0)
  have hkP : kP.natDegree ≤ 2 :=
    threeStepReproducingKernelPolynomial_natDegree_le_two lam w (lam e)
  have hkQ : kQ.natDegree ≤ 2 := by
    dsimp [kQ, threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two
        lam (threeStepUnnormalizedNextWeight lam w) (lam e))
  have hKdeg : K.natDegree ≤ 2 := by
    exact (sixNodeAffineSecondKind_isMonicOfDegree rho sigma).natDegree_eq.le
  have hnormalQuotient :
      deltaU = (K * (P * qOut + Q * pOut)) /ₘ D := by
    exact sixNode_returnedNormalVariation_eq_quotient_of_factorJet
      hD hKdeg hdeltaK hdeltaK1 (by
        simpa [P, Q, K, pOut, qOut] using hfactorJet)
  have hreturned :
      P * qOut + Q * pOut =
        C (4 * P.eval (lam e)) * (P * kQ - Q * kP) := by
    exact threeStep_externalReturnedKernelCombination
      e hC0 hdetP hdetQ hwe hcore hneutral
  have hfactor' :
      sixNodeAffinePhaseCubic rho sigma a b c *
            sixNodeAffinePhaseCubic rho sigma A B f - C C0 = D := by
    rw [← hPchart, ← hQchart]
    exact hfactor
  have hCDP' :
      C (sixNodeAffinePrecedingNorm rho sigma b c) * (X - C (lam e)) * kP =
        sixNodeAffinePhaseCubic rho sigma a b c *
            C ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval
              (lam e)) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            C ((sixNodeAffinePhaseCubic rho sigma a b c).eval (lam e)) := by
    rw [← hPchart]
    exact hCDP
  have hCDQ' :
      C (sixNodeAffinePrecedingNorm rho sigma B f) * (X - C (lam e)) * kQ =
        sixNodeAffinePhaseCubic rho sigma A B f *
            C ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval
              (lam e)) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            C ((sixNodeAffinePhaseCubic rho sigma A B f).eval (lam e)) := by
    rw [← hQchart]
    exact hCDQ
  have hreturned' :
      sixNodeAffinePhaseCubic rho sigma a b c * qOut +
          sixNodeAffinePhaseCubic rho sigma A B f * pOut =
        C (4 * (sixNodeAffinePhaseCubic rho sigma a b c).eval (lam e)) *
          (sixNodeAffinePhaseCubic rho sigma a b c * kQ -
            sixNodeAffinePhaseCubic rho sigma A B f * kP) := by
    simpa [P, Q, hPchart, hQchart] using hreturned
  rw [hnormalQuotient]
  have hresponse := sixNode_affineExternalResponse_eq_returnedKernelQuotient
    hD hHP hHQ hkP hkQ hfactor' hCDP' hCDQ' hreturned'
  simpa only [K, P, Q, hPchart, hQchart] using hresponse

/-- Stated directly for an affine-normal first variation already
identified by the normal derivative. Both endpoint exclusions are explicit; no restriction
is imposed on which of the three components of
`ℝ \ {rho,sigma}` contains the external point. -/
theorem sixNode_returnedNormalVariation_endpoint_signs_of_eq_response
    {rho sigma a b c A B f h C0 : ℝ} {deltaU : ℝ[X]}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hhrho : h ≠ rho) (hhsigma : h ≠ sigma)
    (hneutral :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval h *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval h = -C0)
    (hdeltaU : deltaU =
      sixNodeAffineExternalResponse rho sigma a b c A B f h) :
    (((rho < h → 0 < deltaU.eval rho) ∧
        (h < rho → deltaU.eval rho < 0)) ∧
      ((h < sigma → 0 < deltaU.eval sigma) ∧
        (sigma < h → deltaU.eval sigma < 0))) := by
  rw [hdeltaU]
  exact ⟨sixNodeAffineExternalResponse_eval_rho_sign
      hrhosigma hb hc hc1 hB hf hf1 hC0 hhrho hneutral,
    sixNodeAffineExternalResponse_eval_sigma_sign
      hrhosigma hb hc hc1 hB hf hf1 hC0 hhsigma hneutral⟩

end

end ProofProject
