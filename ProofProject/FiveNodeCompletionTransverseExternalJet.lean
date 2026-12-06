module

public import ProofProject.FiveNodeCompletionTransverseContinuation
public import ProofProject.FiveNodeCompletionClusterConormal

@[expose] public section


/-!
# The external first-jet polynomial for the transverse coordinate

The Uvarov calculation naturally produces an affine polynomial, not merely
its value at the recovery pivot.  This module names that polynomial in
intrinsic five-node terms and proves the strict sign of its contribution to
the adapted missing-root coordinate on either selected pivot side.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Five-node estimates in intrinsic five-node notation. This is the affine factor
normal produced to first order by inserting external squared mass at `eta k`
and applying the two-block return. -/
def fiveNodeExternalCompletionResponse
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ)
    (C0 theta : ℝ) (k : κ) : ℝ[X] :=
  let P := threeStepWeightPolynomial lam w
  let Q := threeStepWeightPolynomial lam
    (threeStepUnnormalizedNextWeight lam w)
  let kP := threeStepReproducingKernelPolynomial lam w (eta k)
  let kQ := threeStepNormalizedPartnerReproducingKernel
    lam w C0 (eta k)
  C (4 * P.eval (eta k)) *
    (((X - C theta) * (P * kQ - Q * kP)) /ₘ
      Lagrange.nodal Finset.univ lam)

/-- At a positive lower fixed-pair point the canonical Uvarov response is
the affine Jacobi-chart response, with all parameters satisfying the strict
positivity ranges used in the endpoint sign calculation. -/
theorem fiveNode_positive_recoveredFixedPair_lower_externalResponse_chart
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {eta : κ → ℝ} (k : κ)
    {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0) (hthetaAlpha : theta < alpha)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i)) :
    ∃ a b c A B f : ℝ,
      0 < b ∧ 0 < c ∧ c < 1 ∧
      0 < B ∧ 0 < f ∧ f < 1 ∧
      threeStepWeightPolynomial lam w =
        fiveNodeAffinePhaseCubic theta alpha a b c ∧
      threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) =
        fiveNodeAffinePhaseCubic theta alpha A B f ∧
      fiveNodeExternalCompletionResponse lam eta w C0 theta k =
        fiveNodeAffineExternalResponse
          theta alpha a b c A B f (eta k) := by
  obtain ⟨hPcanonical, henergy, hQcanonical, hproduct, hwQ,
      hsecondP, hsecondQ⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hfactorActual :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    rw [hPcanonical, hQcanonical]
    exact hfactor
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hPchart, hQchart, hRPchart, hHPchart, hCDP, hCDQ, hDmonic⟩ :=
    fiveNodePositiveAffineFixedPair_exists_jacobiKernelData
      hlam hw hmass hC0 henergy hthetaAlpha hfactorActual
      (by
        rw [hPcanonical]
        simpa [fiveNodeAffineSecondKind] using hsecondP)
      (by
        rw [hQcanonical]
        simpa [fiveNodeAffineSecondKind] using hsecondQ)
  have hHPne : fiveNodeAffinePrecedingNorm theta alpha b c ≠ 0 := by
    dsimp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
    exact mul_ne_zero
      (pow_ne_zero 4 (sub_ne_zero.mpr (ne_of_gt hthetaAlpha)))
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQne : fiveNodeAffinePrecedingNorm theta alpha B f ≠ 0 := by
    dsimp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
    exact mul_ne_zero
      (pow_ne_zero 4 (sub_ne_zero.mpr (ne_of_gt hthetaAlpha)))
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  have hkQdeg :
      (threeStepNormalizedPartnerReproducingKernel
        lam w C0 (eta k)).natDegree ≤ 2 := by
    dsimp [threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two
        lam (threeStepUnnormalizedNextWeight lam w) (eta k))
  have hkernel := fiveNode_affineExternalResponse_eq_kernelQuotient
    (rho := theta) (sigma := alpha) (theta := theta) (alpha := alpha)
    (h := eta k) (C0 := C0) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f)
    hDmonic hHPne hHQne
    (threeStepReproducingKernelPolynomial_natDegree_le_two
      lam w (eta k))
    hkQdeg (by rfl)
    (by simpa [hPchart, hQchart] using hfactorActual)
    (by simpa only [hPchart] using hCDP)
    (by simpa only [hQchart] using hCDQ)
  refine ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
    hPchart, hQchart, ?_⟩
  unfold fiveNodeExternalCompletionResponse
  rw [hPchart, hQchart]
  exact hkernel

/-- Reflected upper fixed-pair chart. -/
theorem fiveNode_positive_recoveredFixedPair_upper_externalResponse_chart
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {eta : κ → ℝ} (k : κ)
    {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0) (halphaTheta : alpha < theta)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i)) :
    ∃ a b c A B f : ℝ,
      0 < b ∧ 0 < c ∧ c < 1 ∧
      0 < B ∧ 0 < f ∧ f < 1 ∧
      threeStepWeightPolynomial lam w =
        fiveNodeAffinePhaseCubic alpha theta a b c ∧
      threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) =
        fiveNodeAffinePhaseCubic alpha theta A B f ∧
      fiveNodeExternalCompletionResponse lam eta w C0 theta k =
        fiveNodeAffineExternalResponse
          alpha theta a b c A B f (eta k) := by
  obtain ⟨hPcanonical, henergy, hQcanonical, hproduct, hwQ,
      hsecondP, hsecondQ⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hfactorActual :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    rw [hPcanonical, hQcanonical]
    exact hfactor
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hPchart, hQchart, hRPchart, hHPchart, hCDP, hCDQ, hDmonic⟩ :=
    fiveNodePositiveAffineFixedPair_exists_jacobiKernelData
      hlam hw hmass hC0 henergy halphaTheta hfactorActual
      (by
        rw [hPcanonical]
        simpa [fiveNodeAffineSecondKind, mul_comm] using hsecondP)
      (by
        rw [hQcanonical]
        simpa [fiveNodeAffineSecondKind, mul_comm] using hsecondQ)
  have hHPne : fiveNodeAffinePrecedingNorm alpha theta b c ≠ 0 := by
    dsimp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
    exact mul_ne_zero
      (pow_ne_zero 4 (sub_ne_zero.mpr (ne_of_gt halphaTheta)))
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQne : fiveNodeAffinePrecedingNorm alpha theta B f ≠ 0 := by
    dsimp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
    exact mul_ne_zero
      (pow_ne_zero 4 (sub_ne_zero.mpr (ne_of_gt halphaTheta)))
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  have hkQdeg :
      (threeStepNormalizedPartnerReproducingKernel
        lam w C0 (eta k)).natDegree ≤ 2 := by
    dsimp [threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two
        lam (threeStepUnnormalizedNextWeight lam w) (eta k))
  have hkernel := fiveNode_affineExternalResponse_eq_kernelQuotient
    (rho := alpha) (sigma := theta) (theta := theta) (alpha := alpha)
    (h := eta k) (C0 := C0) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f)
    hDmonic hHPne hHQne
    (threeStepReproducingKernelPolynomial_natDegree_le_two
      lam w (eta k))
    hkQdeg (by ring)
    (by simpa [hPchart, hQchart] using hfactorActual)
    (by simpa only [hPchart] using hCDP)
    (by simpa only [hQchart] using hCDQ)
  refine ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
    hPchart, hQchart, ?_⟩
  unfold fiveNodeExternalCompletionResponse
  rw [hPchart, hQchart]
  exact hkernel

/-- Every neutral external node on the lower pivot side of the missing root
has a strictly negative first-order coefficient in the adapted `q` return. -/
theorem fiveNode_positive_recoveredFixedPair_lower_transverseExternalCoefficient_neg
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {eta : κ → ℝ} (k : κ)
    {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0) (hthetaAlpha : theta < alpha)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hpivotSide : eta k < alpha) :
    fiveNodeTransverseExternalCoefficient theta alpha
      (fiveNodeExternalCompletionResponse lam eta w C0 theta k) < 0 := by
  obtain ⟨hPcanonical, _, hQcanonical, _, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hneutralActual :
      (threeStepWeightPolynomial lam w).eval (eta k) *
          (threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0 := by
    rw [hPcanonical, hQcanonical]
    exact hneutral
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hPchart, hQchart, hresponse⟩ :=
    fiveNode_positive_recoveredFixedPair_lower_externalResponse_chart
      hlam k hw hmass hP hQ hC0 hthetaAlpha hfactor hrec
  rw [hresponse]
  apply fiveNodeTransverseExternalCoefficient_neg_lower hthetaAlpha
    hb hc hc1 hB hf hf1 hC0 hpivotSide
  rw [← hPchart, ← hQchart]
  exact hneutralActual

/-- Reflected upper-pivot-side sign. -/
theorem fiveNode_positive_recoveredFixedPair_upper_transverseExternalCoefficient_neg
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {eta : κ → ℝ} (k : κ)
    {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0) (halphaTheta : alpha < theta)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hpivotSide : alpha < eta k) :
    fiveNodeTransverseExternalCoefficient theta alpha
      (fiveNodeExternalCompletionResponse lam eta w C0 theta k) < 0 := by
  obtain ⟨hPcanonical, _, hQcanonical, _, _, _, _⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hneutralActual :
      (threeStepWeightPolynomial lam w).eval (eta k) *
          (threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0 := by
    rw [hPcanonical, hQcanonical]
    exact hneutral
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hPchart, hQchart, hresponse⟩ :=
    fiveNode_positive_recoveredFixedPair_upper_externalResponse_chart
      hlam k hw hmass hP hQ hC0 halphaTheta hfactor hrec
  rw [hresponse]
  apply fiveNodeTransverseExternalCoefficient_neg_upper halphaTheta
    hb hc hc1 hB hf hf1 hC0 hpivotSide
  rw [← hPchart, ← hQchart]
  exact hneutralActual

end

end ProofProject
