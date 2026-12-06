module

public import ProofProject.FiveNodeSupportUvarov

@[expose] public section


namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem fiveNodeActualExternalReturnedNormalCoefficient_eq_response_of_coreKernel
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 theta : ℝ} (k : κ)
    (hlam : Function.Injective lam) (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w = C0)
    (hgap : ∀ i, theta ≠ lam i)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hrecovery : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i))
    (hpKernel :
      fiveNodeActualExternalReturnedCorePolynomialVariation lam eta w C0 k =
        C (-4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
          threeStepReproducingKernelPolynomial lam w (eta k))
    {response : ℝ[X]}
    (hkernelResponse :
      C (4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        ((((X - C theta) *
          ((threeStepWeightPolynomial lam w) *
              threeStepNormalizedPartnerReproducingKernel
                lam w C0 (eta k) -
            (threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)) *
              threeStepReproducingKernelPolynomial lam w (eta k))) /ₘ
          Lagrange.nodal Finset.univ lam)) = response) :
    fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k =
      fiveNodeMomentCurvature lam w theta *
          (Lagrange.nodal Finset.univ lam).eval theta / C0 *
        response.eval theta := by
  let raw := threeStepUnnormalizedNextWeight lam w
  let P := threeStepWeightPolynomial lam w
  let Q := threeStepWeightPolynomial lam raw
  let p := fiveNodeActualExternalReturnedCorePolynomialVariation
    lam eta w C0 k
  let kP := threeStepReproducingKernelPolynomial lam w (eta k)
  let kQ := threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k)
  let q : ℝ[X] := C (4 * P.eval (eta k)) * kQ
  have hqdeg : q.natDegree ≤ 2 := by
    dsimp [q, kQ, threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_C_mul_le _ _).trans
        (threeStepReproducingKernelPolynomial_natDegree_le_two
          lam raw (eta k)))
  have hpMoment (j : Fin 3) :
      ∑ i : Fin 5, w i * p.eval (lam i) * lam i ^ (j : ℕ) =
        -4 * P.eval (eta k) * (eta k) ^ (j : ℕ) := by
    have hk := threeStepReproducingKernelPolynomial_moment
      lam w (eta k) hdetP j
    rw [show p = C (-4 * P.eval (eta k)) * kP by
      simpa [p, P, kP] using hpKernel]
    simp only [eval_mul, eval_C]
    calc
      (∑ x : Fin 5, w x *
          (-4 * P.eval (eta k) * kP.eval (lam x)) * lam x ^ (j : ℕ)) =
          (-4 * P.eval (eta k)) *
            ∑ x : Fin 5, w x * kP.eval (lam x) * lam x ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [show (∑ x : Fin 5, w x * kP.eval (lam x) *
            lam x ^ (j : ℕ)) = (eta k) ^ (j : ℕ) by
          simpa [finitePolynomialMoment, kP] using hk]
  have hqMoment (j : Fin 3) :
      ∑ i : Fin 5, (raw i / C0) * q.eval (lam i) * lam i ^ (j : ℕ) =
        4 * P.eval (eta k) * (eta k) ^ (j : ℕ) := by
    have hk := threeStepNormalizedPartnerKernel_moment
      (lam := lam) (w := w) (C0 := C0) (h := eta k) hC0 hdetQ j
    dsimp [q]
    simp only [eval_mul, eval_C]
    calc
      (∑ x : Fin 5, raw x / C0 *
          (4 * P.eval (eta k) * kQ.eval (lam x)) * lam x ^ (j : ℕ)) =
          (4 * P.eval (eta k)) *
            ∑ x : Fin 5, raw x / C0 * kQ.eval (lam x) *
              lam x ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [show (∑ x : Fin 5, raw x / C0 * kQ.eval (lam x) *
            lam x ^ (j : ℕ)) = (eta k) ^ (j : ℕ) by
          simpa [finitePolynomialMoment, threeStepNormalizedPartnerWeight,
            raw, kQ] using hk]
  have hrawRelation (i : Fin 5) :
      raw i / C0 = fiveNodeNodalWeight lam i * (lam i - theta) *
        P.eval (lam i) := by
    have hp := hproduct i
    change
      (w i * P.eval (lam i) ^ 2) / C0 =
        fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)
    rw [hrecovery i]
    field_simp [hC0]
    have hp' : P.eval (lam i) * Q.eval (lam i) = C0 := by
      simpa [P, Q, raw] using hp
    rw [← hp']
    ring
  have hmoment : ∀ j : Fin 3,
      ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * (lam i - theta) *
          (P * q + Q * p).eval (lam i) * lam i ^ (j : ℕ) = 0 := by
    intro j
    have hsplit :
        (∑ i : Fin 5,
          fiveNodeNodalWeight lam i * (lam i - theta) *
            (P * q + Q * p).eval (lam i) * lam i ^ (j : ℕ)) =
          (∑ i : Fin 5, (raw i / C0) * q.eval (lam i) *
            lam i ^ (j : ℕ)) +
          ∑ i : Fin 5, w i * p.eval (lam i) * lam i ^ (j : ℕ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hrawRelation i, hrecovery i]
      simp only [Polynomial.eval_add, Polynomial.eval_mul]
      ring
    rw [hsplit, hqMoment j, hpMoment j]
    ring
  let S := P * kQ - Q * kP
  let G := (X - C theta) * S
  have hkPdeg : kP.natDegree ≤ 2 :=
    threeStepReproducingKernelPolynomial_natDegree_le_two lam w (eta k)
  have hkQdeg : kQ.natDegree ≤ 2 := by
    dsimp [kQ, threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two lam raw (eta k))
  have hPdeg : P.natDegree ≤ 3 :=
    (threeStepWeightPolynomial_isMonicOfDegree lam w).natDegree_eq.le
  have hQdeg : Q.natDegree ≤ 3 :=
    (threeStepWeightPolynomial_isMonicOfDegree lam raw).natDegree_eq.le
  have hSdeg : S.natDegree ≤ 5 := by
    dsimp [S]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add hPdeg hkQdeg |>.trans (by omega))
    · exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add hQdeg hkPdeg |>.trans (by omega))
  have hGdeg : G.natDegree ≤ 6 := by
    dsimp [G]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (by rw [Polynomial.natDegree_X_sub_C]) hSdeg |>.trans (by omega))
  have hD : (Lagrange.nodal Finset.univ lam).IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [Lagrange.natDegree_nodal]
  have hF : P * q + Q * p = C (4 * P.eval (eta k)) * S := by
    rw [show p = C (-4 * P.eval (eta k)) * kP by
      simpa [p, P, kP] using hpKernel]
    simp only [q, C_mul]
    dsimp [S]
    norm_num
    ring
  have hquot :
      (((X - C theta) * (P * q + Q * p)) /ₘ
          Lagrange.nodal Finset.univ lam) = response := by
    rw [hF]
    have hnum : (X - C theta) * (C (4 * P.eval (eta k)) * S) =
        C (4 * P.eval (eta k)) * G := by
      dsimp [G]
      ring
    rw [hnum, fiveNode_divByMonic_quintic_C_mul
      (4 * P.eval (eta k)) hD hGdeg]
    simpa [P, Q, kP, kQ, S, G] using hkernelResponse
  exact fiveNodeActualExternalReturnedNormalCoefficient_eq_response
    (lam := lam) (w := w) (eta := eta) (C0 := C0) (theta := theta)
    k hlam hC0 henergy hgap hproduct hrecovery hqdeg
    (by simpa [P, Q, p] using hmoment)
    (by simpa [P, Q, p] using hquot)

/-- Fully actual version: the support-aware Uvarov calculation supplies the
returned-core kernel identity, so only the checked affine kernel quotient is
needed from the Jacobi chart. -/
theorem fiveNodeActualExternalReturnedNormalCoefficient_eq_response_of_kernelQuotient
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 theta : ℝ} (k : κ)
    (hlam : Function.Injective lam) (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w = C0)
    (hgap : ∀ i, theta ≠ lam i)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hrecovery : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i))
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0)
    {response : ℝ[X]}
    (hkernelResponse :
      C (4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        ((((X - C theta) *
          ((threeStepWeightPolynomial lam w) *
              threeStepNormalizedPartnerReproducingKernel
                lam w C0 (eta k) -
            (threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)) *
              threeStepReproducingKernelPolynomial lam w (eta k))) /ₘ
          Lagrange.nodal Finset.univ lam)) = response) :
    fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k =
      fiveNodeMomentCurvature lam w theta *
          (Lagrange.nodal Finset.univ lam).eval theta / C0 *
        response.eval theta := by
  apply fiveNodeActualExternalReturnedNormalCoefficient_eq_response_of_coreKernel
    (lam := lam) (w := w) (eta := eta) (C0 := C0) (theta := theta)
    k hlam hC0 hdetP hdetQ henergy hgap hproduct hrecovery
  · exact fiveNodeActualExternalReturnedCorePolynomialVariation_eq_kernel
      (lam := lam) (w := w) (eta := eta) (C0 := C0) k
        hC0 hdetP hdetQ hproduct hneutral
  · exact hkernelResponse

end

end ProofProject
