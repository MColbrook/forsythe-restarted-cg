module

public import ProofProject.FiniteReproducingKernel

@[expose] public section


/-!
# Exact kernel form of the returned external jet

The moment equations in `FiveNodeExternalUvarovReturnJet` are converted here
to the polynomial kernel variation. The partner kernel is scaled
from the unnormalized next measure `w P^2 = C0 * mu_Q`; this exposes the
otherwise easy-to-miss factor `C0`.
-/

namespace ProofProject

noncomputable section

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reproducing kernel for the normalized partner measure
`mu_Q = (w P^2) / C0`. -/
def threeStepNormalizedPartnerReproducingKernel
    (lam w : ι → ℝ) (C0 h : ℝ) : ℝ[X] :=
  C C0 * threeStepReproducingKernelPolynomial lam
    (threeStepUnnormalizedNextWeight lam w) h

/-- Kernel variation as an exact polynomial identity. -/
theorem threeStepWeightPolynomialVariation_externalInsertion_eq_kernel
    {lam w : ι → ℝ} (h : ι)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepWeightPolynomialVariation lam w
        (threeStepExternalInsertionDirection w h) =
      C (-(threeStepWeightPolynomial lam w).eval (lam h)) *
        threeStepReproducingKernelPolynomial lam w (lam h) := by
  apply threeStepWeightPolynomialVariation_eq_smul_reproducingKernel
    lam w (threeStepExternalInsertionDirection w h) (lam h)
      (-(threeStepWeightPolynomial lam w).eval (lam h)) hdetP
  intro j
  simpa using
    threeStepWeightPolynomialVariation_externalInsertion h hdetP j

/-- Kernel variation with the normalized partner kernel. -/
theorem threeStepWeightPolynomialVariation_next_externalInsertion_eq_kernel
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, i ≠ h →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam h) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    threeStepWeightPolynomialVariation lam
        (threeStepUnnormalizedNextWeight lam w)
        (threeStepUnnormalizedNextWeightVariation lam w
          (threeStepExternalInsertionDirection w h)) =
      C (3 * (threeStepWeightPolynomial lam w).eval (lam h)) *
        threeStepNormalizedPartnerReproducingKernel lam w C0 (lam h) := by
  have hraw := threeStepWeightPolynomialVariation_eq_smul_reproducingKernel
    lam (threeStepUnnormalizedNextWeight lam w)
      (threeStepUnnormalizedNextWeightVariation lam w
        (threeStepExternalInsertionDirection w h))
      (lam h) (3 * C0 * (threeStepWeightPolynomial lam w).eval (lam h))
      hdetQ (threeStepWeightPolynomialVariation_next_externalInsertion
        h hdetP hdetQ hwh hcore hneutral)
  rw [hraw]
  simp [threeStepNormalizedPartnerReproducingKernel]
  ring

/-- Kernel variation as an exact polynomial identity. -/
theorem threeStepWeightPolynomialVariation_returnedCore_externalInsertion_eq_kernel
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, i ≠ h →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam h) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    threeStepWeightPolynomialVariation lam w
        (threeStepExternalReturnedCoreDirection lam w
          (threeStepExternalInsertionDirection w h) C0) =
      C (-4 * (threeStepWeightPolynomial lam w).eval (lam h)) *
        threeStepReproducingKernelPolynomial lam w (lam h) := by
  apply threeStepWeightPolynomialVariation_eq_smul_reproducingKernel
    lam w
      (threeStepExternalReturnedCoreDirection lam w
        (threeStepExternalInsertionDirection w h) C0)
      (lam h) (-4 * (threeStepWeightPolynomial lam w).eval (lam h)) hdetP
  exact threeStepWeightPolynomialVariation_returnedCore_externalInsertion
    h hC0 hdetP hdetQ hwh hcore hneutral

/-- Kernel variation with the normalized partner kernel. -/
theorem threeStepWeightPolynomialVariation_returnedPartner_externalInsertion_eq_kernel
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, i ≠ h →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam h) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    threeStepWeightPolynomialVariation lam
        (threeStepUnnormalizedNextWeight lam w)
        (threeStepExternalReturnedPartnerDirection lam w
          (threeStepExternalInsertionDirection w h) C0) =
      C (4 * (threeStepWeightPolynomial lam w).eval (lam h)) *
        threeStepNormalizedPartnerReproducingKernel lam w C0 (lam h) := by
  have hraw := threeStepWeightPolynomialVariation_eq_smul_reproducingKernel
    lam (threeStepUnnormalizedNextWeight lam w)
      (threeStepExternalReturnedPartnerDirection lam w
        (threeStepExternalInsertionDirection w h) C0)
      (lam h) (4 * C0 * (threeStepWeightPolynomial lam w).eval (lam h))
      hdetQ
      (threeStepWeightPolynomialVariation_returnedPartner_externalInsertion
        h hC0 hdetP hdetQ hwh hcore hneutral)
  rw [hraw]
  simp [threeStepNormalizedPartnerReproducingKernel]
  ring

/-- The exact numerator supplied by the returned polynomial jet. -/
theorem threeStep_externalReturnedKernelCombination
    {lam w : ι → ℝ} (h : ι) {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hwh : w h = 0)
    (hcore : ∀ i, i ≠ h →
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (lam h) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam h) = -C0) :
    let P := threeStepWeightPolynomial lam w
    let Q := threeStepWeightPolynomial lam
      (threeStepUnnormalizedNextWeight lam w)
    let pOut := threeStepWeightPolynomialVariation lam w
      (threeStepExternalReturnedCoreDirection lam w
        (threeStepExternalInsertionDirection w h) C0)
    let qOut := threeStepWeightPolynomialVariation lam
      (threeStepUnnormalizedNextWeight lam w)
      (threeStepExternalReturnedPartnerDirection lam w
        (threeStepExternalInsertionDirection w h) C0)
    P * qOut + Q * pOut =
      C (4 * P.eval (lam h)) *
        (P * threeStepNormalizedPartnerReproducingKernel lam w C0 (lam h) -
          Q * threeStepReproducingKernelPolynomial lam w (lam h)) := by
  dsimp
  rw [threeStepWeightPolynomialVariation_returnedCore_externalInsertion_eq_kernel
      h hC0 hdetP hdetQ hwh hcore hneutral,
    threeStepWeightPolynomialVariation_returnedPartner_externalInsertion_eq_kernel
      h hC0 hdetP hdetQ hwh hcore hneutral]
  simp only [C_mul]
  norm_num
  ring

end

end ProofProject
