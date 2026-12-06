module

public import ProofProject.SpectralParametricTangentCarrier

@[expose] public section


/-!
# The Schur kernel on the punctured chart

This file supplies the exact algebraic half of the regular-locus
identification. For nonzero inverse distance, the full one-direction Gram
kernel is exactly the analytic kernel extension constructed at the zero
slice. No limiting argument is used here.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

set_option maxHeartbeats 3000000

private theorem spectral_reproducingKernelQuadratic_scaled
    {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (b : Fin r → ℝ)
    (epsilon : ℝ) :
    (fun j ↦ epsilon ^ r * b j) ⬝ᵥ
        G⁻¹.mulVec (fun j ↦ epsilon ^ r * b j) =
      epsilon ^ (2 * r) * (b ⬝ᵥ G⁻¹.mulVec b) := by
  have hmulVec :
      G⁻¹.mulVec (fun j ↦ epsilon ^ r * b j) =
        fun i ↦ epsilon ^ r * G⁻¹.mulVec b i := by
    funext i
    unfold Matrix.mulVec dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  rw [hmulVec]
  unfold dotProduct
  rw [Finset.mul_sum]
  have hpow : epsilon ^ (2 * r) = epsilon ^ r * epsilon ^ r := by
    rw [two_mul, pow_add]
  rw [hpow]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

private theorem spectral_reproducingKernelOrthogonalLast_scaled
    {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (b v : Fin r → ℝ)
    (phi epsilon : ℝ) :
    reproducingKernelOrthogonalLast G
        (fun j ↦ epsilon ^ r * b j) v (epsilon ^ r * phi) =
      epsilon ^ r * reproducingKernelOrthogonalLast G b v phi := by
  have hmulVec :
      G⁻¹.mulVec (fun j ↦ epsilon ^ r * b j) =
        fun i ↦ epsilon ^ r * G⁻¹.mulVec b i := by
    funext i
    unfold Matrix.mulVec dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hprojection :
      v ⬝ᵥ (fun i ↦ epsilon ^ r * G⁻¹.mulVec b i) =
        epsilon ^ r * (v ⬝ᵥ G⁻¹.mulVec b) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  unfold reproducingKernelOrthogonalLast reproducingKernelLastProjection
  rw [hmulVec, hprojection]
  ring

private theorem spectral_reproducingKernelOrthogonalLastRight_scaled
    {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (b v : Fin r → ℝ)
    (phi epsilon : ℝ) :
    reproducingKernelOrthogonalLastRight G
        (fun j ↦ epsilon ^ r * b j) v (epsilon ^ r * phi) =
      epsilon ^ r * reproducingKernelOrthogonalLastRight G b v phi := by
  have hprojection :
      (fun i ↦ epsilon ^ r * b i) ⬝ᵥ G⁻¹.mulVec v =
        epsilon ^ r * (b ⬝ᵥ G⁻¹.mulVec v) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  unfold reproducingKernelOrthogonalLastRight
    reproducingKernelLastProjectionRight
  rw [hprojection]
  ring

/-- Exact `epsilon^(2*r-1)` factor of the `P` Schur scalar. -/
theorem spectralParametricKernelSchurScalarP_eq_pow_mul_denominator
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) :
    reproducingKernelSchurScalar
      (spectralParametricBoundedKernelGramP source qae)
      (fun j ↦ qae.2 ^ r *
        spectralParametricScaledKernelCrossP source qae j)
      (qae.2 ^ (2 * r) *
          spectralParametricScaledKernelLastP source qae +
        qae.2 ^ (2 * r - 1) *
          spectralParametricScaledFarPhaseWeightP source qae) =
      qae.2 ^ (2 * r - 1) *
        spectralParametricScaledKernelSchurDenominatorP source qae := by
  rw [reproducingKernelSchurScalar]
  rw [spectral_reproducingKernelQuadratic_scaled]
  unfold spectralParametricScaledKernelSchurDenominatorP
    spectralParametricScaledKernelSchurResidualP
    reproducingKernelSchurScalar
  have hpow : qae.2 ^ (2 * r) =
      qae.2 ^ (2 * r - 1) * qae.2 := by
    rw [← pow_succ]
    congr 1
    have hr := source.restart_ge_four
    omega
  rw [hpow]
  ring

/-- Exact `epsilon` factor of the `Q` Schur scalar. -/
theorem spectralParametricKernelSchurScalarQ_eq_mul_denominator
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) :
    reproducingKernelSchurScalar
      (spectralParametricBoundedKernelGramQ source qae)
      (fun j ↦ qae.2 ^ r *
        spectralParametricScaledKernelCrossQ source qae j)
      (qae.2 ^ (2 * r) *
          spectralParametricScaledKernelLastQ source qae +
        qae.2 * spectralParametricScaledFarPhaseWeightQ source qae) =
      qae.2 *
        spectralParametricScaledKernelSchurDenominatorQ source qae := by
  rw [reproducingKernelSchurScalar]
  rw [spectral_reproducingKernelQuadratic_scaled]
  unfold spectralParametricScaledKernelSchurDenominatorQ
    spectralParametricScaledKernelSchurResidualQ
    reproducingKernelSchurScalar
  have hpow : qae.2 ^ (2 * r) =
      qae.2 ^ (2 * r - 1) * qae.2 := by
    rw [← pow_succ]
    congr 1
    have hr := source.restart_ge_four
    omega
  rw [hpow]
  ring

/-- The regularized `P` complement is `epsilon` times its analytic quotient. -/
theorem spectralParametricKernelComplementP_eq_mul_scaled
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ)
    (hepsilon : qae.2 ≠ 0)
    (hden : spectralParametricScaledKernelSchurDenominatorP
      source qae ≠ 0) :
    reproducingKernelOrthogonalLast
        (spectralParametricBoundedKernelGramP source qae)
        (fun j ↦ qae.2 ^ r *
          spectralParametricScaledKernelCrossP source qae j)
        (spectralParametricOldKernelEvaluation source qae t)
        (qae.2 ^ r *
          spectralParametricScaledLastKernelBasis source qae t) *
      reproducingKernelOrthogonalLastRight
        (spectralParametricBoundedKernelGramP source qae)
        (fun j ↦ qae.2 ^ r *
          spectralParametricScaledKernelCrossP source qae j)
        (spectralParametricOldKernelEvaluation source qae g)
        (qae.2 ^ r *
          spectralParametricScaledLastKernelBasis source qae g) /
      reproducingKernelSchurScalar
        (spectralParametricBoundedKernelGramP source qae)
        (fun j ↦ qae.2 ^ r *
          spectralParametricScaledKernelCrossP source qae j)
        (qae.2 ^ (2 * r) *
            spectralParametricScaledKernelLastP source qae +
          qae.2 ^ (2 * r - 1) *
            spectralParametricScaledFarPhaseWeightP source qae) =
      qae.2 * spectralParametricScaledKernelComplementP
        source qae t g := by
  rw [spectral_reproducingKernelOrthogonalLast_scaled,
    spectral_reproducingKernelOrthogonalLastRight_scaled,
    spectralParametricKernelSchurScalarP_eq_pow_mul_denominator]
  unfold spectralParametricScaledKernelComplementP
    spectralParametricScaledKernelOrthogonalP
    spectralParametricScaledKernelOrthogonalRightP
  have hpow : qae.2 ^ r * qae.2 ^ r =
      qae.2 ^ (2 * r - 1) * qae.2 := by
    rw [← pow_add, ← pow_succ]
    congr 1
    have hr := source.restart_ge_four
    omega
  have hpowTwo : (qae.2 ^ r) ^ 2 =
      qae.2 ^ (2 * r - 1) * qae.2 := by
    rw [pow_two, hpow]
  field_simp [hepsilon, hden]
  rw [hpowTwo]
  ring

/-- The regularized `Q` complement has the exact order `epsilon^(2*r-1)`. -/
theorem spectralParametricKernelComplementQ_eq_pow_mul_scaled
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ)
    (hepsilon : qae.2 ≠ 0)
    (hden : spectralParametricScaledKernelSchurDenominatorQ
      source qae ≠ 0) :
    reproducingKernelOrthogonalLast
        (spectralParametricBoundedKernelGramQ source qae)
        (fun j ↦ qae.2 ^ r *
          spectralParametricScaledKernelCrossQ source qae j)
        (spectralParametricOldKernelEvaluation source qae t)
        (qae.2 ^ r *
          spectralParametricScaledLastKernelBasis source qae t) *
      reproducingKernelOrthogonalLastRight
        (spectralParametricBoundedKernelGramQ source qae)
        (fun j ↦ qae.2 ^ r *
          spectralParametricScaledKernelCrossQ source qae j)
        (spectralParametricOldKernelEvaluation source qae g)
        (qae.2 ^ r *
          spectralParametricScaledLastKernelBasis source qae g) /
      reproducingKernelSchurScalar
        (spectralParametricBoundedKernelGramQ source qae)
        (fun j ↦ qae.2 ^ r *
          spectralParametricScaledKernelCrossQ source qae j)
        (qae.2 ^ (2 * r) *
            spectralParametricScaledKernelLastQ source qae +
          qae.2 * spectralParametricScaledFarPhaseWeightQ source qae) =
      qae.2 ^ (2 * r - 1) *
        spectralParametricScaledKernelComplementQ source qae t g := by
  rw [spectral_reproducingKernelOrthogonalLast_scaled,
    spectral_reproducingKernelOrthogonalLastRight_scaled,
    spectralParametricKernelSchurScalarQ_eq_mul_denominator]
  unfold spectralParametricScaledKernelComplementQ
    spectralParametricScaledKernelOrthogonalQ
    spectralParametricScaledKernelOrthogonalRightQ
  have hpow : qae.2 ^ r * qae.2 ^ r =
      qae.2 ^ (2 * r - 1) * qae.2 := by
    rw [← pow_add, ← pow_succ]
    congr 1
    have hr := source.restart_ge_four
    omega
  have hpowTwo : (qae.2 ^ r) ^ 2 =
      qae.2 ^ (2 * r - 1) * qae.2 := by
    rw [pow_two, hpow]
  field_simp [hepsilon, hden]
  rw [hpowTwo]
  ring

/-- On the regular locus, the full `P` block kernel is its analytic extension. -/
theorem spectralParametricKernelBlockValueP_eq_extension
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ)
    (hepsilon : qae.2 ≠ 0)
    (hG : (spectralParametricBoundedKernelGramP source qae).det ≠ 0)
    (hden : spectralParametricScaledKernelSchurDenominatorP
      source qae ≠ 0) :
    reproducingKernelBlockValue
        (spectralParametricBoundedKernelGramP source qae)
        (fun j ↦ qae.2 ^ r *
          spectralParametricScaledKernelCrossP source qae j)
        (qae.2 ^ (2 * r) *
            spectralParametricScaledKernelLastP source qae +
          qae.2 ^ (2 * r - 1) *
            spectralParametricScaledFarPhaseWeightP source qae)
        (spectralParametricOldKernelEvaluation source qae t)
        (spectralParametricOldKernelEvaluation source qae g)
        (qae.2 ^ r *
          spectralParametricScaledLastKernelBasis source qae t)
        (qae.2 ^ r *
          spectralParametricScaledLastKernelBasis source qae g) =
      spectralParametricKernelExtensionP source qae t g := by
  have hsigma : reproducingKernelSchurScalar
      (spectralParametricBoundedKernelGramP source qae)
      (fun j ↦ qae.2 ^ r *
        spectralParametricScaledKernelCrossP source qae j)
      (qae.2 ^ (2 * r) *
          spectralParametricScaledKernelLastP source qae +
        qae.2 ^ (2 * r - 1) *
          spectralParametricScaledFarPhaseWeightP source qae) ≠ 0 := by
    rw [spectralParametricKernelSchurScalarP_eq_pow_mul_denominator]
    exact mul_ne_zero (pow_ne_zero _ hepsilon) hden
  rw [reproducingKernelBlockValue_eq_old_add_rankOne
    _ _ _ _ _ _ _ hG hsigma]
  rw [spectralParametricKernelComplementP_eq_mul_scaled
    source qae t g hepsilon hden]
  rfl

/-- On the regular locus, the full `Q` block kernel is its analytic extension. -/
theorem spectralParametricKernelBlockValueQ_eq_extension
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ)
    (hepsilon : qae.2 ≠ 0)
    (hG : (spectralParametricBoundedKernelGramQ source qae).det ≠ 0)
    (hden : spectralParametricScaledKernelSchurDenominatorQ
      source qae ≠ 0) :
    reproducingKernelBlockValue
        (spectralParametricBoundedKernelGramQ source qae)
        (fun j ↦ qae.2 ^ r *
          spectralParametricScaledKernelCrossQ source qae j)
        (qae.2 ^ (2 * r) *
            spectralParametricScaledKernelLastQ source qae +
          qae.2 * spectralParametricScaledFarPhaseWeightQ source qae)
        (spectralParametricOldKernelEvaluation source qae t)
        (spectralParametricOldKernelEvaluation source qae g)
        (qae.2 ^ r *
          spectralParametricScaledLastKernelBasis source qae t)
        (qae.2 ^ r *
          spectralParametricScaledLastKernelBasis source qae g) =
      spectralParametricKernelExtensionQ source qae t g := by
  have hsigma : reproducingKernelSchurScalar
      (spectralParametricBoundedKernelGramQ source qae)
      (fun j ↦ qae.2 ^ r *
        spectralParametricScaledKernelCrossQ source qae j)
      (qae.2 ^ (2 * r) *
          spectralParametricScaledKernelLastQ source qae +
        qae.2 * spectralParametricScaledFarPhaseWeightQ source qae) ≠ 0 := by
    rw [spectralParametricKernelSchurScalarQ_eq_mul_denominator]
    exact mul_ne_zero hepsilon hden
  rw [reproducingKernelBlockValue_eq_old_add_rankOne
    _ _ _ _ _ _ _ hG hsigma]
  rw [spectralParametricKernelComplementQ_eq_pow_mul_scaled
    source qae t g hepsilon hden]
  rfl

end

end ProofProject
