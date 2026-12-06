module

public import ProofProject.SpectralParametricLiteralWeights

@[expose] public section


/-!
# Enlarged-core kernels on the punctured chart

The block data below are the inverse-Gram data of the actual `(r+3)`-node
core measure, expressed in the adapted basis. The exact block
identification and the generic Schur theorem show that these kernels
equal the analytic extensions wherever the chart is regular.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 3000000

def spectralParametricLiteralKernelGramP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :=
  spectralParametricBoundedKernelGram source
    (spectralParametricLiteralBoundedPhaseWeightP source)

def spectralParametricLiteralKernelGramQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :=
  spectralParametricBoundedKernelGram source
    (spectralParametricLiteralBoundedPhaseWeightQ source)

def spectralParametricLiteralKernelCrossP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (j : Fin r) : ℝ :=
  let root := spectralParametricCoreRoot source
    (qae.1.1, qae.2)
  let right := spectralParametricRightNewRoot source
    (qae.1.1, qae.2)
  ∑ i : Fin (r + 2),
    spectralParametricLiteralBoundedPhaseWeightP source i qae *
      spectralParametricOldKernelBasis source qae (root i) j *
      (root i / right) ^ r

def spectralParametricLiteralKernelCrossQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (j : Fin r) : ℝ :=
  let root := spectralParametricCoreRoot source
    (qae.1.1, qae.2)
  let right := spectralParametricRightNewRoot source
    (qae.1.1, qae.2)
  ∑ i : Fin (r + 2),
    spectralParametricLiteralBoundedPhaseWeightQ source i qae *
      spectralParametricOldKernelBasis source qae (root i) j *
      (root i / right) ^ r

def spectralParametricLiteralKernelLastP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let root := spectralParametricCoreRoot source
    (qae.1.1, qae.2)
  let right := spectralParametricRightNewRoot source
    (qae.1.1, qae.2)
  (∑ i : Fin (r + 2),
    spectralParametricLiteralBoundedPhaseWeightP source i qae *
      (root i / right) ^ (2 * r)) +
    spectralParametricFarPhaseWeightP source qae

def spectralParametricLiteralKernelLastQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let root := spectralParametricCoreRoot source
    (qae.1.1, qae.2)
  let right := spectralParametricRightNewRoot source
    (qae.1.1, qae.2)
  (∑ i : Fin (r + 2),
    spectralParametricLiteralBoundedPhaseWeightQ source i qae *
      (root i / right) ^ (2 * r)) +
    spectralParametricFarPhaseWeightQ source qae

/-- The regularized `P` blocks are the enlarged-core blocks. -/
theorem spectralParametricKernelBlockDataP_eq_literal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (hQdeg : (source.Q q).natDegree ≤ r)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hright : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j) :
    let qae : (ℝ × ℝ) × ℝ := ((q, a), epsilon)
    spectralParametricBoundedKernelGramP source qae =
        spectralParametricLiteralKernelGramP source qae ∧
      (fun j ↦ epsilon ^ r *
        spectralParametricScaledKernelCrossP source qae j) =
        spectralParametricLiteralKernelCrossP source qae ∧
      epsilon ^ (2 * r) *
          spectralParametricScaledKernelLastP source qae +
        epsilon ^ (2 * r - 1) *
          spectralParametricScaledFarPhaseWeightP source qae =
        spectralParametricLiteralKernelLastP source qae := by
  dsimp only
  let qae : (ℝ × ℝ) × ℝ := ((q, a), epsilon)
  let root := spectralParametricCoreRoot source (q, epsilon)
  let right := spectralParametricRightNewRoot source (q, epsilon)
  have hweight (i : Fin (r + 2)) :
      spectralParametricBoundedPhaseWeightP source i qae =
        spectralParametricLiteralBoundedPhaseWeightP source i qae :=
    spectralParametricBoundedPhaseWeightP_eq_literal
      source q a epsilon i hepsilon hrootInjective hright
  have hphi (i : Fin (r + 2)) :
      epsilon ^ r * spectralParametricScaledLastKernelBasis
          source qae (root i) = (root i / right) ^ r := by
    exact spectralParametricLastKernelBasis_eq_pow_div_right
      source q a epsilon (root i) hepsilon
  constructor
  · ext j k
    unfold spectralParametricBoundedKernelGramP
      spectralParametricLiteralKernelGramP
      spectralParametricBoundedKernelGram
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hweight i]
  constructor
  · funext j
    unfold spectralParametricScaledKernelCrossP
      spectralParametricScaledKernelCross
      spectralParametricLiteralKernelCrossP
    dsimp only [root, right, qae]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hweight i]
    calc
      epsilon ^ r *
          (spectralParametricLiteralBoundedPhaseWeightP source i qae *
            spectralParametricOldKernelBasis source qae (root i) j *
            spectralParametricScaledLastKernelBasis source qae
              (root i)) =
          spectralParametricLiteralBoundedPhaseWeightP source i qae *
            spectralParametricOldKernelBasis source qae (root i) j *
            (epsilon ^ r *
              spectralParametricScaledLastKernelBasis source qae
                (root i)) := by ring
      _ = _ := by rw [hphi i]
  · rw [← spectralParametricFarPhaseWeightP_eq_pow_mul_scaled
      source q a epsilon hepsilon hQdeg]
    unfold spectralParametricScaledKernelLastP
      spectralParametricScaledKernelLast
      spectralParametricLiteralKernelLastP
    dsimp only [root, right, qae]
    rw [Finset.mul_sum]
    apply congrArg (fun z : ℝ ↦ z +
      spectralParametricFarPhaseWeightP source qae)
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hweight i]
    have hpow : epsilon ^ (2 * r) = (epsilon ^ r) ^ 2 := by
      rw [pow_two, ← pow_add, two_mul]
    rw [hpow]
    calc
      (epsilon ^ r) ^ 2 *
          (spectralParametricLiteralBoundedPhaseWeightP source i qae *
            spectralParametricScaledLastKernelBasis source qae
              (root i) ^ 2) =
          spectralParametricLiteralBoundedPhaseWeightP source i qae *
            (epsilon ^ r *
              spectralParametricScaledLastKernelBasis source qae
                (root i)) ^ 2 := by ring
      _ = spectralParametricLiteralBoundedPhaseWeightP source i qae *
          ((root i / right) ^ r) ^ 2 := by rw [hphi i]
      _ = _ := by rw [← pow_mul]; ring

/-- Block identification in the `Q` phase. -/
theorem spectralParametricKernelBlockDataQ_eq_literal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (hPdeg : (source.P q).natDegree ≤ r)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hright : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j) :
    let qae : (ℝ × ℝ) × ℝ := ((q, a), epsilon)
    spectralParametricBoundedKernelGramQ source qae =
        spectralParametricLiteralKernelGramQ source qae ∧
      (fun j ↦ epsilon ^ r *
        spectralParametricScaledKernelCrossQ source qae j) =
        spectralParametricLiteralKernelCrossQ source qae ∧
      epsilon ^ (2 * r) *
          spectralParametricScaledKernelLastQ source qae +
        epsilon * spectralParametricScaledFarPhaseWeightQ source qae =
        spectralParametricLiteralKernelLastQ source qae := by
  dsimp only
  let qae : (ℝ × ℝ) × ℝ := ((q, a), epsilon)
  let root := spectralParametricCoreRoot source (q, epsilon)
  let right := spectralParametricRightNewRoot source (q, epsilon)
  have hweight (i : Fin (r + 2)) :
      spectralParametricBoundedPhaseWeightQ source i qae =
        spectralParametricLiteralBoundedPhaseWeightQ source i qae :=
    spectralParametricBoundedPhaseWeightQ_eq_literal
      source q a epsilon i hepsilon hrootInjective hright
  have hphi (i : Fin (r + 2)) :
      epsilon ^ r * spectralParametricScaledLastKernelBasis
          source qae (root i) = (root i / right) ^ r := by
    exact spectralParametricLastKernelBasis_eq_pow_div_right
      source q a epsilon (root i) hepsilon
  constructor
  · ext j k
    unfold spectralParametricBoundedKernelGramQ
      spectralParametricLiteralKernelGramQ
      spectralParametricBoundedKernelGram
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hweight i]
  constructor
  · funext j
    unfold spectralParametricScaledKernelCrossQ
      spectralParametricScaledKernelCross
      spectralParametricLiteralKernelCrossQ
    dsimp only [root, right, qae]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hweight i]
    calc
      epsilon ^ r *
          (spectralParametricLiteralBoundedPhaseWeightQ source i qae *
            spectralParametricOldKernelBasis source qae (root i) j *
            spectralParametricScaledLastKernelBasis source qae
              (root i)) =
          spectralParametricLiteralBoundedPhaseWeightQ source i qae *
            spectralParametricOldKernelBasis source qae (root i) j *
            (epsilon ^ r *
              spectralParametricScaledLastKernelBasis source qae
                (root i)) := by ring
      _ = _ := by rw [hphi i]
  · rw [← spectralParametricFarPhaseWeightQ_eq_mul_scaled
      source q a epsilon hepsilon hPdeg]
    unfold spectralParametricScaledKernelLastQ
      spectralParametricScaledKernelLast
      spectralParametricLiteralKernelLastQ
    dsimp only [root, right, qae]
    rw [Finset.mul_sum]
    apply congrArg (fun z : ℝ ↦ z +
      spectralParametricFarPhaseWeightQ source qae)
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hweight i]
    have hpow : epsilon ^ (2 * r) = (epsilon ^ r) ^ 2 := by
      rw [pow_two, ← pow_add, two_mul]
    rw [hpow]
    calc
      (epsilon ^ r) ^ 2 *
          (spectralParametricLiteralBoundedPhaseWeightQ source i qae *
            spectralParametricScaledLastKernelBasis source qae
              (root i) ^ 2) =
          spectralParametricLiteralBoundedPhaseWeightQ source i qae *
            (epsilon ^ r *
              spectralParametricScaledLastKernelBasis source qae
                (root i)) ^ 2 := by ring
      _ = spectralParametricLiteralBoundedPhaseWeightQ source i qae *
          ((root i / right) ^ r) ^ 2 := by rw [hphi i]
      _ = _ := by rw [← pow_mul]; ring

def spectralParametricLiteralKernelValueP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ) : ℝ :=
  let right := spectralParametricRightNewRoot source
    (qae.1.1, qae.2)
  reproducingKernelBlockValue
    (spectralParametricLiteralKernelGramP source qae)
    (spectralParametricLiteralKernelCrossP source qae)
    (spectralParametricLiteralKernelLastP source qae)
    (spectralParametricOldKernelEvaluation source qae t)
    (spectralParametricOldKernelEvaluation source qae g)
    ((t / right) ^ r) ((g / right) ^ r)

def spectralParametricLiteralKernelValueQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (t g : ℝ) : ℝ :=
  let right := spectralParametricRightNewRoot source
    (qae.1.1, qae.2)
  reproducingKernelBlockValue
    (spectralParametricLiteralKernelGramQ source qae)
    (spectralParametricLiteralKernelCrossQ source qae)
    (spectralParametricLiteralKernelLastQ source qae)
    (spectralParametricOldKernelEvaluation source qae t)
    (spectralParametricOldKernelEvaluation source qae g)
    ((t / right) ^ r) ((g / right) ^ r)

theorem spectralParametricLiteralKernelValueP_eq_extension
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t g : ℝ) (hepsilon : epsilon ≠ 0)
    (hQdeg : (source.Q q).natDegree ≤ r)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hright : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j)
    (hG : (spectralParametricBoundedKernelGramP source
      ((q, a), epsilon)).det ≠ 0)
    (hden : spectralParametricScaledKernelSchurDenominatorP source
      ((q, a), epsilon) ≠ 0) :
    spectralParametricLiteralKernelValueP source
        ((q, a), epsilon) t g =
      spectralParametricKernelExtensionP source
        ((q, a), epsilon) t g := by
  obtain ⟨hGram, hCross, hLast⟩ :=
    spectralParametricKernelBlockDataP_eq_literal
      source q a epsilon hepsilon hQdeg hrootInjective hright
  have hphiT := spectralParametricLastKernelBasis_eq_pow_div_right
    source q a epsilon t hepsilon
  have hphiG := spectralParametricLastKernelBasis_eq_pow_div_right
    source q a epsilon g hepsilon
  unfold spectralParametricLiteralKernelValueP
  dsimp only
  rw [← hGram, ← hCross, ← hLast, ← hphiT, ← hphiG]
  exact spectralParametricKernelBlockValueP_eq_extension
    source ((q, a), epsilon) t g hepsilon hG hden

theorem spectralParametricLiteralKernelValueQ_eq_extension
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t g : ℝ) (hepsilon : epsilon ≠ 0)
    (hPdeg : (source.P q).natDegree ≤ r)
    (hrootInjective : Function.Injective
      (spectralParametricCoreRoot source (q, epsilon)))
    (hright : ∀ j,
      spectralParametricRightNewRoot source (q, epsilon) ≠
        spectralParametricCoreRoot source (q, epsilon) j)
    (hG : (spectralParametricBoundedKernelGramQ source
      ((q, a), epsilon)).det ≠ 0)
    (hden : spectralParametricScaledKernelSchurDenominatorQ source
      ((q, a), epsilon) ≠ 0) :
    spectralParametricLiteralKernelValueQ source
        ((q, a), epsilon) t g =
      spectralParametricKernelExtensionQ source
        ((q, a), epsilon) t g := by
  obtain ⟨hGram, hCross, hLast⟩ :=
    spectralParametricKernelBlockDataQ_eq_literal
      source q a epsilon hepsilon hPdeg hrootInjective hright
  have hphiT := spectralParametricLastKernelBasis_eq_pow_div_right
    source q a epsilon t hepsilon
  have hphiG := spectralParametricLastKernelBasis_eq_pow_div_right
    source q a epsilon g hepsilon
  unfold spectralParametricLiteralKernelValueQ
  dsimp only
  rw [← hGram, ← hCross, ← hLast, ← hphiT, ← hphiG]
  exact spectralParametricKernelBlockValueQ_eq_extension
    source ((q, a), epsilon) t g hepsilon hG hden

end

end ProofProject
