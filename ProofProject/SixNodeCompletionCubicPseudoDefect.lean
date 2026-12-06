module

public import ProofProject.SixNodeCompletionLinearPseudoDefect
public import ProofProject.CompactLipschitz

@[expose] public section


/-!
# Cubic-coordinate control of the six-node completion pseudo-defect

The ordered completion retraction is only a pseudo-orbit of the exact
two-block six-node return.  The ambient pseudo-defect is pointwise controlled
by the exterior mass.  This file transfers that estimate to each coefficient
of the canonical cubic on one determinant-safe compact set.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

@[simp]
theorem sixNodeCanonicalCubic_coeff_fin_three
    (lam w : Fin 6 → ℝ) (j : Fin 3) :
    (sixNodeCanonicalCubic lam w).coeff (j : ℕ) =
      generalMonicCoefficients 3 lam w j := by
  fin_cases j <;> simp [sixNodeCanonicalCubic]

/-- Every coefficient of the six-node canonical cubic has one Lipschitz
constant on a determinant-safe regular compact. -/
theorem exists_real_lipschitz_bound_sixNodeCanonicalCubic_coeff_regularCompact
    (lam : Fin 6 → ℝ) {delta energy : ℝ} (hdelta : 0 < delta) (j : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightRegularCompact lam delta energy,
        ∀ v ∈ threeStepWeightRegularCompact lam delta energy,
          dist ((sixNodeCanonicalCubic lam w).coeff j)
              ((sixNodeCanonicalCubic lam v).coeff j) ≤ L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightRegularCompact lam hdelta)
  intro w hw
  exact (contDiffAt_sixNodeCanonicalCubic_coeff
    (threeStepWeightRegularCompact_det_ne hdelta hw) j).of_le (by simp)

namespace SixNodePseudoOrbitFactorSequenceData

/-- The phase-zero cubic at the next retracted block and the phase-two cubic
of the current exact return differ coefficientwise by at most the current
ambient exterior mass.  This isolates the pseudo-orbit part of the retained
cubic-coordinate increment from the exact-return drift. -/
theorem exists_eventually_phaseCubicCoefficientTransportError_le_completionOutsideMass
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |(factorData.block (n + 1)).phase0.cubic.coeff j -
          (factorData.block n).phase2.cubic.coeff j| ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  obtain ⟨delta, energy, hdelta, henergy, hregular⟩ :=
    completion.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hregularShift : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu delta energy ∧
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat N).eventually hregular
    simpa only [w, mu, Function.comp_def, Nat.add_comm] using h
  have hregNext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat 1).eventually
      (hregularShift.mono fun _ hn ↦ hn.1.1)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hregReturn : ∀ᶠ n in atTop,
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightRegularCompact mu delta energy :=
    hregularShift.mono fun _ hn ↦ hn.2.1
  obtain ⟨LP, hLP, hcubicLip⟩ :=
    exists_real_lipschitz_bound_sixNodeCanonicalCubic_coeff_regularCompact
      mu hdelta j
  obtain ⟨Kdefect, hKdefect, hdefect⟩ :=
    completion.exists_eventually_sixNode_ordered_retraction_pseudodefect_le_outsideMass
      hlam hblock hcard
  have hdefectShift : ∀ᶠ n in atTop,
      dist (w (n + 1)) (threeStepWeightReturn mu (w n)) ≤
        Kdefect * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
    have h := (tendsto_add_atTop_nat N).eventually hdefect
    simpa only [w, mu, Function.comp_def, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using h
  let C := LP * Kdefect
  have hC : 0 ≤ C := mul_nonneg hLP hKdefect
  refine ⟨C, hC, ?_⟩
  filter_upwards [hregNext, hregReturn, hdefectShift] with n hn hr hd
  have hLip := hcubicLip (w (n + 1)) hn
    (threeStepWeightReturn mu (w n)) hr
  have hbound :
      dist ((sixNodeCanonicalCubic mu (w (n + 1))).coeff j)
          ((sixNodeCanonicalCubic mu
            (threeStepWeightReturn mu (w n))).coeff j) ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
    calc
      _ ≤ LP * dist (w (n + 1)) (threeStepWeightReturn mu (w n)) := hLip
      _ ≤ LP * (Kdefect * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) :=
        mul_le_mul_of_nonneg_left hd hLP
      _ = C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
        dsimp only [C]
        ring
  rw [(factorData.block (n + 1)).phase0_canonical.cubic_eq,
    (factorData.block n).phase2_canonical.cubic_eq]
  simpa only [w, mu, sixNodeCanonicalWeightOrbit, threeStepWeightReturn,
    Real.dist_eq] using hbound

/-- Vector form of the preceding estimate for all three non-leading cubic
coefficients at once.  This is the passive coordinate used by the regular
signed two-face cubic state chart. -/
theorem exists_eventually_phaseCubicCoefficientVectorTransportError_le_completionOutsideMass
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ‖(fun j : Fin 3 ↦
            (factorData.block (n + 1)).phase0.cubic.coeff (j : ℕ)) -
          (fun j : Fin 3 ↦
            (factorData.block n).phase2.cubic.coeff (j : ℕ))‖ ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  obtain ⟨delta, energy, hdelta, henergy, hregular⟩ :=
    completion.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hregularShift : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu delta energy ∧
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat N).eventually hregular
    simpa only [w, mu, Function.comp_def, Nat.add_comm] using h
  have hregNext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat 1).eventually
      (hregularShift.mono fun _ hn ↦ hn.1.1)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hregReturn : ∀ᶠ n in atTop,
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightRegularCompact mu delta energy :=
    hregularShift.mono fun _ hn ↦ hn.2.1
  obtain ⟨LP, hLP, hcubicLip⟩ :=
    exists_real_lipschitz_bound_generalMonicCoefficients_three_regularCompact
      mu hdelta (energy := energy)
  obtain ⟨Kdefect, hKdefect, hdefect⟩ :=
    completion.exists_eventually_sixNode_ordered_retraction_pseudodefect_le_outsideMass
      hlam hblock hcard
  have hdefectShift : ∀ᶠ n in atTop,
      dist (w (n + 1)) (threeStepWeightReturn mu (w n)) ≤
        Kdefect * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
    have h := (tendsto_add_atTop_nat N).eventually hdefect
    simpa only [w, mu, Function.comp_def, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using h
  let C := LP * Kdefect
  have hC : 0 ≤ C := mul_nonneg hLP hKdefect
  refine ⟨C, hC, ?_⟩
  filter_upwards [hregNext, hregReturn, hdefectShift] with n hn hr hd
  have hLip := hcubicLip (w (n + 1)) hn
    (threeStepWeightReturn mu (w n)) hr
  have hbound :
      ‖generalMonicCoefficients 3 mu (w (n + 1)) -
          generalMonicCoefficients 3 mu
            (threeStepWeightReturn mu (w n))‖ ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
    calc
      _ = dist (generalMonicCoefficients 3 mu (w (n + 1)))
          (generalMonicCoefficients 3 mu
            (threeStepWeightReturn mu (w n))) := by rw [dist_eq_norm]
      _ ≤ LP * dist (w (n + 1)) (threeStepWeightReturn mu (w n)) := hLip
      _ ≤ LP * (Kdefect * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) :=
        mul_le_mul_of_nonneg_left hd hLP
      _ = C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
        dsimp only [C]
        ring
  rw [(factorData.block (n + 1)).phase0_canonical.cubic_eq,
    (factorData.block n).phase2_canonical.cubic_eq]
  simpa only [sixNodeCanonicalCubic_coeff_fin_three, w, mu,
    sixNodeCanonicalWeightOrbit, threeStepWeightReturn] using hbound

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
