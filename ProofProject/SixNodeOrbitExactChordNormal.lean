module

public import ProofProject.SixNodeExactChordNormal
public import ProofProject.SixNodeOrbitNormalSequences

@[expose] public section


/-!
# The exact chord/normal identity on a six-node orbit

This transports `SixNodeExactChordNormal` to the canonical factor phases
chosen along an actual shifted orbit.  It is intentionally coordinatewise:
the endpoint coercivity proof can pair whichever spectral nodes surround a
given second-kind root.
-/

namespace ProofProject

noncomputable section

open Polynomial

namespace SixNodeOrbitNormalSequenceData

/-- A separated recovered quadratic has no zero at any of the six spectral
nodes.  This remains true arbitrarily close to an endpoint, because every
finite orbit root lies in the strict root rectangles. -/
theorem phaseZero_secondKind_eval_node_ne_zero
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {weight : ℕ → Fin 6 → ℝ} {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) (i : Fin 6) :
    (data.phase0 n).secondKind.eval (lam i) ≠ 0 := by
  have hfactor := monicQuadratic_eq_of_returnedRootPair
    (data.phase0 n).secondKind_monic (data.root0 n).1
  have hrho := (data.root0 n).2.1
  have hsigma := (data.root0 n).2.2
  rcases hrho with ⟨hrhoLower, hrhoUpper⟩
  rcases hsigma with ⟨hsigmaLower, hsigmaUpper⟩
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  rw [hfactor, eval_mul]
  simp only [eval_sub, eval_X, eval_C]
  fin_cases i
  · change (lam 0 - rho n) * (lam 0 - sigma n) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 1 - rho n) * (lam 1 - sigma n) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 2 - rho n) * (lam 2 - sigma n) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 3 - rho n) * (lam 3 - sigma n) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 4 - rho n) * (lam 4 - sigma n) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith
  · change (lam 5 - rho n) * (lam 5 - sigma n) ≠ 0
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith

/-- The two cubics and two energies in the phase-zero factor-normal step are
exactly those in the actual signed same-parity recurrence. -/
theorem phaseZero_signedTwoBlock_return
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) (i : Fin 6) :
    y (2 * shift + 2 * n + 2) i =
      ((data.phase0 n).cubic.eval (lam i) *
          (data.phase1 n).cubic.eval (lam i) /
        Real.sqrt ((data.phase0 n).energy * (data.phase1 n).energy)) *
        y (2 * shift + 2 * n) i := by
  have h0 := data.phase0_canonical n
  have h1 := data.phase1_canonical n
  have hrec := threeStep_two_block_recurrence
    (hblock (2 * shift + 2 * n))
    (hblock (2 * shift + 2 * n + 1)) i
  rw [h0.cubic_eq, h1.cubic_eq, h0.energy_eq, h1.energy_eq]
  simp only [sixNodeCanonicalCubic_eval,
    threeStepWeightEval_spectralWeight,
    threeStepWeightEnergy_spectralWeight]
  calc
    y (2 * shift + 2 * n + 2) i =
        (threeStepEval lam (y (2 * shift + 2 * n)) (lam i) *
            threeStepEval lam (y (2 * shift + 2 * n + 1)) (lam i)) *
          y (2 * shift + 2 * n) i /
            Real.sqrt
              (threeStepEnergy lam (y (2 * shift + 2 * n)) *
                threeStepEnergy lam (y (2 * shift + 2 * n + 1))) := by
      simpa [threeStepBlockProduct, Nat.add_assoc] using hrec
    _ = (threeStepEval lam (y (2 * shift + 2 * n)) (lam i) *
            threeStepEval lam (y (2 * shift + 2 * n + 1)) (lam i) /
          Real.sqrt
            (threeStepEnergy lam (y (2 * shift + 2 * n)) *
              threeStepEnergy lam (y (2 * shift + 2 * n + 1)))) *
        y (2 * shift + 2 * n) i := by ring

/-- Exact squared coordinate formula for the actual signed same-parity
chord.  The only denominator hypothesis is that the current recovered
quadratic does not vanish at the selected spectral node. -/
theorem phaseZero_signedChord_component_sq
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) (i : Fin 6)
    (hK : (data.phase0 n).secondKind.eval (lam i) ≠ 0) :
    (y (2 * shift + 2 * n + 2) i -
        y (2 * shift + 2 * n) i) ^ 2 =
      spectralWeight (y (2 * shift + 2 * n)) i /
          ((data.phase0 n).energy * (data.phase1 n).energy) *
        (((data.phase1 n).energy -
              Real.sqrt ((data.phase0 n).energy *
                (data.phase1 n).energy)) -
          (sixNodeFactorRemainder (data.phase0 n).secondKind
              (sixNodeNodalPolynomial lam * data.normal0 n)).eval (lam i) /
            (data.phase0 n).secondKind.eval (lam i)) ^ 2 := by
  have h0 := data.phase0_canonical n
  have h1 := data.phase1_canonical n
  have henergy0 : 0 < (data.phase0 n).energy := by
    rw [h0.energy_eq, threeStepWeightEnergy_spectralWeight]
    exact isThreeStepSpectralBlock_energy_pos
      (hblock (2 * shift + 2 * n))
  have henergy1 : 0 < (data.phase1 n).energy := by
    rw [h1.energy_eq, threeStepWeightEnergy_spectralWeight]
    exact isThreeStepSpectralBlock_energy_pos
      (hblock (2 * shift + 2 * n + 1))
  have h := (data.chain n).1.signedChord_component_sq
    henergy0 henergy1 i hK
      (data.phaseZero_signedTwoBlock_return hblock n i)
  simpa [spectralWeight] using h

/-- The preceding formula with its denominator fact discharged from the
strict six-node root geometry. -/
theorem phaseZero_signedChord_component_sq_strict
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) (i : Fin 6) :
    (y (2 * shift + 2 * n + 2) i -
        y (2 * shift + 2 * n) i) ^ 2 =
      spectralWeight (y (2 * shift + 2 * n)) i /
          ((data.phase0 n).energy * (data.phase1 n).energy) *
        (((data.phase1 n).energy -
              Real.sqrt ((data.phase0 n).energy *
                (data.phase1 n).energy)) -
          (sixNodeFactorRemainder (data.phase0 n).secondKind
              (sixNodeNodalPolynomial lam * data.normal0 n)).eval (lam i) /
            (data.phase0 n).secondKind.eval (lam i)) ^ 2 :=
  data.phaseZero_signedChord_component_sq hblock n i
    (data.phaseZero_secondKind_eval_node_ne_zero hord n i)

end SixNodeOrbitNormalSequenceData

end

end ProofProject
