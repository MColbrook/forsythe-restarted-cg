module

public import ProofProject.ThreeStepExternalMassTotal
public import ProofProject.ThreeStepRetractedPseudoOrbit

@[expose] public section


/-!
# Retraction to the limiting restart-three completion

The variance identity makes the total squared mass off the limiting
completion summable.  This file identifies that mass with the elementary
face-retraction notion and packages the resulting summable pseudo-orbit.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 800000

/-- Indices lying on the limiting completion equation. -/
def threeStepCompletionIndices (lam : ι → ℝ)
    (cEven cOdd : Fin 3 → ℝ) (H : ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦
    threeStepLimitEval cEven (lam i) *
      threeStepLimitEval cOdd (lam i) = H

/-- The exterior mass used in the variance estimate is exactly the mass
discarded by retraction to the completion face. -/
theorem weightOutsideMass_threeStepCompletionIndices
    (lam : ι → ℝ) (cEven cOdd : Fin 3 → ℝ) (H : ℝ) (z : ι → ℝ) :
    weightOutsideMass (threeStepCompletionIndices lam cEven cOdd H)
        (spectralWeight z) =
      threeStepExternalMass lam cEven cOdd H z := by
  unfold weightOutsideMass threeStepExternalMass threeStepExternalIndices
    threeStepCompletionIndices
  apply Finset.sum_congr
  · ext i
    simp
  · intro i hi
    rfl

/-- Direct variance consequence in the vocabulary of face retraction. -/
theorem threeStepOrbit_completionOutsideMass_summable
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    Summable (fun n ↦
      weightOutsideMass (threeStepCompletionIndices lam cEven cOdd H)
        (spectralWeight (y (2 * n)))) := by
  have hs := threeStepOrbit_external_even_mass_summable hblock hqEven hH
  simpa only [weightOutsideMass_threeStepCompletionIndices] using hs

/-- Consequently, the discarded completion mass tends to zero. -/
theorem threeStepOrbit_completionOutsideMass_tendsto_zero
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    Tendsto (fun n ↦
      weightOutsideMass (threeStepCompletionIndices lam cEven cOdd H)
        (spectralWeight (y (2 * n)))) atTop (nhds 0) :=
  (threeStepOrbit_completionOutsideMass_summable hblock hqEven hH).tendsto_atTop_zero

end

end ProofProject
