module

public import ProofProject.SixNodeCompletionGeometricErrorBounds
public import ProofProject.SixNodeCompletionFactorSequenceShift
public import ProofProject.ThreeStepCompletionGeometricPseudoOrbit

@[expose] public section


/-!
# Completion-level geometric error tail in the neutral-free six-node case

This module merges the independently obtained geometric pseudo-defect tail
and transition-compact tail.  The output is one shifted factor sequence on
which both labelled-root errors and both incoming-normal errors have the
same geometric envelope.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the absence of a neutral external completion index, every canonical
six-node factor sequence has a finite tail with one common geometric bound
for its two labelled-root and two incoming-normal errors. -/
theorem ThreeStepCompletionData.exists_shift_geometric_sixNode_root_and_incomingNormalError_bounds
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hneutral : ¬ (threeStepCompletionNeutralIndices completion).Nonempty)
    {N₀ : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N₀ + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ M : ℕ, ∃ theta C : ℝ,
      0 ≤ theta ∧ theta < 1 ∧ 0 ≤ C ∧
      (∀ n,
        |rho (M + (n + 1)) - rhoReturn (M + n)| ≤
          C * theta ^ n) ∧
      (∀ n,
        |sigma (M + (n + 1)) - sigmaReturn (M + n)| ≤
          C * theta ^ n) ∧
      (∀ n,
        |(factorData.shift M).lowerIncomingNormalError n| ≤
          C * theta ^ n) ∧
      ∀ n,
        |(factorData.shift M).upperIncomingNormalError n| ≤
          C * theta ^ n := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨theta, D, Ngeo, htheta0, htheta1, hD, hgeo⟩ :=
    completion.neutralFree_ordered_retraction_pseudodefect_geometric
      hlam hblock hnonzero hcard hneutral
  obtain ⟨delta, energy, hdelta, henergy, htransition⟩ :=
    completion.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  obtain ⟨Ntrans, htrans⟩ := eventually_atTop.mp htransition
  let M : ℕ := Ngeo + Ntrans
  let tail := factorData.shift M
  have hnext (n : ℕ) :
      orderedCompletionRetraction hlam completion hcard
          (N₀ + (M + (n + 1))) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    exact (htrans _ (by omega)).1
  have hreturn (n : ℕ) :
      threeStepWeightReturn mu
          (orderedCompletionRetraction hlam completion hcard
            (N₀ + (M + n))) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    exact (htrans _ (by omega)).2
  have hdefect (n : ℕ) :
      dist
          (orderedCompletionRetraction hlam completion hcard
            (N₀ + (M + (n + 1))))
          (threeStepWeightReturn mu
            (orderedCompletionRetraction hlam completion hcard
              (N₀ + (M + n)))) ≤
        D * theta ^ n := by
    have hraw := hgeo (N₀ + Ntrans + n)
    have hpow : theta ^ (N₀ + Ntrans + n) ≤ theta ^ n := by
      rw [show N₀ + Ntrans + n = (N₀ + Ntrans) + n by omega,
        pow_add]
      have hprefix : theta ^ (N₀ + Ntrans) ≤ 1 :=
        pow_le_one₀ htheta0 htheta1.le
      have hnonneg : 0 ≤ theta ^ n := pow_nonneg htheta0 n
      nlinarith
    have hraw' :
        dist
            (orderedCompletionRetraction hlam completion hcard
              (N₀ + (M + (n + 1))))
            (threeStepWeightReturn mu
              (orderedCompletionRetraction hlam completion hcard
                (N₀ + (M + n)))) ≤
          D * theta ^ (N₀ + Ntrans + n) := by
      simpa only [M, mu, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using hraw
    exact hraw'.trans (mul_le_mul_of_nonneg_left hpow hD)
  obtain ⟨C, hC, hrootRho, hrootSigma, hnormalRho, hnormalSigma⟩ :=
    tail.exists_geometric_root_and_incomingNormalError_bounds
      hord hdelta henergy hD htheta0 hnext hreturn hdefect
  refine ⟨M, theta, C, htheta0, htheta1, hC, ?_, ?_, ?_, ?_⟩
  · simpa only [tail, SixNodePseudoOrbitFactorSequenceData.shift,
      Nat.add_assoc] using hrootRho
  · simpa only [tail, SixNodePseudoOrbitFactorSequenceData.shift,
      Nat.add_assoc] using hrootSigma
  · exact hnormalRho
  · exact hnormalSigma

end

end ProofProject
