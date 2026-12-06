module

public import ProofProject.RetractedWeightTail
public import ProofProject.TwoStepLateRegular

@[expose] public section


/-!
# The regular retracted tail of a restart-two spectral orbit

This is the restart-two specialization of `exists_retracted_geometric_regular_tail`.
All indexing arithmetic and late determinant/energy margins are discharged
here, leaving the four-node orientation layer with one clean tail package.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_twoStepOrbit_retracted_geometric_regular_tail
    {lam : ι → ℝ} {S : Finset ι} {y : ℕ → ι → ℝ}
    {C theta : ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hC : 0 ≤ C) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hout : ∀ n,
      weightOutsideMass S (spectralWeight (y (2 * n))) ≤ C * theta ^ n) :
    ∃ delta energy : ℝ, ∃ N : ℕ, ∃ D : ℝ,
      0 < delta ∧ 0 < energy ∧ 0 ≤ D ∧
      let wTail : ℕ → ι → ℝ := fun n ↦
        spectralWeight (y (2 * (N + n)))
      let vTail : ℕ → ι → ℝ := fun n ↦ faceRetraction S (wTail n)
      (∀ n, wTail n ∈ twoStepTransitionCompact lam delta energy) ∧
      (∀ n, vTail n ∈ twoStepTransitionCompact lam delta energy) ∧
      (∀ n, twoStepWeightReturn lam (vTail n) ∈
        twoStepTransitionCompact lam delta energy) ∧
      (∀ n, dist (vTail n) (wTail n) ≤ 2 * C * theta ^ n) ∧
      (∀ n, dist (vTail (n + 1))
          (twoStepWeightReturn lam (vTail n)) ≤ D * theta ^ n) := by
  obtain ⟨delta, energy, hdelta, henergy, hstrong⟩ :=
    twoStepOrbit_eventually_even_mem_strong_transitionCompact hblock
  let w : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  have hprob (n : ℕ) : w n ∈ stdSimplex ℝ ι := by
    exact spectralWeight_mem_stdSimplex_of_twoStepOrbit hblock (2 * n)
  have hreturn (n : ℕ) :
      w (n + 1) = twoStepWeightReturn lam (w n) := by
    dsimp [w]
    simpa [Nat.mul_add, Nat.add_assoc] using
      twoStepOrbit_weight_return hblock (2 * n)
  have hstrong' : ∀ᶠ n in atTop,
      w n ∈ twoStepTransitionCompact lam (2 * delta) (2 * energy) := by
    simpa [w] using hstrong
  obtain ⟨N, D, hD, hw, hv, hGv, hret, hpseudo⟩ :=
    exists_retracted_geometric_regular_tail hdelta henergy hC htheta0 htheta1
      hprob hreturn (by simpa [w] using hout) hstrong'
  exact ⟨delta, energy, N, D, hdelta, henergy, hD,
    hw, hv, hGv, hret, hpseudo⟩

end

end ProofProject
