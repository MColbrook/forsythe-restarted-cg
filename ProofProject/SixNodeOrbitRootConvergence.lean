module

public import ProofProject.SixNodeOrbitRootSequences
public import ProofProject.SixNodeOrbitFromRoots
public import ProofProject.ThreeStepCompletionData

@[expose] public section


/-!
# Six-node orbit convergence from shifted root convergence

This module is only the final bookkeeping bridge.  A cardinal-six completion
on `Fin 6` is the whole index set, hence the limiting cubic product equation
holds at every node.  Root convergence on a shifted even tail can therefore
be fed to `sixNodeOrbit_even_odd_tendsto_of_recoveredRoots_tendsto`; coefficient
and energy limits are shifted by the same tail index, and the resulting
parity convergence is then unshifted.

No convergence of the root sequences is proved here.
-/

namespace ProofProject

noncomputable section

open scoped Topology
open Filter Set Polynomial

/-- Cardinality six makes the completion of data indexed by `Fin 6` equal
to `univ`. -/
theorem ThreeStepCompletionData.completion_eq_univ_of_card_six
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) :
    data.completion = Finset.univ := by
  apply Finset.eq_univ_of_card
  simpa using hcard

/-- Consequently, cardinal-six completion data satisfy the limiting product
equation at every labelled node. -/
theorem ThreeStepCompletionData.completion_equation_of_card_six
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (i : Fin 6) :
    threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i) = data.energy := by
  have hi : i ∈ data.completion := by
    rw [data.completion_eq_univ_of_card_six hcard]
    exact Finset.mem_univ i
  rw [data.completion_eq, threeStepCompletionIndices,
    Finset.mem_filter] at hi
  exact hi.2

/-- Any convergent labelled factor-root sequences on an even tail imply
convergence of the original, unshifted even and odd signed orbit.

The factorization is indexed exactly as in
`threeStepOrbit_exists_shifted_strict_rootSequences`.  No interval bounds
are needed at this final recovery step; they belong to the preceding root
dynamics. -/
theorem sixNodeOrbit_even_odd_tendsto_of_shifted_recoveredRoots_tendsto
    {lam : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma : ℕ → ℝ} {rhoStar sigmaStar : ℝ}
    (hfactor : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (spectralWeight (y (2 * (N + n)))) =
        (X - Polynomial.C (rho n)) *
          (X - Polynomial.C (sigma n)))
    (hrho : Tendsto rho atTop (nhds rhoStar))
    (hsigma : Tendsto sigma atTop (nhds sigmaStar)) :
    ∃ u v : Fin 6 → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let yShift : ℕ → Fin 6 → ℝ := fun k ↦ y (2 * N + k)
  have hblockShift : ∀ k,
      IsThreeStepSpectralBlock lam (yShift k) (yShift (k + 1)) := by
    intro k
    simpa [yShift, Nat.add_assoc] using hblock (2 * N + k)
  have hnonzeroShift : ∀ k i, yShift k i ≠ 0 := by
    intro k i
    exact hnonzero (2 * N + k) i
  have hfactorShift : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (spectralWeight (yShift (2 * n))) =
        (X - Polynomial.C (rho n)) *
          (X - Polynomial.C (sigma n)) := by
    intro n
    simpa [yShift, Nat.mul_add] using hfactor n
  have hcEvenShift : Tendsto
      (fun n ↦ threeStepCoefficients lam (yShift (2 * n)))
      atTop (nhds data.cEven) := by
    have h := data.even_coefficients.comp (tendsto_add_atTop_nat N)
    simpa [yShift, Function.comp_def, Nat.mul_add, Nat.add_comm,
      Nat.add_left_comm] using h
  have henergyShift : Tendsto (threeStepOrbitEnergy lam yShift)
      atTop (nhds data.energy) := by
    change Tendsto (fun k ↦ threeStepEnergy lam (yShift k))
      atTop (nhds data.energy)
    have h := data.energy_tendsto.comp (tendsto_add_atTop_nat (2 * N))
    simpa [threeStepOrbitEnergy, yShift, Function.comp_def, Nat.add_comm] using h
  have hcompletion : ∀ i : Fin 6,
      threeStepLimitEval data.cEven (lam i) *
        threeStepLimitEval data.cOdd (lam i) = data.energy :=
    data.completion_equation_of_card_six hcard
  obtain ⟨u, v, huShift, hvShift⟩ :=
    sixNodeOrbit_even_odd_tendsto_of_recoveredRoots_tendsto
      hord.injective hblockShift hnonzeroShift hfactorShift hrho hsigma
      data.energy_pos hcEvenShift henergyShift hcompletion
  have hu : Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa [yShift, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using huShift
  have hv : Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa [yShift, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hvShift
  exact ⟨u, v, hu, hv⟩

/-- Tail-theorem package: choose strict labelled root sequences and record
that convergence of those chosen sequences is sufficient for convergence of
the original orbit.  The implication is conditional; this theorem does not
prove its antecedent. -/
theorem threeStepOrbit_exists_shifted_rootSequences_convergence_suffices
    {lam : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0) :
    ∃ N : ℕ, ∃ rho sigma : ℕ → ℝ,
      (∀ n, SixNodeFixedSheetCubicSigns lam
        (sixNodeCanonicalCubic lam
          (spectralWeight (y (2 * (N + n)))))) ∧
      (∀ n, rho n ∈ Ioo (lam 1) (lam 2)) ∧
      (∀ n, sigma n ∈ Ioo (lam 3) (lam 4)) ∧
      (∀ n,
        sixNodeExplicitRecoveredQuadratic lam
            (spectralWeight (y (2 * (N + n)))) =
          (X - Polynomial.C (rho n)) *
            (X - Polynomial.C (sigma n))) ∧
      (∀ {rhoStar sigmaStar : ℝ},
        Tendsto rho atTop (nhds rhoStar) →
        Tendsto sigma atTop (nhds sigmaStar) →
        ∃ u v : Fin 6 → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
          Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v)) := by
  obtain ⟨N, rho, sigma, hsign, hrho, hsigma, hfactor⟩ :=
    threeStepOrbit_exists_shifted_strict_rootSequences
      hord hblock hnonzero hfull
  refine ⟨N, rho, sigma, hsign, hrho, hsigma, hfactor, ?_⟩
  intro rhoStar sigmaStar hrhoT hsigmaT
  exact sixNodeOrbit_even_odd_tendsto_of_shifted_recoveredRoots_tendsto
    hord hblock hnonzero data hcard hfactor hrhoT hsigmaT

end

end ProofProject
