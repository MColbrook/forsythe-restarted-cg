module

public import ProofProject.FiveNodeTailConvergence
public import ProofProject.FiveNodeCompletionPivotFiniteVariation
public import ProofProject.ThreeStepCompletionExternalModes

@[expose] public section


/-!
# The exact neutral-free five-face shadow interface

When the signed-neutral external set is empty, the existing external-mode
estimates make all mass outside the cardinality-five completion face
geometric. What is not supplied by those estimates is the Lyapunov--Perron
step of the shadowing lemma: an exact positive orbit on that face which is asymptotic to
the completion retraction.

This file states that missing assertion without any chart coordinates and
proves that it is exactly sufficient for positive-omega pivot rigidity. In
particular, no orientation or cocycle hypothesis remains after the shadow is
given: unconditional convergence of an exact positive five-node orbit does
all the dynamical work.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conclusion of the stable-mode shadow lemma, specialized
to a cardinality-five completion. The shadow is a restart-three
orbit on the ordered completion spectrum, has no deleted coordinate, and its
even squared weights approach the shifted completion retraction.

Only asymptotic closeness is recorded. The stronger exponential estimate
of boundary estimates is needed to construct this object, but is not needed by its
five-node convergence consumer. -/
def FiveNodeCompletionStableFaceShadow
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  ∃ (N : ℕ) (x : ℕ → Fin 5 → ℝ),
    (∀ k, IsThreeStepSpectralBlock mu (x k) (x (k + 1))) ∧
    (∀ k i, x k i ≠ 0) ∧
    Tendsto
      (fun n ↦ dist (w (N + n)) (spectralWeight (x (2 * n))))
      atTop (nhds 0)

/-- If no signed-neutral external index exists, the total mass outside the
completion face is exactly the stable mass and therefore has a geometric
envelope.  This is all that follows from the stable-mode
estimates before the separate shadow construction. -/
theorem ThreeStepCompletionData.neutralFree_outsideMass_geometric
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hneutral : ¬ (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ (theta C : ℝ) (N : ℕ),
      0 < theta ∧ theta < 1 ∧ 0 ≤ C ∧
        ∀ n,
          weightOutsideMass data.completion
              (spectralWeight (y (2 * (N + n)))) ≤
            C * theta ^ n := by
  have hneutralEmpty : threeStepCompletionNeutralIndices data = ∅ := by
    exact Finset.not_nonempty_iff_eq_empty.mp hneutral
  obtain ⟨theta, C, N, htheta0, htheta1, hC, hstable⟩ :=
    data.stable_even_mass_geometric hblock
  refine ⟨theta, C, N, htheta0, htheta1, hC, fun n ↦ ?_⟩
  rw [data.outsideMass_eq_stableMass_add_neutralMass
    hblock hnonzero]
  simpa [threeStepCompletionNeutralMass, hneutralEmpty] using hstable n

/-- An exact stable face shadow forces convergence of the full ordered
completion retraction. -/
theorem ThreeStepCompletionData.ordered_retraction_tendsto_of_stableFaceShadow
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hshadow : FiveNodeCompletionStableFaceShadow hlam data hcard) :
    ∃ wStar : Fin 5 → ℝ,
      Tendsto (orderedCompletionRetraction hlam data hcard)
        atTop (nhds wStar) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  obtain ⟨N, x, hblockX, hnonzeroX, hdist⟩ := hshadow
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  obtain ⟨u, _v, hu, _hv⟩ :=
    fiveNodeOrbit_even_odd_tendsto_unconditional hmu hblockX hnonzeroX
  let wStar : Fin 5 → ℝ := spectralWeight u
  have hweight : Tendsto (fun n ↦ spectralWeight (x (2 * n)))
      atTop (nhds wStar) := by
    apply tendsto_pi_nhds.2
    intro i
    have hui : Tendsto (fun n ↦ x (2 * n) i) atTop (nhds (u i)) :=
      tendsto_pi_nhds.1 hu i
    simpa [wStar, spectralWeight] using hui.pow 2
  have htail : Tendsto (fun n ↦ w (N + n)) atTop (nhds wStar) := by
    apply hweight.congr_dist
    simpa only [dist_comm] using hdist
  refine ⟨wStar, ?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa [w, Nat.add_comm] using htail

/-- The neutral-free shadow is sufficient for the precise local
rigidity predicate consumed by the five-node completion closure. -/
theorem fiveNodeCompletionPositiveOmegaPivotRigidity_of_stableFaceShadow
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hshadow : FiveNodeCompletionStableFaceShadow hlam data hcard) :
    FiveNodeCompletionPositiveOmegaPivotRigidity hlam data hcard := by
  obtain ⟨wStar, hwStar⟩ :=
    data.ordered_retraction_tendsto_of_stableFaceShadow
      hlam hcard hshadow
  have hpivot : FiveNodeCompletionPivotOmegaSubsingleton
      hlam data hcard := by
    apply fiveNodeCompletionPivotOmegaSubsingleton_of_recoveryPivot_tendsto
      hlam data hcard
    unfold fiveNodeCompletionRecoveryPivot
    have hcoord := tendsto_pi_nhds.1 hwStar 0
    exact tendsto_const_nhds.sub
      ((hcoord.mul tendsto_const_nhds).div_const _)
  intro w hw _hwpos z hz
  exact hpivot hz hw

end

end ProofProject
