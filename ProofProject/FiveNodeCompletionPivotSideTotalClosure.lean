module

public import ProofProject.FiveNodeCompletionPivotSideRawClosure
public import ProofProject.FiveNodeCompletionNeutralFreePerturbedOrientation

@[expose] public section


/-!
# Total five-node closure after the neutral-free simplification

The neutral-free branch is now automatic from geometric perturbed
orientation.  Thus the only remaining five-node local input is the canonical
signed multiplier inequality in the two pivot-side neutral configurations.
-/

namespace ProofProject

noncomputable section

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The five-node one-sided rigidity conclusion from only the pivot-side
canonical raw data; the disjoint neutral-free case is discharged internally. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_pivotSideCanonicalRawData_total
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hcanonical :
      (threeStepCompletionNeutralIndices data).Nonempty →
        FiveNodeCompletionNeutralIndicesOneSided data alpha →
          FiveNodeCompletionPivotSideCanonicalRawInequalityData
            hlam data hcard alpha) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  intro honeSided
  by_cases hneutral : (threeStepCompletionNeutralIndices data).Nonempty
  · exact
      (fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_pivotSideCanonicalRawData
        hlam hblock hnonzero data hcard hfactor hneutral
          (hcanonical hneutral honeSided)) honeSided
  ·
    exact fiveNodeCompletionPositiveOmegaPivotRigidity_of_neutralFree
      hlam hblock hnonzero data hcard hneutral

/-- Existential factor package in the exact form consumed by the restart-three
completion closure.  Only the pivot-side canonical inequality remains as a
premise. -/
theorem threeStepCompletion_exists_factor_and_oneSidedRigidity_of_pivotSideCanonicalRawData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hcanonical :
      ∀ alpha : ℝ,
        threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
            Lagrange.nodal data.completion lam * (X - C alpha) →
          (threeStepCompletionNeutralIndices data).Nonempty →
            FiveNodeCompletionNeutralIndicesOneSided data alpha →
              FiveNodeCompletionPivotSideCanonicalRawInequalityData
                hlam data hcard alpha) :
    ∃ alpha : ℝ,
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
          Lagrange.nodal data.completion lam * (X - C alpha) ∧
        FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
          hlam data hcard alpha := by
  obtain ⟨alpha, hfactor⟩ :=
    threeStepCompletionPolynomial_factor_of_card_five hlam data hcard
  refine ⟨alpha, hfactor, ?_⟩
  apply
    fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_pivotSideCanonicalRawData_total
      hlam hblock hnonzero data hcard hfactor
  intro hneutral
  exact hcanonical alpha hfactor hneutral

end

end ProofProject
