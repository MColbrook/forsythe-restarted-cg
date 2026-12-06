module

public import ProofProject.FiveNodeCompletionConfluentRawData

@[expose] public section


/-!
# Generic collision data for the five-node individual cocycle

The selected lower gap only says that a confluent sixth root is one of the
retained nodes to the right of that gap; it need not be the immediately
adjacent node.  Likewise, on the upper gap the collision may occur with
either retained node to its left.  This module removes that irrelevant
label choice from the canonical Hermite constructors.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A canonical simple Hermite coefficient can be referred to by its
original five-node label, without exposing the inverse of `Fin.succAbove`.
-/
theorem fiveNodeCompletionConfluentBeta_eq_endpointExponent
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (cidx : Fin 5) {h C0 : ℝ} (i : Fin 5)
    (hic : i ≠ cidx)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial mu (mu cidx)).eval h = -2 * C0)
    (hhi : h ≠ mu i) :
    fiveNodeCompletionConfluentBeta mu cidx h i =
      fiveNodeEndpointExponent C0
        ((fiveNodeCompletedNodalPolynomial mu (mu cidx)).derivative.eval
          (mu i))
        (mu i) h := by
  let j : Fin 4 := Classical.choose (Fin.exists_succAbove_eq hic)
  have hj : cidx.succAbove j = i := by
    exact Classical.choose_spec (Fin.exists_succAbove_eq hic)
  have hneutralHermite :
      (fiveNodeHermiteCompletion
        (fiveNodeCompletionConfluentRoots mu cidx) (mu cidx)).eval h =
          -2 * C0 := by
    rw [fiveNodeHermiteCompletion_confluentRoots]
    exact hneutral
  have heq :=
    fiveNodeCompletionConfluentBeta_succAbove_eq_endpointExponent
      hmu cidx j hneutralHermite (by simpa [hj] using hhi)
  rw [fiveNodeHermiteCompletion_confluentRoots] at heq
  simpa [hj] using heq

/-- Generic confluent data on the lower gap for an external node to its
left.  The colliding retained label may be any label to the right of the
gap. -/
def fiveNodeCompletionRawLinearizedCocycleData_confluent_lower_leftExternal_generic
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (cidx : Fin 5)
    (halpha : orderedCompletionSpectrum hlam data hcard 2 <
      orderedCompletionSpectrum hlam data hcard cidx)
    (external : ι)
    (hexternal : lam external <
      orderedCompletionSpectrum hlam data hcard 1)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionSpectrum hlam data hcard cidx)).eval
            (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionConfluentRawInequality
      hlam data hcard cidx external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard (orderedCompletionSpectrum hlam data hcard cidx)
        external
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 2) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu cidx (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hcidx : (1 : Fin 5) ≠ cidx := by
    intro heq
    have h12 := hstrict (show (1 : Fin 5) < 2 by decide)
    rw [← heq] at halpha
    exact (not_lt_of_ge h12.le) halpha
  refine .confluentRight beta kappa halpha ⟨cidx, rfl⟩
    (fiveNodeCompletionConfluentInterpolation_canonical
      hstrict.injective cidx (lam external)) ?_ ?_
  · apply fiveNode_betaPos_lowerGap_except_right hstrict
    change 0 < fiveNodeCompletionConfluentBeta mu cidx (lam external) 1
    rw [fiveNodeCompletionConfluentBeta_eq_endpointExponent
      (mu := mu) hstrict.injective cidx 1 hcidx hneutral
        (ne_of_lt hexternal)]
    exact fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
      data.energy_pos
        (fiveNodeCompletedNodal_lower_left_derivative_pos hord halpha)
        hexternal
  · simpa [FiveNodeCompletionConfluentRawInequality,
      mu, beta, kappa] using hlinear

/-- Generic confluent data on the lower gap for an external node to its
right. -/
def fiveNodeCompletionRawLinearizedCocycleData_confluent_lower_rightExternal_generic
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (cidx : Fin 5)
    (halpha : orderedCompletionSpectrum hlam data hcard 2 <
      orderedCompletionSpectrum hlam data hcard cidx)
    (external : ι)
    (hexternal : orderedCompletionSpectrum hlam data hcard 2 <
      lam external)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionSpectrum hlam data hcard cidx)).eval
            (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionConfluentRawInequality
      hlam data hcard cidx external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard (orderedCompletionSpectrum hlam data hcard cidx)
        external
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 1) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu cidx (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hcidx : (2 : Fin 5) ≠ cidx := by
    intro heq
    rw [← heq] at halpha
    exact (lt_irrefl _ halpha)
  refine .confluentRight beta kappa halpha ⟨cidx, rfl⟩
    (fiveNodeCompletionConfluentInterpolation_canonical
      hstrict.injective cidx (lam external)) ?_ ?_
  · apply fiveNode_betaPos_lowerGap_except_left hstrict
    change 0 < fiveNodeCompletionConfluentBeta mu cidx (lam external) 2
    rw [fiveNodeCompletionConfluentBeta_eq_endpointExponent
      (mu := mu) hstrict.injective cidx 2 hcidx hneutral
        (ne_of_gt hexternal)]
    exact fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
      data.energy_pos
        (fiveNodeCompletedNodal_lower_right_derivative_neg hord halpha)
        hexternal
  · simpa [FiveNodeCompletionConfluentRawInequality,
      mu, beta, kappa] using hlinear

/-- Generic confluent data on the upper gap for an external node to its
left.  The colliding retained label may be any label to the left of the
gap. -/
def fiveNodeCompletionRawLinearizedCocycleData_confluent_upper_leftExternal_generic
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (cidx : Fin 5)
    (halpha : orderedCompletionSpectrum hlam data hcard cidx <
      orderedCompletionSpectrum hlam data hcard 2)
    (external : ι)
    (hexternal : lam external <
      orderedCompletionSpectrum hlam data hcard 2)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionSpectrum hlam data hcard cidx)).eval
            (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionConfluentRawInequality
      hlam data hcard cidx external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard (orderedCompletionSpectrum hlam data hcard cidx)
        external
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 3) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu cidx (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hcidx : (2 : Fin 5) ≠ cidx := by
    intro heq
    rw [← heq] at halpha
    exact (lt_irrefl _ halpha)
  refine .confluentLeft beta kappa halpha ⟨cidx, rfl⟩
    (fiveNodeCompletionConfluentInterpolation_canonical
      hstrict.injective cidx (lam external)) ?_ ?_
  · apply fiveNode_betaPos_upperGap_except_right hstrict
    change 0 < fiveNodeCompletionConfluentBeta mu cidx (lam external) 2
    rw [fiveNodeCompletionConfluentBeta_eq_endpointExponent
      (mu := mu) hstrict.injective cidx 2 hcidx hneutral
        (ne_of_lt hexternal)]
    exact fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
      data.energy_pos
        (fiveNodeCompletedNodal_upper_left_derivative_pos hord halpha)
        hexternal
  · simpa [FiveNodeCompletionConfluentRawInequality,
      mu, beta, kappa] using hlinear

/-- Generic confluent data on the upper gap for an external node to its
right. -/
def fiveNodeCompletionRawLinearizedCocycleData_confluent_upper_rightExternal_generic
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (cidx : Fin 5)
    (halpha : orderedCompletionSpectrum hlam data hcard cidx <
      orderedCompletionSpectrum hlam data hcard 2)
    (external : ι)
    (hexternal : orderedCompletionSpectrum hlam data hcard 3 <
      lam external)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionSpectrum hlam data hcard cidx)).eval
            (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionConfluentRawInequality
      hlam data hcard cidx external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard (orderedCompletionSpectrum hlam data hcard cidx)
        external
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 2) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu cidx (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hcidx : (3 : Fin 5) ≠ cidx := by
    intro heq
    have h23 := hstrict (show (2 : Fin 5) < 3 by decide)
    rw [← heq] at halpha
    exact (not_lt_of_ge h23.le) halpha
  refine .confluentLeft beta kappa halpha ⟨cidx, rfl⟩
    (fiveNodeCompletionConfluentInterpolation_canonical
      hstrict.injective cidx (lam external)) ?_ ?_
  · apply fiveNode_betaPos_upperGap_except_left hstrict
    change 0 < fiveNodeCompletionConfluentBeta mu cidx (lam external) 3
    rw [fiveNodeCompletionConfluentBeta_eq_endpointExponent
      (mu := mu) hstrict.injective cidx 3 hcidx hneutral
        (ne_of_gt hexternal)]
    exact fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
      data.energy_pos
        (fiveNodeCompletedNodal_upper_right_derivative_neg hord halpha)
        hexternal
  · simpa [FiveNodeCompletionConfluentRawInequality,
      mu, beta, kappa] using hlinear

end

end ProofProject
