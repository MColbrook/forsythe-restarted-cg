module

public import ProofProject.FiveNodeCompletionRawLinearizedClosure

@[expose] public section


/-!
# Canonical distinct-root data for the five-node individual cocycle

This module removes the algebraic interpolation premise from the distinct
branches of `FiveNodeCompletionRawLinearizedCocycleData`.  The five retained
nodes are augmented by the missing root as a sixth virtual node and the
coefficients are its ordinary Lagrange cardinal values.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The virtual six-node spectrum is injective exactly when the five core
nodes are injective and the added root is distinct from them. -/
theorem fiveNodeVirtualSpectrum_injective
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i) :
    Function.Injective (fiveNodeVirtualSpectrum mu alpha) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
          exfalso
          apply halpha j
          calc
            alpha = fiveNodeVirtualSpectrum mu alpha (Fin.last 5) := by
              rw [fiveNodeVirtualSpectrum_last]
            _ = fiveNodeVirtualSpectrum mu alpha j.castSucc := hij
            _ = mu j := fiveNodeVirtualSpectrum_castSucc mu alpha j
  | cast i =>
      cases j using Fin.lastCases with
      | last =>
          exfalso
          apply halpha i
          calc
            alpha = fiveNodeVirtualSpectrum mu alpha (Fin.last 5) := by
              rw [fiveNodeVirtualSpectrum_last]
            _ = fiveNodeVirtualSpectrum mu alpha i.castSucc := hij.symm
            _ = mu i := fiveNodeVirtualSpectrum_castSucc mu alpha i
      | cast j =>
          congr 1
          exact hmu (by simpa using hij)

/-- Retained-node Lagrange coefficient after adjoining the missing root. -/
def fiveNodeCompletionDistinctBeta
    (mu : Fin 5 → ℝ) (alpha h : ℝ) (i : Fin 5) : ℝ :=
  sixNodeLagrangeCoeff (fiveNodeVirtualSpectrum mu alpha) h i.castSucc

/-- Missing-root Lagrange coefficient. -/
def fiveNodeCompletionDistinctBetaAlpha
    (mu : Fin 5 → ℝ) (alpha h : ℝ) : ℝ :=
  sixNodeLagrangeCoeff (fiveNodeVirtualSpectrum mu alpha) h (Fin.last 5)

/-- The canonical distinct coefficients satisfy the complete degree-five
interpolation identity, so this identity never has to be supplied as an
analytic premise. -/
theorem fiveNodeCompletionDistinctInterpolation_canonical
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha h : ℝ} (halpha : ∀ i, alpha ≠ mu i) :
    FiveNodeCompletionDistinctInterpolation mu alpha h
      (fiveNodeCompletionDistinctBeta mu alpha h)
      (fiveNodeCompletionDistinctBetaAlpha mu alpha h) := by
  intro f hf
  have hinterp := sixNode_lagrange_eval
    (fiveNodeVirtualSpectrum_injective hmu halpha) hf h
  rw [Fin.sum_univ_castSucc] at hinterp
  rw [fiveNodeVirtualSpectrum_last] at hinterp
  simpa [fiveNodeCompletionDistinctBeta,
    fiveNodeCompletionDistinctBetaAlpha] using hinterp

/-- At a neutral node, each canonical retained coefficient is the endpoint
exponent used in the boundary-geometry sign lemmas. -/
theorem fiveNodeCompletionDistinctBeta_eq_endpointExponent
    {mu : Fin 5 → ℝ} {alpha h C0 : ℝ} (i : Fin 5)
    (hneutral : (fiveNodeCompletedNodalPolynomial mu alpha).eval h =
      -2 * C0)
    (hhi : h ≠ mu i) :
    fiveNodeCompletionDistinctBeta mu alpha h i =
      fiveNodeEndpointExponent C0
        ((fiveNodeCompletedNodalPolynomial mu alpha).derivative.eval (mu i))
        (mu i) h := by
  have hpoly :
      Lagrange.nodal Finset.univ (fiveNodeVirtualSpectrum mu alpha) =
        fiveNodeCompletedNodalPolynomial mu alpha := by
    calc
      Lagrange.nodal Finset.univ (fiveNodeVirtualSpectrum mu alpha) =
          sixNodeNodalPolynomial (fiveNodeVirtualSpectrum mu alpha) := rfl
      _ = Lagrange.nodal Finset.univ mu * (X - C alpha) :=
        sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu alpha
      _ = fiveNodeCompletedNodalPolynomial mu alpha :=
        (fiveNodeCompletedNodalPolynomial_eq_lagrange mu alpha).symm
  have hneutralVirtual :
      (Lagrange.nodal Finset.univ
        (fiveNodeVirtualSpectrum mu alpha)).eval h = -2 * C0 := by
    rw [hpoly]
    exact hneutral
  have hcoeff := sixNodeLagrangeCoeff_eq_neutral_derivative
    (roots := fiveNodeVirtualSpectrum mu alpha) (C := C0) (h := h)
      i.castSucc hneutralVirtual (by simpa using hhi)
  rw [hpoly, fiveNodeVirtualSpectrum_castSucc] at hcoeff
  simpa [fiveNodeCompletionDistinctBeta, fiveNodeEndpointExponent] using hcoeff

/-- On the lower selected gap, positivity at the left endpoint is exactly
the positivity needed when the right endpoint is allowed to vanish. -/
theorem fiveNode_betaPos_lowerGap_except_right
    {mu beta : Fin 5 → ℝ} (hmu : StrictMono mu)
    (hleft : 0 < beta 1) :
    ∀ i : Fin 5, mu i ∈ Icc (mu 1) (mu 2) → mu i ≠ mu 2 →
      0 < beta i := by
  intro i hi hne
  have hlo : (1 : Fin 5) ≤ i := by
    apply le_of_not_gt
    intro hil
    exact (not_lt_of_ge hi.1) (hmu hil)
  have hhi : i ≤ (2 : Fin 5) := by
    apply le_of_not_gt
    intro hli
    exact (not_lt_of_ge hi.2) (hmu hli)
  have hne' : i ≠ (2 : Fin 5) := by
    intro hieq
    exact hne (by rw [hieq])
  have : i = (1 : Fin 5) := by omega
  simpa [this] using hleft

/-- On the lower selected gap, positivity at the right endpoint is exactly
the positivity needed when the left endpoint is allowed to vanish. -/
theorem fiveNode_betaPos_lowerGap_except_left
    {mu beta : Fin 5 → ℝ} (hmu : StrictMono mu)
    (hright : 0 < beta 2) :
    ∀ i : Fin 5, mu i ∈ Icc (mu 1) (mu 2) → mu i ≠ mu 1 →
      0 < beta i := by
  intro i hi hne
  have hlo : (1 : Fin 5) ≤ i := by
    apply le_of_not_gt
    intro hil
    exact (not_lt_of_ge hi.1) (hmu hil)
  have hhi : i ≤ (2 : Fin 5) := by
    apply le_of_not_gt
    intro hli
    exact (not_lt_of_ge hi.2) (hmu hli)
  have hne' : i ≠ (1 : Fin 5) := by
    intro hieq
    exact hne (by rw [hieq])
  have : i = (2 : Fin 5) := by omega
  simpa [this] using hright

/-- Upper-gap counterpart with the right endpoint allowed to vanish. -/
theorem fiveNode_betaPos_upperGap_except_right
    {mu beta : Fin 5 → ℝ} (hmu : StrictMono mu)
    (hleft : 0 < beta 2) :
    ∀ i : Fin 5, mu i ∈ Icc (mu 2) (mu 3) → mu i ≠ mu 3 →
      0 < beta i := by
  intro i hi hne
  have hlo : (2 : Fin 5) ≤ i := by
    apply le_of_not_gt
    intro hil
    exact (not_lt_of_ge hi.1) (hmu hil)
  have hhi : i ≤ (3 : Fin 5) := by
    apply le_of_not_gt
    intro hli
    exact (not_lt_of_ge hi.2) (hmu hli)
  have hne' : i ≠ (3 : Fin 5) := by
    intro hieq
    exact hne (by rw [hieq])
  have : i = (2 : Fin 5) := by omega
  simpa [this] using hleft

/-- Upper-gap counterpart with the left endpoint allowed to vanish. -/
theorem fiveNode_betaPos_upperGap_except_left
    {mu beta : Fin 5 → ℝ} (hmu : StrictMono mu)
    (hright : 0 < beta 3) :
    ∀ i : Fin 5, mu i ∈ Icc (mu 2) (mu 3) → mu i ≠ mu 2 →
      0 < beta i := by
  intro i hi hne
  have hlo : (2 : Fin 5) ≤ i := by
    apply le_of_not_gt
    intro hil
    exact (not_lt_of_ge hi.1) (hmu hil)
  have hhi : i ≤ (3 : Fin 5) := by
    apply le_of_not_gt
    intro hli
    exact (not_lt_of_ge hi.2) (hmu hli)
  have hne' : i ≠ (2 : Fin 5) := by
    intro hieq
    exact hne (by rw [hieq])
  have : i = (3 : Fin 5) := by omega
  simpa [this] using hright

/-! ## Canonical distinct raw constructors -/

/-- The sole orbit inequality for a missing root to the right of the
selected pivot gap, using the canonical Lagrange coefficients. -/
def FiveNodeCompletionDistinctRightRawInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionDistinctBeta mu alpha (lam external)
  let betaAlpha :=
    fiveNodeCompletionDistinctBetaAlpha mu alpha (lam external)
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  ∀ᶠ n in atTop, 0 ≤
    fiveNodeCompletionRawMultiplierLinearizedIncrement
      hlam data hcard external beta
        (fun n ↦ -betaAlpha * (theta (n + 1) - theta n) /
          (alpha - theta n)) n

/-- The sole orbit inequality for a missing root to the left of the
selected pivot gap, using the canonical Lagrange coefficients. -/
def FiveNodeCompletionDistinctLeftRawInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionDistinctBeta mu alpha (lam external)
  let betaAlpha :=
    fiveNodeCompletionDistinctBetaAlpha mu alpha (lam external)
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  ∀ᶠ n in atTop, 0 ≤
    fiveNodeCompletionRawMultiplierLinearizedIncrement
      hlam data hcard external beta
        (fun n ↦ betaAlpha * (theta (n + 1) - theta n) /
          (theta n - alpha)) n

/-- Canonical distinct data on the lower gap for an external node to its
left.  All interpolation and endpoint-sign obligations are automatic. -/
def fiveNodeCompletionRawLinearizedCocycleData_distinct_lower_leftExternal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι)
    (halpha : orderedCompletionSpectrum hlam data hcard 2 < alpha)
    (halphaNodes : ∀ i : Fin 5,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hexternal : lam external <
      orderedCompletionSpectrum hlam data hcard 1)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard) alpha).eval
          (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionDistinctRightRawInequality
      hlam data hcard alpha external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 2) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionDistinctBeta mu alpha (lam external)
  let betaAlpha :=
    fiveNodeCompletionDistinctBetaAlpha mu alpha (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  refine .distinctRight beta betaAlpha halpha
    (fun i ↦ (halphaNodes i).symm)
    (fiveNodeCompletionDistinctInterpolation_canonical hstrict.injective
      halphaNodes) ?_ ?_
  · apply fiveNode_betaPos_lowerGap_except_right hstrict
    change 0 < fiveNodeCompletionDistinctBeta mu alpha (lam external) 1
    rw [fiveNodeCompletionDistinctBeta_eq_endpointExponent
      (C0 := data.energy) 1 hneutral (ne_of_lt hexternal)]
    exact fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
      data.energy_pos
        (fiveNodeCompletedNodal_lower_left_derivative_pos hord halpha)
        hexternal
  · simpa [FiveNodeCompletionDistinctRightRawInequality,
      mu, beta, betaAlpha] using hlinear

/-- Canonical distinct data on the lower gap for an external node to its
right. -/
def fiveNodeCompletionRawLinearizedCocycleData_distinct_lower_rightExternal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι)
    (halpha : orderedCompletionSpectrum hlam data hcard 2 < alpha)
    (halphaNodes : ∀ i : Fin 5,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hexternal : orderedCompletionSpectrum hlam data hcard 2 < lam external)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard) alpha).eval
          (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionDistinctRightRawInequality
      hlam data hcard alpha external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 1) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionDistinctBeta mu alpha (lam external)
  let betaAlpha :=
    fiveNodeCompletionDistinctBetaAlpha mu alpha (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  refine .distinctRight beta betaAlpha halpha
    (fun i ↦ (halphaNodes i).symm)
    (fiveNodeCompletionDistinctInterpolation_canonical hstrict.injective
      halphaNodes) ?_ ?_
  · apply fiveNode_betaPos_lowerGap_except_left hstrict
    change 0 < fiveNodeCompletionDistinctBeta mu alpha (lam external) 2
    rw [fiveNodeCompletionDistinctBeta_eq_endpointExponent
      (C0 := data.energy) 2 hneutral (ne_of_gt hexternal)]
    exact fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
      data.energy_pos
        (fiveNodeCompletedNodal_lower_right_derivative_neg hord halpha)
        hexternal
  · simpa [FiveNodeCompletionDistinctRightRawInequality,
      mu, beta, betaAlpha] using hlinear

/-- Canonical distinct data on the upper gap for an external node to its
left. -/
def fiveNodeCompletionRawLinearizedCocycleData_distinct_upper_leftExternal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι)
    (halpha : alpha < orderedCompletionSpectrum hlam data hcard 2)
    (halphaNodes : ∀ i : Fin 5,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hexternal : lam external <
      orderedCompletionSpectrum hlam data hcard 2)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard) alpha).eval
          (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionDistinctLeftRawInequality
      hlam data hcard alpha external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 3) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionDistinctBeta mu alpha (lam external)
  let betaAlpha :=
    fiveNodeCompletionDistinctBetaAlpha mu alpha (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  refine .distinctLeft beta betaAlpha halpha
    (fun i ↦ (halphaNodes i).symm)
    (fiveNodeCompletionDistinctInterpolation_canonical hstrict.injective
      halphaNodes) ?_ ?_
  · apply fiveNode_betaPos_upperGap_except_right hstrict
    change 0 < fiveNodeCompletionDistinctBeta mu alpha (lam external) 2
    rw [fiveNodeCompletionDistinctBeta_eq_endpointExponent
      (C0 := data.energy) 2 hneutral (ne_of_lt hexternal)]
    exact fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
      data.energy_pos
        (fiveNodeCompletedNodal_upper_left_derivative_pos hord halpha)
        hexternal
  · simpa [FiveNodeCompletionDistinctLeftRawInequality,
      mu, beta, betaAlpha] using hlinear

/-- Canonical distinct data on the upper gap for an external node to its
right. -/
def fiveNodeCompletionRawLinearizedCocycleData_distinct_upper_rightExternal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι)
    (halpha : alpha < orderedCompletionSpectrum hlam data hcard 2)
    (halphaNodes : ∀ i : Fin 5,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hexternal : orderedCompletionSpectrum hlam data hcard 3 < lam external)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard) alpha).eval
          (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionDistinctLeftRawInequality
      hlam data hcard alpha external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 2) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionDistinctBeta mu alpha (lam external)
  let betaAlpha :=
    fiveNodeCompletionDistinctBetaAlpha mu alpha (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  refine .distinctLeft beta betaAlpha halpha
    (fun i ↦ (halphaNodes i).symm)
    (fiveNodeCompletionDistinctInterpolation_canonical hstrict.injective
      halphaNodes) ?_ ?_
  · apply fiveNode_betaPos_upperGap_except_left hstrict
    change 0 < fiveNodeCompletionDistinctBeta mu alpha (lam external) 3
    rw [fiveNodeCompletionDistinctBeta_eq_endpointExponent
      (C0 := data.energy) 3 hneutral (ne_of_gt hexternal)]
    exact fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
      data.energy_pos
        (fiveNodeCompletedNodal_upper_right_derivative_neg hord halpha)
        hexternal
  · simpa [FiveNodeCompletionDistinctLeftRawInequality,
      mu, beta, betaAlpha] using hlinear

end

end ProofProject
