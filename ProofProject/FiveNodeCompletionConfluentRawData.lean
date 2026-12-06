module

public import ProofProject.FiveNodeCompletionDistinctRawData

@[expose] public section


/-!
# Canonical confluent data for the five-node individual cocycle

When the missing completion root collides with one retained node, remove
that label with `Fin.succAbove` and use the four-simple/one-double Hermite
cardinals.  This module proves that these canonical coefficients satisfy
the exact degree-five interpolation identity expected by the raw cocycle
closure.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The four simple roots obtained by removing the double-root label. -/
def fiveNodeCompletionConfluentRoots
    (mu : Fin 5 → ℝ) (cidx : Fin 5) : Fin 4 → ℝ :=
  fun j ↦ mu (cidx.succAbove j)

/-- The canonical Hermite value coefficient attached to each of the five
retained labels. -/
def fiveNodeCompletionConfluentBeta
    (mu : Fin 5 → ℝ) (cidx : Fin 5) (h : ℝ) (i : Fin 5) : ℝ :=
  let roots := fiveNodeCompletionConfluentRoots mu cidx
  let c := mu cidx
  if hi : i = cidx then
    (fiveNodeHermiteValueCardinal roots c).eval h
  else
    (fiveNodeHermiteSimpleCardinal roots c
      (Classical.choose (Fin.exists_succAbove_eq hi))).eval h

/-- The canonical coefficient of the derivative datum at the double root. -/
def fiveNodeCompletionConfluentKappa
    (mu : Fin 5 → ℝ) (cidx : Fin 5) (h : ℝ) : ℝ :=
  fiveNodeHermiteKappa
    (fiveNodeCompletionConfluentRoots mu cidx) (mu cidx) h

@[simp]
theorem fiveNodeCompletionConfluentBeta_center
    (mu : Fin 5 → ℝ) (cidx : Fin 5) (h : ℝ) :
    fiveNodeCompletionConfluentBeta mu cidx h cidx =
      (fiveNodeHermiteValueCardinal
        (fiveNodeCompletionConfluentRoots mu cidx) (mu cidx)).eval h := by
  simp [fiveNodeCompletionConfluentBeta]

@[simp]
theorem fiveNodeCompletionConfluentBeta_succAbove
    (mu : Fin 5 → ℝ) (cidx : Fin 5) (h : ℝ) (j : Fin 4) :
    fiveNodeCompletionConfluentBeta mu cidx h (cidx.succAbove j) =
      (fiveNodeHermiteSimpleCardinal
        (fiveNodeCompletionConfluentRoots mu cidx) (mu cidx) j).eval h := by
  have hne : cidx.succAbove j ≠ cidx := Fin.succAbove_ne cidx j
  rw [fiveNodeCompletionConfluentBeta, dif_neg hne]
  congr 2
  apply Fin.succAbove_right_injective
  exact Classical.choose_spec (Fin.exists_succAbove_eq hne)

/-- Removing one label from an injective five-node spectrum leaves four
injective simple roots. -/
theorem fiveNodeCompletionConfluentRoots_injective
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu) (cidx : Fin 5) :
    Function.Injective (fiveNodeCompletionConfluentRoots mu cidx) :=
  hmu.comp Fin.succAbove_right_injective

/-- The double root is distinct from each of the four remaining roots. -/
theorem fiveNodeCompletionConfluentRoots_separated
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu) (cidx : Fin 5) :
    ∀ j, mu cidx ≠ fiveNodeCompletionConfluentRoots mu cidx j := by
  intro j heq
  exact Fin.succAbove_ne cidx j (hmu heq.symm)

/-- Canonical Hermite coefficients satisfy the complete confluent
degree-five interpolation identity. -/
theorem fiveNodeCompletionConfluentInterpolation_canonical
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (cidx : Fin 5) (h : ℝ) :
    FiveNodeCompletionConfluentInterpolation mu (mu cidx) h
      (fiveNodeCompletionConfluentBeta mu cidx h)
      (fiveNodeCompletionConfluentKappa mu cidx h) := by
  intro f hf
  let roots := fiveNodeCompletionConfluentRoots mu cidx
  have hinterp := fiveNode_hermite_eval
    (fiveNodeCompletionConfluentRoots_injective hmu cidx)
    (fiveNodeCompletionConfluentRoots_separated hmu cidx) hf h
  rw [Fin.sum_univ_succAbove
    (fun i : Fin 5 ↦
      fiveNodeCompletionConfluentBeta mu cidx h i * f.eval (mu i)) cidx]
  simp only [fiveNodeCompletionConfluentBeta_center,
    fiveNodeCompletionConfluentBeta_succAbove]
  simpa [roots, fiveNodeCompletionConfluentRoots,
    fiveNodeCompletionConfluentKappa, fiveNodeHermiteKappa,
    mul_comm, add_comm,
    add_left_comm, add_assoc] using hinterp

/-- The Hermite completion after removing `cidx` is the ordinary five-node
completion with the root `mu cidx` repeated. -/
theorem fiveNodeHermiteCompletion_confluentRoots
    (mu : Fin 5 → ℝ) (cidx : Fin 5) :
    fiveNodeHermiteCompletion
        (fiveNodeCompletionConfluentRoots mu cidx) (mu cidx) =
      fiveNodeCompletedNodalPolynomial mu (mu cidx) := by
  rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
  unfold fiveNodeHermiteCompletion fiveNodeHermiteNodal Lagrange.nodal
  rw [Fin.prod_univ_succAbove
    (fun i : Fin 5 ↦ X - C (mu i)) cidx]
  simp only [fiveNodeCompletionConfluentRoots]
  ring

/-- At a simple Hermite root, the completed derivative is the squared
double-root gap times the derivative of the four-node nodal polynomial. -/
theorem fiveNodeHermiteCompletion_derivative_eval_simple
    (roots : Fin 4 → ℝ) (c : ℝ) (j : Fin 4) :
    (fiveNodeHermiteCompletion roots c).derivative.eval (roots j) =
      (roots j - c) ^ 2 *
        (fiveNodeHermiteNodal roots).derivative.eval (roots j) := by
  simp [fiveNodeHermiteCompletion, Polynomial.derivative_mul,
    fiveNodeHermiteNodal,
    Lagrange.eval_nodal_at_node (Finset.mem_univ j)]

/-- Under the neutral equation, a canonical simple Hermite coefficient is
the same endpoint exponent as in the distinct case. -/
theorem fiveNodeCompletionConfluentBeta_succAbove_eq_endpointExponent
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (cidx : Fin 5) {h C0 : ℝ} (j : Fin 4)
    (hneutral :
      (fiveNodeHermiteCompletion
        (fiveNodeCompletionConfluentRoots mu cidx) (mu cidx)).eval h =
          -2 * C0)
    (hhj : h ≠ mu (cidx.succAbove j)) :
    fiveNodeCompletionConfluentBeta mu cidx h (cidx.succAbove j) =
      fiveNodeEndpointExponent C0
        ((fiveNodeHermiteCompletion
          (fiveNodeCompletionConfluentRoots mu cidx) (mu cidx)).derivative.eval
            (mu (cidx.succAbove j)))
        (mu (cidx.succAbove j)) h := by
  let roots := fiveNodeCompletionConfluentRoots mu cidx
  let c := mu cidx
  have hroots : Function.Injective roots :=
    fiveNodeCompletionConfluentRoots_injective hmu cidx
  have hsep : c ≠ roots j :=
    fiveNodeCompletionConfluentRoots_separated hmu cidx j
  have hgap : roots j - c ≠ 0 := sub_ne_zero.mpr hsep.symm
  have hhroot : h ≠ roots j := by
    change h ≠ mu (cidx.succAbove j)
    exact hhj
  have hhgap : h - roots j ≠ 0 := sub_ne_zero.mpr hhroot
  have hrooth : roots j - h ≠ 0 := sub_ne_zero.mpr hhroot.symm
  have hnodalDerivative :
      (fiveNodeHermiteNodal roots).derivative.eval (roots j) ≠ 0 := by
    have hnw := Lagrange.nodalWeight_ne_zero
      hroots.injOn (Finset.mem_univ j)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ j)] at hnw
    intro hd
    apply hnw
    simpa [fiveNodeHermiteNodal] using hd
  have hneutral' :
      (h - c) ^ 2 * (fiveNodeHermiteNodal roots).eval h = -2 * C0 := by
    simpa [roots, c, fiveNodeHermiteCompletion_eval] using hneutral
  rw [fiveNodeCompletionConfluentBeta_succAbove,
    fiveNodeHermiteSimpleCardinal_eval_formula,
    Lagrange.eval_basis_not_at_node (Finset.mem_univ j) hhroot,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j)]
  change
    ((h - c) ^ 2 / (roots j - c) ^ 2) *
        ((fiveNodeHermiteNodal roots).eval h *
          (((fiveNodeHermiteNodal roots).derivative.eval (roots j))⁻¹ *
            (h - roots j)⁻¹)) =
      fiveNodeEndpointExponent C0
        ((fiveNodeHermiteCompletion roots c).derivative.eval (roots j))
        (roots j) h
  rw [fiveNodeHermiteCompletion_derivative_eval_simple]
  unfold fiveNodeEndpointExponent
  field_simp [hgap, hhgap, hrooth, hnodalDerivative]
  rw [hneutral']
  ring

/-! ## Canonical confluent raw constructors -/

/-- The sole orbit inequality for a confluent double root, using the
canonical Hermite coefficients. -/
def FiveNodeCompletionConfluentRawInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (cidx : Fin 5) (external : ι) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu cidx (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu cidx (lam external)
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  ∀ᶠ n in atTop, 0 ≤
    fiveNodeCompletionRawMultiplierLinearizedIncrement
      hlam data hcard external beta
        (fun n ↦ kappa * (theta (n + 1) - theta n) /
          (mu cidx - theta n) ^ 2) n

/-- Canonical confluent data on the lower gap for an external node to its
left.  In this branch the double root is the third node above the gap. -/
def fiveNodeCompletionRawLinearizedCocycleData_confluent_lower_leftExternal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι)
    (hexternal : lam external <
      orderedCompletionSpectrum hlam data hcard 1)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionSpectrum hlam data hcard 3)).eval
            (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionConfluentRawInequality
      hlam data hcard 3 external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard (orderedCompletionSpectrum hlam data hcard 3) external
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 2) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu 3 (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu 3 (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hneutralHermite :
      (fiveNodeHermiteCompletion
        (fiveNodeCompletionConfluentRoots mu 3) (mu 3)).eval
          (lam external) = -2 * data.energy := by
    rw [fiveNodeHermiteCompletion_confluentRoots]
    exact hneutral
  refine .confluentRight beta kappa (hstrict (by decide))
    ⟨3, rfl⟩
    (fiveNodeCompletionConfluentInterpolation_canonical
      hstrict.injective 3 (lam external)) ?_ ?_
  · apply fiveNode_betaPos_lowerGap_except_right hstrict
    have heq :=
      fiveNodeCompletionConfluentBeta_succAbove_eq_endpointExponent
        (mu := mu) hstrict.injective (3 : Fin 5) (h := lam external)
          (C0 := data.energy) (1 : Fin 4) hneutralHermite
          (ne_of_lt hexternal)
    rw [fiveNodeHermiteCompletion_confluentRoots] at heq
    change 0 < fiveNodeCompletionConfluentBeta mu 3 (lam external) 1
    rw [show (1 : Fin 5) = (3 : Fin 5).succAbove (1 : Fin 4) by decide,
      heq]
    exact fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
      data.energy_pos
        (fiveNodeCompletedNodal_lower_left_derivative_pos hord
          (hstrict (by decide))) hexternal
  · simpa [FiveNodeCompletionConfluentRawInequality,
      mu, beta, kappa] using hlinear

/-- Canonical confluent data on the lower gap for an external node to its
right. -/
def fiveNodeCompletionRawLinearizedCocycleData_confluent_lower_rightExternal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι)
    (hexternal : orderedCompletionSpectrum hlam data hcard 2 < lam external)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionSpectrum hlam data hcard 3)).eval
            (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionConfluentRawInequality
      hlam data hcard 3 external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard (orderedCompletionSpectrum hlam data hcard 3) external
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 1) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu 3 (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu 3 (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hneutralHermite :
      (fiveNodeHermiteCompletion
        (fiveNodeCompletionConfluentRoots mu 3) (mu 3)).eval
          (lam external) = -2 * data.energy := by
    rw [fiveNodeHermiteCompletion_confluentRoots]
    exact hneutral
  refine .confluentRight beta kappa (hstrict (by decide))
    ⟨3, rfl⟩
    (fiveNodeCompletionConfluentInterpolation_canonical
      hstrict.injective 3 (lam external)) ?_ ?_
  · apply fiveNode_betaPos_lowerGap_except_left hstrict
    have heq :=
      fiveNodeCompletionConfluentBeta_succAbove_eq_endpointExponent
        (mu := mu) hstrict.injective (3 : Fin 5) (h := lam external)
          (C0 := data.energy) (2 : Fin 4) hneutralHermite
          (ne_of_gt hexternal)
    rw [fiveNodeHermiteCompletion_confluentRoots] at heq
    change 0 < fiveNodeCompletionConfluentBeta mu 3 (lam external) 2
    rw [show (2 : Fin 5) = (3 : Fin 5).succAbove (2 : Fin 4) by decide,
      heq]
    exact fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
      data.energy_pos
        (fiveNodeCompletedNodal_lower_right_derivative_neg hord
          (hstrict (by decide))) hexternal
  · simpa [FiveNodeCompletionConfluentRawInequality,
      mu, beta, kappa] using hlinear

/-- Canonical confluent data on the upper gap for an external node to its
left.  Here the double root is the node immediately below the gap. -/
def fiveNodeCompletionRawLinearizedCocycleData_confluent_upper_leftExternal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι)
    (hexternal : lam external <
      orderedCompletionSpectrum hlam data hcard 2)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionSpectrum hlam data hcard 1)).eval
            (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionConfluentRawInequality
      hlam data hcard 1 external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard (orderedCompletionSpectrum hlam data hcard 1) external
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 3) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu 1 (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu 1 (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hneutralHermite :
      (fiveNodeHermiteCompletion
        (fiveNodeCompletionConfluentRoots mu 1) (mu 1)).eval
          (lam external) = -2 * data.energy := by
    rw [fiveNodeHermiteCompletion_confluentRoots]
    exact hneutral
  refine .confluentLeft beta kappa (hstrict (by decide))
    ⟨1, rfl⟩
    (fiveNodeCompletionConfluentInterpolation_canonical
      hstrict.injective 1 (lam external)) ?_ ?_
  · apply fiveNode_betaPos_upperGap_except_right hstrict
    have heq :=
      fiveNodeCompletionConfluentBeta_succAbove_eq_endpointExponent
        (mu := mu) hstrict.injective (1 : Fin 5) (h := lam external)
          (C0 := data.energy) (1 : Fin 4) hneutralHermite
          (ne_of_lt hexternal)
    rw [fiveNodeHermiteCompletion_confluentRoots] at heq
    change 0 < fiveNodeCompletionConfluentBeta mu 1 (lam external) 2
    rw [show (2 : Fin 5) = (1 : Fin 5).succAbove (1 : Fin 4) by decide,
      heq]
    exact fiveNodeEndpointExponent_pos_of_derivative_pos_of_h_lt
      data.energy_pos
        (fiveNodeCompletedNodal_upper_left_derivative_pos hord
          (hstrict (by decide))) hexternal
  · simpa [FiveNodeCompletionConfluentRawInequality,
      mu, beta, kappa] using hlinear

/-- Canonical confluent data on the upper gap for an external node to its
right. -/
def fiveNodeCompletionRawLinearizedCocycleData_confluent_upper_rightExternal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι)
    (hexternal : orderedCompletionSpectrum hlam data hcard 3 < lam external)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionSpectrum hlam data hcard 1)).eval
            (lam external) = -2 * data.energy)
    (hlinear : FiveNodeCompletionConfluentRawInequality
      hlam data hcard 1 external) :
    FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard (orderedCompletionSpectrum hlam data hcard 1) external
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 2) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := fiveNodeCompletionConfluentBeta mu 1 (lam external)
  let kappa := fiveNodeCompletionConfluentKappa mu 1 (lam external)
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hneutralHermite :
      (fiveNodeHermiteCompletion
        (fiveNodeCompletionConfluentRoots mu 1) (mu 1)).eval
          (lam external) = -2 * data.energy := by
    rw [fiveNodeHermiteCompletion_confluentRoots]
    exact hneutral
  refine .confluentLeft beta kappa (hstrict (by decide))
    ⟨1, rfl⟩
    (fiveNodeCompletionConfluentInterpolation_canonical
      hstrict.injective 1 (lam external)) ?_ ?_
  · apply fiveNode_betaPos_upperGap_except_left hstrict
    have heq :=
      fiveNodeCompletionConfluentBeta_succAbove_eq_endpointExponent
        (mu := mu) hstrict.injective (1 : Fin 5) (h := lam external)
          (C0 := data.energy) (2 : Fin 4) hneutralHermite
          (ne_of_gt hexternal)
    rw [fiveNodeHermiteCompletion_confluentRoots] at heq
    change 0 < fiveNodeCompletionConfluentBeta mu 1 (lam external) 3
    rw [show (3 : Fin 5) = (1 : Fin 5).succAbove (2 : Fin 4) by decide,
      heq]
    exact fiveNodeEndpointExponent_pos_of_derivative_neg_of_lt_h
      data.energy_pos
        (fiveNodeCompletedNodal_upper_right_derivative_neg hord
          (hstrict (by decide))) hexternal
  · simpa [FiveNodeCompletionConfluentRawInequality,
      mu, beta, kappa] using hlinear

end

end ProofProject
