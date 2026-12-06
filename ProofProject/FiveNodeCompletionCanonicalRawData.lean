module

public import ProofProject.FiveNodeCompletionConfluentGenericRawData

@[expose] public section


/-!
# Root-exhaustive canonical raw data for the five-node cocycle

This module gives the only two algebraic possibilities for the sixth
completion root: it is distinct from all five retained nodes, or it collides
with one of them. The resulting interface contains only the corresponding
signed first-jet inequality; interpolation and endpoint signs are
constructed automatically.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical signed first-jet datum when the sixth root lies to the right
of the selected pivot gap. -/
def FiveNodeCompletionCanonicalRightRawInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  ((∀ i : Fin 5, alpha ≠ mu i) ∧
      FiveNodeCompletionDistinctRightRawInequality
        hlam data hcard alpha external) ∨
    ∃ cidx : Fin 5, alpha = mu cidx ∧
      FiveNodeCompletionConfluentRawInequality
        hlam data hcard cidx external

/-- Canonical signed first-jet datum when the sixth root lies to the left
of the selected pivot gap. -/
def FiveNodeCompletionCanonicalLeftRawInequality
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  ((∀ i : Fin 5, alpha ≠ mu i) ∧
      FiveNodeCompletionDistinctLeftRawInequality
        hlam data hcard alpha external) ∨
    ∃ cidx : Fin 5, alpha = mu cidx ∧
      FiveNodeCompletionConfluentRawInequality
        hlam data hcard cidx external

/-- The factorization identifies the completed nodal polynomial at every
signed-neutral external spectral node. -/
theorem fiveNodeCompletedNodalPolynomial_eval_neutral_of_factor
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {external : ι}
    (hexternal : external ∈ threeStepCompletionNeutralIndices data) :
    (fiveNodeCompletedNodalPolynomial
      (orderedCompletionSpectrum hlam data hcard) alpha).eval
        (lam external) = -2 * data.energy := by
  let mu := orderedCompletionSpectrum hlam data hcard
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hpoly : fiveNodeCompletedNodalPolynomial mu alpha =
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy := by
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange, ← hnodal]
    exact hfactor.symm
  have hneutral :=
    (mem_threeStepCompletionNeutralIndices_iff data external).1 hexternal
  dsimp [ThreeStepCompletionNeutralIndex] at hneutral
  rw [hpoly, threeStepCompletionPolynomial_eval, hneutral]
  ring

/-- Turn a root-exhaustive right-hand canonical inequality into raw data on
the lower gap, for an external node to the left. -/
def fiveNodeCompletionRawLinearizedCocycleData_lower_leftExternal_of_canonicalRight
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι)
    (halpha : orderedCompletionSpectrum hlam data hcard 2 < alpha)
    (hexternal : lam external <
      orderedCompletionSpectrum hlam data hcard 1)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard) alpha).eval
          (lam external) = -2 * data.energy)
    (hcanonical : FiveNodeCompletionCanonicalRightRawInequality
      hlam data hcard alpha external) :
    Nonempty (FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 2)) := by
  rcases hcanonical with hdistinct | ⟨cidx, hcollision, hlinear⟩
  · exact ⟨fiveNodeCompletionRawLinearizedCocycleData_distinct_lower_leftExternal
      hlam data hcard alpha external halpha hdistinct.1 hexternal hneutral
        hdistinct.2⟩
  · subst alpha
    exact ⟨
      fiveNodeCompletionRawLinearizedCocycleData_confluent_lower_leftExternal_generic
        hlam data hcard cidx halpha external hexternal hneutral hlinear⟩

/-- Right-hand canonical inequality on the lower gap, for an external node
to the right. -/
def fiveNodeCompletionRawLinearizedCocycleData_lower_rightExternal_of_canonicalRight
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι)
    (halpha : orderedCompletionSpectrum hlam data hcard 2 < alpha)
    (hexternal : orderedCompletionSpectrum hlam data hcard 2 <
      lam external)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard) alpha).eval
          (lam external) = -2 * data.energy)
    (hcanonical : FiveNodeCompletionCanonicalRightRawInequality
      hlam data hcard alpha external) :
    Nonempty (FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 1)) := by
  rcases hcanonical with hdistinct | ⟨cidx, hcollision, hlinear⟩
  · exact ⟨fiveNodeCompletionRawLinearizedCocycleData_distinct_lower_rightExternal
      hlam data hcard alpha external halpha hdistinct.1 hexternal hneutral
        hdistinct.2⟩
  · subst alpha
    exact ⟨
      fiveNodeCompletionRawLinearizedCocycleData_confluent_lower_rightExternal_generic
        hlam data hcard cidx halpha external hexternal hneutral hlinear⟩

/-- Turn a root-exhaustive left-hand canonical inequality into raw data on
the upper gap, for an external node to the left. -/
def fiveNodeCompletionRawLinearizedCocycleData_upper_leftExternal_of_canonicalLeft
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι)
    (halpha : alpha < orderedCompletionSpectrum hlam data hcard 2)
    (hexternal : lam external <
      orderedCompletionSpectrum hlam data hcard 2)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard) alpha).eval
          (lam external) = -2 * data.energy)
    (hcanonical : FiveNodeCompletionCanonicalLeftRawInequality
      hlam data hcard alpha external) :
    Nonempty (FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 3)) := by
  rcases hcanonical with hdistinct | ⟨cidx, hcollision, hlinear⟩
  · exact ⟨fiveNodeCompletionRawLinearizedCocycleData_distinct_upper_leftExternal
      hlam data hcard alpha external halpha hdistinct.1 hexternal hneutral
        hdistinct.2⟩
  · subst alpha
    exact ⟨
      fiveNodeCompletionRawLinearizedCocycleData_confluent_upper_leftExternal_generic
        hlam data hcard cidx halpha external hexternal hneutral hlinear⟩

/-- Left-hand canonical inequality on the upper gap, for an external node
to the right. -/
def fiveNodeCompletionRawLinearizedCocycleData_upper_rightExternal_of_canonicalLeft
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι)
    (halpha : alpha < orderedCompletionSpectrum hlam data hcard 2)
    (hexternal : orderedCompletionSpectrum hlam data hcard 3 <
      lam external)
    (hneutral :
      (fiveNodeCompletedNodalPolynomial
        (orderedCompletionSpectrum hlam data hcard) alpha).eval
          (lam external) = -2 * data.energy)
    (hcanonical : FiveNodeCompletionCanonicalLeftRawInequality
      hlam data hcard alpha external) :
    Nonempty (FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 2)) := by
  rcases hcanonical with hdistinct | ⟨cidx, hcollision, hlinear⟩
  · exact ⟨fiveNodeCompletionRawLinearizedCocycleData_distinct_upper_rightExternal
      hlam data hcard alpha external halpha hdistinct.1 hexternal hneutral
        hdistinct.2⟩
  · subst alpha
    exact ⟨
      fiveNodeCompletionRawLinearizedCocycleData_confluent_upper_rightExternal_generic
        hlam data hcard cidx halpha external hexternal hneutral hlinear⟩

/-- The exact piecewise signed-chart premise needed after positive-omega
gap selection.  Only the side on which the sixth root actually lies is
required. -/
def FiveNodeCompletionCanonicalRawInequalityData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  (mu 2 < alpha →
      ∀ k ∈ threeStepCompletionNeutralIndices data,
        FiveNodeCompletionCanonicalRightRawInequality
          hlam data hcard alpha k) ∧
    (alpha < mu 2 →
      ∀ k ∈ threeStepCompletionNeutralIndices data,
        FiveNodeCompletionCanonicalLeftRawInequality
          hlam data hcard alpha k)

end

end ProofProject
