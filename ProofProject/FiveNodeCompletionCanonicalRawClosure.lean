module

public import ProofProject.FiveNodeCompletionCanonicalRawData

@[expose] public section


/-!
# Five-node closure from the canonical piecewise signed chart

The positive omega point itself selects one of the two middle gaps. This
module therefore asks for signed first-jet data only on the selected side of
the sixth root, and exhausts the distinct/confluent root alternatives
internally. It is the closest interface to the remaining local
analytic calculation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At one positive omega point, canonical piecewise signed-chart data
closes the entire nonempty-neutral one-sided rigidity argument. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData_at_positiveOmega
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
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {w0 : Fin 5 → ℝ}
    (hw0Cluster : MapClusterPt w0 atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw0pos : ∀ i, 0 < w0 i)
    (hcanonical : FiveNodeCompletionCanonicalRawInequalityData
      hlam data hcard alpha) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  change
    (mu 2 < alpha →
        ∀ k ∈ threeStepCompletionNeutralIndices data,
          FiveNodeCompletionCanonicalRightRawInequality
            hlam data hcard alpha k) ∧
      (alpha < mu 2 →
        ∀ k ∈ threeStepCompletionNeutralIndices data,
          FiveNodeCompletionCanonicalLeftRawInequality
            hlam data hcard alpha k) at hcanonical
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfactorOrdered : P * Q - C data.energy =
      Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [P, Q, threeStepCompletionPolynomial, hnodal] using hfactor
  have hneutralEval (k : ι)
      (hk : k ∈ threeStepCompletionNeutralIndices data) :
      P.eval (lam k) * Q.eval (lam k) = -data.energy := by
    simpa [P, Q, threeStepLimitPolynomial_eval,
      ThreeStepCompletionNeutralIndex] using
        (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
  have hselected :=
    fiveNodeCompletion_exists_selectedCocycleGap_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hw0Cluster hw0pos
  dsimp only at hselected
  obtain ⟨ell, r, hbranch, hpivotIcc, hlaw⟩ := hselected
  rcases hbranch with hLower | hUpper
  · rcases hLower with ⟨rfl, rfl, halpha⟩
    have hright := hcanonical.1 halpha
    have hraw : FiveNodeCompletionRawLinearizedCocycleSelectionData
        hlam data hcard alpha (mu 1) (mu 2) := by
      intro k hk
      have hkneutral :=
        fiveNodeCompletedNodalPolynomial_eval_neutral_of_factor
          hlam data hcard hfactor hk
      have hkcanonical := hright k hk
      constructor
      · intro hkleft
        exact
          fiveNodeCompletionRawLinearizedCocycleData_lower_leftExternal_of_canonicalRight
            hlam data hcard alpha k halpha hkleft hkneutral hkcanonical
      · intro hkright
        exact
          fiveNodeCompletionRawLinearizedCocycleData_lower_rightExternal_of_canonicalRight
            hlam data hcard alpha k halpha hkright hkneutral hkcanonical
    have hselection :=
      fiveNodeCompletion_individualNeutralEndpointSelection_of_rawLinearizedData
        hlam hblock hnonzero data hcard alpha (mu 1) (mu 2)
          hpivotIcc hraw
    have hellr : mu 1 < mu 2 := hstrict (by decide)
    have hfamilies :=
      fiveNodeCompletion_noOppositeEndpointNeutralFamilies_of_individualSelection
        hlam hblock hnonzero data hcard hellr hfactor hw0Cluster hw0pos
          hselection
    have hAvoid : FiveNodeCompletionNeutralAvoidsPivotInterval
        data (mu 1) (mu 2) := by
      intro k hk
      exact fiveNode_neutral_avoids_lower_closedPivotGap
        hord data.energy_pos halpha hfactorOrdered (hneutralEval k hk)
    exact
      fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_endpointFamilyElimination
        hlam hblock hnonzero data hcard alpha (mu 1) (mu 2)
          (Or.inr halpha) hneutral hAvoid hfamilies hlaw
  · rcases hUpper with ⟨rfl, rfl, halpha⟩
    have hleft := hcanonical.2 halpha
    have hraw : FiveNodeCompletionRawLinearizedCocycleSelectionData
        hlam data hcard alpha (mu 2) (mu 3) := by
      intro k hk
      have hkneutral :=
        fiveNodeCompletedNodalPolynomial_eval_neutral_of_factor
          hlam data hcard hfactor hk
      have hkcanonical := hleft k hk
      constructor
      · intro hkleft
        exact
          fiveNodeCompletionRawLinearizedCocycleData_upper_leftExternal_of_canonicalLeft
            hlam data hcard alpha k halpha hkleft hkneutral hkcanonical
      · intro hkright
        exact
          fiveNodeCompletionRawLinearizedCocycleData_upper_rightExternal_of_canonicalLeft
            hlam data hcard alpha k halpha hkright hkneutral hkcanonical
    have hselection :=
      fiveNodeCompletion_individualNeutralEndpointSelection_of_rawLinearizedData
        hlam hblock hnonzero data hcard alpha (mu 2) (mu 3)
          hpivotIcc hraw
    have hellr : mu 2 < mu 3 := hstrict (by decide)
    have hfamilies :=
      fiveNodeCompletion_noOppositeEndpointNeutralFamilies_of_individualSelection
        hlam hblock hnonzero data hcard hellr hfactor hw0Cluster hw0pos
          hselection
    have hAvoid : FiveNodeCompletionNeutralAvoidsPivotInterval
        data (mu 2) (mu 3) := by
      intro k hk
      exact fiveNode_neutral_avoids_upper_closedPivotGap
        hord data.energy_pos halpha hfactorOrdered (hneutralEval k hk)
    exact
      fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_endpointFamilyElimination
        hlam hblock hnonzero data hcard alpha (mu 2) (mu 3)
          (Or.inl halpha) hneutral hAvoid hfamilies hlaw

/-- Direct nonempty-neutral rigidity theorem from the single canonical
piecewise chart premise. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData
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
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (hcanonical : FiveNodeCompletionCanonicalRawInequalityData
      hlam data hcard alpha) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  intro honeSided w hw hwpos z hz
  have hr :=
    fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData_at_positiveOmega
      hlam hblock hnonzero data hcard hfactor hneutral hw hwpos hcanonical
  exact hr honeSided hw hwpos hz

/-- Exact five-node consumer theorem.  The only residuals are the canonical
piecewise signed first jet on a nonempty neutral set and positive-omega
pivot rigidity in the disjoint neutral-free case. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData_or_neutralFree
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
        FiveNodeCompletionCanonicalRawInequalityData
          hlam data hcard alpha)
    (hneutralFree :
      ¬ (threeStepCompletionNeutralIndices data).Nonempty →
        FiveNodeCompletionPositiveOmegaPivotRigidity hlam data hcard) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  by_cases hneutral : (threeStepCompletionNeutralIndices data).Nonempty
  · exact
      fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData
        hlam hblock hnonzero data hcard hfactor hneutral
          (hcanonical hneutral)
  · intro _honeSided
    exact hneutralFree hneutral

end

end ProofProject
