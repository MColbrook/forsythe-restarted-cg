module

public import ProofProject.FiveNodeCompletionClusterConormal
public import ProofProject.FiveNodePairedNeutralExclusion

@[expose] public section


/-!
# Endpoint selection by a neutral mode

If a favourable individual neutral mode selects the opposite pivot endpoint,
then the two opposite endpoint families are excluded.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Closed pivot-gap exclusion from the completed factor -/

/-- On the lower branch a signed-neutral node lies strictly outside the
closed pivot gap, including both endpoints. -/
theorem fiveNode_neutral_avoids_lower_closedPivotGap
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam)
    {P Q : ℝ[X]} {C0 alpha h : ℝ}
    (hC0 : 0 < C0) (halpha : lam 2 < alpha)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hneutral : P.eval h * Q.eval h = -C0) :
    h < lam 1 ∨ lam 2 < h := by
  have hprod := fiveNode_product_at_nodes_of_completedFactor hfactor
  have hnot : h ∉ Icc (lam 1) (lam 2) := by
    intro hh
    by_cases hleft : h = lam 1
    · subst h
      rw [hprod 1] at hneutral
      linarith
    by_cases hright : h = lam 2
    · subst h
      rw [hprod 2] at hneutral
      linarith
    have hinner : h ∈ Ioo (lam 1) (lam 2) :=
      ⟨lt_of_le_of_ne hh.1 (Ne.symm hleft),
        lt_of_le_of_ne hh.2 hright⟩
    have hD := fiveNode_nodal_eval_neg_on_lowerPivot hord hinner
    have hhAlpha : h - alpha < 0 :=
      sub_neg.mpr (hinner.2.trans halpha)
    have heval := congrArg (fun R : ℝ[X] ↦ R.eval h) hfactor
    simp only [eval_sub, eval_mul, eval_C, eval_X] at heval
    have hrhs : 0 <
        (Lagrange.nodal Finset.univ lam).eval h * (h - alpha) :=
      mul_pos_of_neg_of_neg hD hhAlpha
    rw [hneutral] at heval
    linarith
  by_cases hh : h < lam 1
  · exact Or.inl hh
  · right
    have hle : lam 1 ≤ h := le_of_not_gt hh
    exact lt_of_not_ge fun hle2 ↦ hnot ⟨hle, hle2⟩

/-- Upper-branch reflection of the closed pivot-gap exclusion. -/
theorem fiveNode_neutral_avoids_upper_closedPivotGap
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam)
    {P Q : ℝ[X]} {C0 alpha h : ℝ}
    (hC0 : 0 < C0) (halpha : alpha < lam 2)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hneutral : P.eval h * Q.eval h = -C0) :
    h < lam 2 ∨ lam 3 < h := by
  have hprod := fiveNode_product_at_nodes_of_completedFactor hfactor
  have hnot : h ∉ Icc (lam 2) (lam 3) := by
    intro hh
    by_cases hleft : h = lam 2
    · subst h
      rw [hprod 2] at hneutral
      linarith
    by_cases hright : h = lam 3
    · subst h
      rw [hprod 3] at hneutral
      linarith
    have hinner : h ∈ Ioo (lam 2) (lam 3) :=
      ⟨lt_of_le_of_ne hh.1 (Ne.symm hleft),
        lt_of_le_of_ne hh.2 hright⟩
    have hD := fiveNode_nodal_eval_pos_on_upperPivot hord hinner
    have hhAlpha : 0 < h - alpha :=
      sub_pos.mpr (halpha.trans hinner.1)
    have heval := congrArg (fun R : ℝ[X] ↦ R.eval h) hfactor
    simp only [eval_sub, eval_mul, eval_C, eval_X] at heval
    have hrhs : 0 <
        (Lagrange.nodal Finset.univ lam).eval h * (h - alpha) :=
      mul_pos hD hhAlpha
    rw [hneutral] at heval
    linarith
  by_cases hh : h < lam 2
  · exact Or.inl hh
  · right
    have hle : lam 2 ≤ h := le_of_not_gt hh
    exact lt_of_not_ge fun hle3 ↦ hnot ⟨hle, hle3⟩

/-- Orbit conclusion of the individual cocycles in the multiplier expansion.

On the lower branch (`r < alpha`), when all persistent neutral nodes are
left of `alpha`, a node left of `ell` selects `r`, while one right of `r`
selects `ell`. The second clause is its reflected upper-branch form. -/
def FiveNodeCompletionIndividualNeutralEndpointSelection
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha ell r : ℝ) : Prop :=
  (r < alpha →
    (∀ k ∈ threeStepCompletionNeutralIndices data, lam k < alpha) →
    ∀ k ∈ threeStepCompletionNeutralIndices data,
      (lam k < ell → ∀ {w : Fin 5 → ℝ},
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
          fiveNodeCompletionRecoveryPivot hlam data hcard w = r) ∧
      (r < lam k → ∀ {w : Fin 5 → ℝ},
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
          fiveNodeCompletionRecoveryPivot hlam data hcard w = ell)) ∧
  (alpha < ell →
    (∀ k ∈ threeStepCompletionNeutralIndices data, alpha < lam k) →
    ∀ k ∈ threeStepCompletionNeutralIndices data,
      (lam k < ell → ∀ {w : Fin 5 → ℝ},
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
          fiveNodeCompletionRecoveryPivot hlam data hcard w = r) ∧
      (r < lam k → ∀ {w : Fin 5 → ℝ},
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
          fiveNodeCompletionRecoveryPivot hlam data hcard w = ell))

/-- Once the individual endpoint-selection conclusion is available, the
two incompatible families in cannot coexist. The positive
omega point supplies both a common cluster point at which to compare the
two selected endpoints and the already-checked one-sidedness relative to
the sixth completion root. -/
theorem fiveNodeCompletion_noOppositeEndpointNeutralFamilies_of_individualSelection
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha ell r : ℝ} (hellr : ell < r)
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i)
    (hselection : FiveNodeCompletionIndividualNeutralEndpointSelection
      hlam data hcard alpha ell r) :
    FiveNodeCompletionNoOppositeEndpointNeutralFamilies
      data alpha ell r := by
  have honeSided := fiveNodeCompletion_neutralIndicesOneSided_of_positiveOmega
    hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
  have hneutralOfMem {k : ι}
      (hk : k ∈ threeStepCompletionNeutralIndices data) :
      FiveNodeCompletionNeutralIndex data k := by
    simpa [FiveNodeCompletionNeutralIndex, ThreeStepCompletionNeutralIndex]
      using (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
  constructor
  · intro hrAlpha hboth
    rcases hboth with
      ⟨⟨kL, hkL, hkLpos⟩, ⟨kM, hkM, hkMr, hkMalpha⟩⟩
    have hallLeft : ∀ k ∈ threeStepCompletionNeutralIndices data,
        lam k < alpha := by
      rcases honeSided with hleft | hright
      · intro k hk
        exact hleft k (hneutralOfMem hk)
      · have hcontra := hright kL (hneutralOfMem hkL)
        exfalso
        linarith
    have hselL := (hselection.1 hrAlpha hallLeft kL hkL).1
      hkLpos hw₀Cluster
    have hselM := (hselection.1 hrAlpha hallLeft kM hkM).2
      hkMr hw₀Cluster
    linarith
  · intro hAlphaEll hboth
    rcases hboth with
      ⟨⟨kM, hkM, hkMalpha, hkMell⟩, ⟨kR, hkR, hkRpos⟩⟩
    have hallRight : ∀ k ∈ threeStepCompletionNeutralIndices data,
        alpha < lam k := by
      rcases honeSided with hleft | hright
      · have hcontra := hleft kR (hneutralOfMem hkR)
        exfalso
        linarith
      · intro k hk
        exact hright k (hneutralOfMem hk)
    have hselM := (hselection.2 hAlphaEll hallRight kM hkM).1
      hkMell hw₀Cluster
    have hselR := (hselection.2 hAlphaEll hallRight kR hkR).2
      hkRpos hw₀Cluster
    linarith

/-! ## Completion assembly with the single remaining cocycle premise -/

/-- The positive omega point supplies the selected interval, strict
conormal law, and closed-gap neutral exclusion simultaneously. -/
theorem fiveNodeCompletion_exists_endpointBoundaryData_of_positiveOmega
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
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i) :
    ∃ ell r : ℝ,
      (alpha < ell ∨ r < alpha) ∧ ell < r ∧
      FiveNodeCompletionNeutralAvoidsPivotInterval data ell r ∧
      FiveNodeCompletionClusterConormalSideLaw
        hlam data hcard ell r := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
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
  have hselected :=
    fiveNodeCompletion_exists_clusterConormalSideLaw_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
  dsimp only at hselected
  obtain ⟨ell, r, hbranch, hlaw⟩ := hselected
  have hneutral (k : ι)
      (hk : k ∈ threeStepCompletionNeutralIndices data) :
      P.eval (lam k) * Q.eval (lam k) = -data.energy := by
    simpa [P, Q, threeStepLimitPolynomial_eval,
      ThreeStepCompletionNeutralIndex] using
        (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
  rcases hbranch with hLower | hUpper
  · rcases hLower with ⟨rfl, rfl, halpha⟩
    refine ⟨mu 1, mu 2, Or.inr halpha, hstrict (by decide), ?_, hlaw⟩
    intro k hk
    exact fiveNode_neutral_avoids_lower_closedPivotGap
      hord data.energy_pos halpha hfactorOrdered (hneutral k hk)
  · rcases hUpper with ⟨rfl, rfl, halpha⟩
    refine ⟨mu 2, mu 3, Or.inl halpha, hstrict (by decide), ?_, hlaw⟩
    intro k hk
    exact fiveNode_neutral_avoids_upper_closedPivotGap
      hord data.energy_pos halpha hfactorOrdered (hneutral k hk)

/-- Completion-level consumer in which the hypothesis is
the individual endpoint-selection conclusion on the two possible pivot
gaps. All factor algebra, closed-gap exclusion, positive-omega
one-sidedness, and endpoint-safe conormal continuation are discharged. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_individualEndpointSelections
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
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i)
    (hselection :
      let mu := orderedCompletionSpectrum hlam data hcard
      FiveNodeCompletionIndividualNeutralEndpointSelection
          hlam data hcard alpha (mu 1) (mu 2) ∧
        FiveNodeCompletionIndividualNeutralEndpointSelection
          hlam data hcard alpha (mu 2) (mu 3)) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  dsimp only at hselection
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
    fiveNodeCompletion_exists_clusterConormalSideLaw_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
  dsimp only at hselected
  obtain ⟨ell, r, hbranch, hlaw⟩ := hselected
  rcases hbranch with hLower | hUpper
  · rcases hLower with ⟨rfl, rfl, halpha⟩
    have hellr : mu 1 < mu 2 := hstrict (by decide)
    have hAvoid : FiveNodeCompletionNeutralAvoidsPivotInterval
        data (mu 1) (mu 2) := by
      intro k hk
      exact fiveNode_neutral_avoids_lower_closedPivotGap
        hord data.energy_pos halpha hfactorOrdered (hneutralEval k hk)
    have hfamilies :=
      fiveNodeCompletion_noOppositeEndpointNeutralFamilies_of_individualSelection
        hlam hblock hnonzero data hcard hellr hfactor hw₀Cluster hw₀pos
          hselection.1
    exact
      fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_endpointFamilyElimination
        hlam hblock hnonzero data hcard alpha (mu 1) (mu 2)
          (Or.inr halpha) hneutral hAvoid hfamilies hlaw
  · rcases hUpper with ⟨rfl, rfl, halpha⟩
    have hellr : mu 2 < mu 3 := hstrict (by decide)
    have hAvoid : FiveNodeCompletionNeutralAvoidsPivotInterval
        data (mu 2) (mu 3) := by
      intro k hk
      exact fiveNode_neutral_avoids_upper_closedPivotGap
        hord data.energy_pos halpha hfactorOrdered (hneutralEval k hk)
    have hfamilies :=
      fiveNodeCompletion_noOppositeEndpointNeutralFamilies_of_individualSelection
        hlam hblock hnonzero data hcard hellr hfactor hw₀Cluster hw₀pos
          hselection.2
    exact
      fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_endpointFamilyElimination
        hlam hblock hnonzero data hcard alpha (mu 2) (mu 3)
          (Or.inl halpha) hneutral hAvoid hfamilies hlaw

end

end ProofProject
