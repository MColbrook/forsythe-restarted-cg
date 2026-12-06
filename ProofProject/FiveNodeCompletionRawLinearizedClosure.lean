module

public import ProofProject.FiveNodeCompletionIndividualCocycleCorrections

@[expose] public section


/-!
# Completion closure from the signed multiplier first jet

This module gives the exact residual input after all sequence-level
work has been discharged. The coefficient data retain the Lagrange or
Hermite interpolation identity, while the only asymptotic inequality is the
signed multiplier sum plus the displayed moving-root derivative.
The moving-root Taylor error and the face-normalization logarithm are proved
summable by the preceding modules.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Signed multiplier sum on the actual two-block tail, with one
additional scalar linear term. -/
def fiveNodeCompletionRawMultiplierLinearizedIncrement
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ)
    (linear : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * Real.log
      |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
        (lam external)| +
    2 * ∑ i : Fin 5, beta i *
      Real.log
        |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
          (lam (orderedSpectralIndexEquiv
            lam hlam data.completion hcard i))| + linear n

/-- The degree-five interpolation identity carried by the distinct
Lagrange coefficients. -/
def FiveNodeCompletionDistinctInterpolation
    (mu : Fin 5 → ℝ) (alpha h : ℝ)
    (beta : Fin 5 → ℝ) (betaAlpha : ℝ) : Prop :=
  ∀ f : ℝ[X], f.degree < (6 : WithBot ℕ) →
    f.eval h = ∑ i : Fin 5, beta i * f.eval (mu i) +
      betaAlpha * f.eval alpha

/-- The value-and-derivative interpolation identity carried by the
confluent Hermite coefficients. -/
def FiveNodeCompletionConfluentInterpolation
    (mu : Fin 5 → ℝ) (c h : ℝ)
    (beta : Fin 5 → ℝ) (kappa : ℝ) : Prop :=
  ∀ f : ℝ[X], f.degree < (6 : WithBot ℕ) →
    f.eval h = ∑ i : Fin 5, beta i * f.eval (mu i) +
      kappa * f.derivative.eval c

/-- One completely specified individual cocycle at a selected gap.
The four constructors are the distinct/confluent and right/left omitted-root
branches. Interpolation is stored even though the endpoint
contradiction only consumes its already-derived coefficient signs. -/
inductive FiveNodeCompletionRawLinearizedCocycleData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι) (ell r desired : ℝ) : Type
  | distinctRight
      (beta : Fin 5 → ℝ) (betaAlpha : ℝ)
      (halpha : r < alpha)
      (halphaNodes : ∀ i : Fin 5,
        orderedCompletionSpectrum hlam data hcard i ≠ alpha)
      (interpolation : FiveNodeCompletionDistinctInterpolation
        (orderedCompletionSpectrum hlam data hcard) alpha (lam external)
          beta betaAlpha)
      (beta_pos : ∀ i : Fin 5,
        orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
        orderedCompletionSpectrum hlam data hcard i ≠ desired →
        0 < beta i)
      (linearized :
        let theta := fiveNodeCompletionMovingPivot hlam data hcard
        ∀ᶠ n in atTop, 0 ≤
          fiveNodeCompletionRawMultiplierLinearizedIncrement
            hlam data hcard external beta
              (fun n ↦ -betaAlpha * (theta (n + 1) - theta n) /
                (alpha - theta n)) n) :
      FiveNodeCompletionRawLinearizedCocycleData
        hlam data hcard alpha external ell r desired
  | distinctLeft
      (beta : Fin 5 → ℝ) (betaAlpha : ℝ)
      (halpha : alpha < ell)
      (halphaNodes : ∀ i : Fin 5,
        orderedCompletionSpectrum hlam data hcard i ≠ alpha)
      (interpolation : FiveNodeCompletionDistinctInterpolation
        (orderedCompletionSpectrum hlam data hcard) alpha (lam external)
          beta betaAlpha)
      (beta_pos : ∀ i : Fin 5,
        orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
        orderedCompletionSpectrum hlam data hcard i ≠ desired →
        0 < beta i)
      (linearized :
        let theta := fiveNodeCompletionMovingPivot hlam data hcard
        ∀ᶠ n in atTop, 0 ≤
          fiveNodeCompletionRawMultiplierLinearizedIncrement
            hlam data hcard external beta
              (fun n ↦ betaAlpha * (theta (n + 1) - theta n) /
                (theta n - alpha)) n) :
      FiveNodeCompletionRawLinearizedCocycleData
        hlam data hcard alpha external ell r desired
  | confluentRight
      (beta : Fin 5 → ℝ) (kappa : ℝ)
      (halpha : r < alpha)
      (halphaNode : ∃ i : Fin 5,
        orderedCompletionSpectrum hlam data hcard i = alpha)
      (interpolation : FiveNodeCompletionConfluentInterpolation
        (orderedCompletionSpectrum hlam data hcard) alpha (lam external)
          beta kappa)
      (beta_pos : ∀ i : Fin 5,
        orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
        orderedCompletionSpectrum hlam data hcard i ≠ desired →
        0 < beta i)
      (linearized :
        let theta := fiveNodeCompletionMovingPivot hlam data hcard
        ∀ᶠ n in atTop, 0 ≤
          fiveNodeCompletionRawMultiplierLinearizedIncrement
            hlam data hcard external beta
              (fun n ↦ kappa * (theta (n + 1) - theta n) /
                (alpha - theta n) ^ 2) n) :
      FiveNodeCompletionRawLinearizedCocycleData
        hlam data hcard alpha external ell r desired
  | confluentLeft
      (beta : Fin 5 → ℝ) (kappa : ℝ)
      (halpha : alpha < ell)
      (halphaNode : ∃ i : Fin 5,
        orderedCompletionSpectrum hlam data hcard i = alpha)
      (interpolation : FiveNodeCompletionConfluentInterpolation
        (orderedCompletionSpectrum hlam data hcard) alpha (lam external)
          beta kappa)
      (beta_pos : ∀ i : Fin 5,
        orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
        orderedCompletionSpectrum hlam data hcard i ≠ desired →
        0 < beta i)
      (linearized :
        let theta := fiveNodeCompletionMovingPivot hlam data hcard
        ∀ᶠ n in atTop, 0 ≤
          fiveNodeCompletionRawMultiplierLinearizedIncrement
            hlam data hcard external beta
              (fun n ↦ kappa * (theta (n + 1) - theta n) /
                (alpha - theta n) ^ 2) n) :
      FiveNodeCompletionRawLinearizedCocycleData
        hlam data hcard alpha external ell r desired

/-- Turn the exact residual signed-chart datum into the summable cocycle
witness consumed by the endpoint cluster argument. -/
def FiveNodeCompletionRawLinearizedCocycleData.toSummableWitness
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (external : ι) (ell r desired : ℝ)
    (raw : FiveNodeCompletionRawLinearizedCocycleData
      hlam data hcard alpha external ell r desired)
    (hpivotIcc : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ∈ Icc ell r) :
    FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired := by
  cases raw with
  | distinctRight beta betaAlpha halpha _ _ hbeta hlinear =>
      apply fiveNodeCompletionIndividualSummableCocycleWitness_distinct_right
        hlam hblock hnonzero data hcard external ell r desired alpha betaAlpha
          beta hpivotIcc halpha hbeta
      dsimp [fiveNodeCompletionRawMultiplierLinearizedIncrement] at hlinear ⊢
      filter_upwards [hlinear] with n hn
      convert hn using 1 <;> ring
  | distinctLeft beta betaAlpha halpha _ _ hbeta hlinear =>
      apply fiveNodeCompletionIndividualSummableCocycleWitness_distinct_left
        hlam hblock hnonzero data hcard external ell r desired alpha betaAlpha
          beta hpivotIcc halpha hbeta
      simpa [fiveNodeCompletionRawMultiplierLinearizedIncrement] using hlinear
  | confluentRight beta kappa halpha _ _ hbeta hlinear =>
      apply fiveNodeCompletionIndividualSummableCocycleWitness_confluent_right
        hlam hblock hnonzero data hcard external ell r desired alpha kappa
          beta hpivotIcc halpha hbeta
      simpa [fiveNodeCompletionRawMultiplierLinearizedIncrement] using hlinear
  | confluentLeft beta kappa halpha _ _ hbeta hlinear =>
      apply fiveNodeCompletionIndividualSummableCocycleWitness_confluent_left
        hlam hblock hnonzero data hcard external ell r desired alpha kappa
          beta hpivotIcc halpha hbeta
      simpa [fiveNodeCompletionRawMultiplierLinearizedIncrement] using hlinear

/-- Residual signed-chart cocycle data for every neutral node on either
side of a selected pivot gap. -/
def FiveNodeCompletionRawLinearizedCocycleSelectionData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha ell r : ℝ) : Prop :=
  ∀ k ∈ threeStepCompletionNeutralIndices data,
    (lam k < ell → Nonempty
      (FiveNodeCompletionRawLinearizedCocycleData
        hlam data hcard alpha k ell r r)) ∧
    (r < lam k → Nonempty
      (FiveNodeCompletionRawLinearizedCocycleData
        hlam data hcard alpha k ell r ell))

/-- The endpoint-selection conclusion follows from only the signed-chart first-order inputs at the selected gap. -/
theorem fiveNodeCompletion_individualNeutralEndpointSelection_of_rawLinearizedData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha ell r : ℝ)
    (hpivotIcc : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ∈ Icc ell r)
    (hraw : FiveNodeCompletionRawLinearizedCocycleSelectionData
      hlam data hcard alpha ell r) :
    FiveNodeCompletionIndividualNeutralEndpointSelection
      hlam data hcard alpha ell r := by
  apply fiveNodeCompletion_individualNeutralEndpointSelection_of_summableCocycleWitnesses
    hlam hblock hnonzero data hcard alpha ell r hpivotIcc
  intro k hk
  constructor
  · intro hkell
    obtain ⟨raw⟩ := (hraw k hk).1 hkell
    exact ⟨raw.toSummableWitness
      hlam hblock hnonzero data hcard alpha k ell r r hpivotIcc⟩
  · intro hrk
    obtain ⟨raw⟩ := (hraw k hk).2 hrk
    exact ⟨raw.toSummableWitness
      hlam hblock hnonzero data hcard alpha k ell r ell hpivotIcc⟩

/-- Completion-level closure at one chosen positive omega point. Everything
except the two finite families of signed-chart inequalities is
discharged. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_rawLinearizedData_at_positiveOmega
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
    (hraw :
      let mu := orderedCompletionSpectrum hlam data hcard
      FiveNodeCompletionRawLinearizedCocycleSelectionData
          hlam data hcard alpha (mu 1) (mu 2) ∧
        FiveNodeCompletionRawLinearizedCocycleSelectionData
          hlam data hcard alpha (mu 2) (mu 3)) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  dsimp only at hraw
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
    have hselection :=
      fiveNodeCompletion_individualNeutralEndpointSelection_of_rawLinearizedData
        hlam hblock hnonzero data hcard alpha (mu 1) (mu 2)
          hpivotIcc hraw.1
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
    have hselection :=
      fiveNodeCompletion_individualNeutralEndpointSelection_of_rawLinearizedData
        hlam hblock hnonzero data hcard alpha (mu 2) (mu 3)
          hpivotIcc hraw.2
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

/-- Direct rigidity theorem, in the exact shape needed inside the
cardinality-five input to `RestartThreeCompletionClosure`, modulo the
neutral-empty case. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_rawLinearizedData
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
    (hraw :
      let mu := orderedCompletionSpectrum hlam data hcard
      FiveNodeCompletionRawLinearizedCocycleSelectionData
          hlam data hcard alpha (mu 1) (mu 2) ∧
        FiveNodeCompletionRawLinearizedCocycleSelectionData
          hlam data hcard alpha (mu 2) (mu 3)) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  intro honeSided w hw hwpos z hz
  have hr :=
    fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_rawLinearizedData_at_positiveOmega
      hlam hblock hnonzero data hcard hfactor hneutral hw hwpos hraw
  exact hr honeSided hw hwpos hz

end

end ProofProject
