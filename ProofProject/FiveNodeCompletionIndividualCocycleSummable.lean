module

public import ProofProject.FiveNodeCompletionIndividualCocycleCluster
public import ProofProject.FiveNodeCompletionMovingFactorRoot
public import ProofProject.CocycleSummableContradiction

@[expose] public section


/-!
# Individual completion cocycles with summable moving-root error

The criterion is an eventually increasing logarithmic scalar.
For the actual moving factor root, a sharper and more robust interface is
available: the nonlinear root-correction error is bounded by a constant
times the square of the root shear, and those squares are summable. The
endpoint contradiction only needs a summable lower error, not termwise monotonicity.

This module repeats the cluster endpoint argument with that weaker input.
It therefore removes any need to dominate the moving-root Taylor remainder
pointwise by the radial defect.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The data for an individual cocycle whose negative increments
are bounded by a summable real sequence. -/
structure FiveNodeCompletionIndividualSummableCocycleWitness
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired : ℝ) : Type where
  beta : Fin 5 → ℝ
  theta : ℕ → ℝ
  correction : ℝ → ℝ
  theta_tracks :
    Tendsto
      (fun n ↦ theta n -
        fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds 0)
  correction_continuous :
    ∀ t ∈ Icc ell r, ContinuousAt correction t
  beta_pos_at_possible_zero :
    ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i
  error : ℕ → ℝ
  error_summable : Summable error
  eventually_increment_ge_neg_error :
    ∀ᶠ n in atTop,
      -error n ≤
        fiveNodeCompletionIndividualLogCocycle
              hlam data hcard external beta theta correction (n + 1) -
          fiveNodeCompletionIndividualLogCocycle
              hlam data hcard external beta theta correction n

private theorem tendsto_atBot_add_finset_of_atBot_or_finite_summableCocycle
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {base : ℕ → ℝ} {term : κ → ℕ → ℝ} {S : Finset κ}
    (hbase : Tendsto base atTop atBot)
    (hterm : ∀ i ∈ S,
      Tendsto (term i) atTop atBot ∨
        ∃ a : ℝ, Tendsto (term i) atTop (nhds a)) :
    Tendsto (fun n ↦ base n + ∑ i ∈ S, term i n) atTop atBot := by
  induction S using Finset.induction_on generalizing base with
  | empty => simpa using hbase
  | @insert i S hi ih =>
      have hiTerm := hterm i (Finset.mem_insert_self i S)
      have hbase' : Tendsto (fun n ↦ base n + term i n) atTop atBot := by
        rcases hiTerm with hiBot | ⟨a, hiFinite⟩
        · exact hbase.atBot_add_atBot hiBot
        · exact hbase.atBot_add hiFinite
      have htail := ih hbase'
        (fun j hj ↦ hterm j (Finset.mem_insert_of_mem hj))
      simpa [Finset.sum_insert hi, add_assoc] using htail

/-- A summably almost-increasing individual cocycle forces the same endpoint
as the increasing cocycle. -/
theorem fiveNodeCompletion_clusterPivot_eq_of_individualSummableCocycleWitness
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    {ell r desired : ℝ}
    (hpivotIcc : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ∈ Icc ell r)
    (witness : FiveNodeCompletionIndividualSummableCocycleWitness
      hlam data hcard external ell r desired)
    {w : Fin 5 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    fiveNodeCompletionRecoveryPivot hlam data hcard w = desired := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let W : ℕ → Fin 5 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  let pivot : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCompletionRecoveryPivot hlam data hcard
  let J : ℕ → ℝ := fun n ↦
    fiveNodeCompletionIndividualLogCocycle hlam data hcard external
      witness.beta witness.theta witness.correction n
  by_contra hneDesired
  have hpivotGap : pivot w ∈ Icc ell r := hpivotIcc hw
  obtain ⟨phi, hphi, hwSub⟩ := hw.tendsto_subseq
  have hpivotSub : Tendsto (fun n ↦ pivot (W (phi n))) atTop
      (nhds (pivot w)) := by
    simpa [pivot, W] using
      tendsto_fiveNodeCompletionRecoveryPivot
        hlam data hcard hwSub
  have htrackSub : Tendsto
      (fun n ↦ witness.theta (phi n) - pivot (W (phi n)))
      atTop (nhds 0) := by
    simpa [pivot, W, Function.comp_def] using
      witness.theta_tracks.comp hphi.tendsto_atTop
  have hthetaSub : Tendsto (fun n ↦ witness.theta (phi n)) atTop
      (nhds (pivot w)) := by
    have hadd := htrackSub.add hpivotSub
    simpa only [sub_add_cancel, zero_add] using hadd
  have hcorrectionSub : Tendsto
      (fun n ↦ witness.correction (witness.theta (phi n))) atTop
      (nhds (witness.correction (pivot w))) :=
    (witness.correction_continuous (pivot w) hpivotGap).tendsto.comp
      hthetaSub
  have hneutralLimit :
      threeStepLimitEval data.cEven (lam external) *
          threeStepLimitEval data.cOdd (lam external) = -data.energy := by
    simpa [ThreeStepCompletionNeutralIndex] using hneutral
  have hnotCompletionLimit :
      threeStepLimitEval data.cEven (lam external) *
          threeStepLimitEval data.cOdd (lam external) ≠ data.energy := by
    rw [hneutralLimit]
    linarith [data.energy_pos]
  have hextSummable : Summable
      (fun n ↦ spectralWeight (y (2 * n)) external) :=
    threeStepOrbit_external_even_weight_summable
      hblock data.even_products data.energy_tendsto external
        hnotCompletionLimit
  have hextZero : Tendsto
      (fun n ↦ spectralWeight (y (2 * phi n)) external)
      atTop (nhds 0) :=
    hextSummable.tendsto_atTop_zero.comp hphi.tendsto_atTop
  have hextLog : Tendsto
      (fun n ↦ Real.log (spectralWeight (y (2 * phi n)) external))
      atTop atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hextZero,
      Eventually.of_forall fun n ↦
        sq_pos_of_ne_zero (hnonzero (2 * phi n) external)⟩
  have hwNonneg : ∀ i, 0 ≤ w i :=
    (fiveNodeCompletion_cluster_mem_stdSimplex
      hlam hnonzero data hcard hw).1
  have hrec := orderedCompletionRetraction_mapClusterPt_recovery
    hlam hblock data hcard hw
  have hzeroPivot (i : Fin 5) (hi : w i = 0) : pivot w = mu i := by
    have h := hrec i
    rw [hi, zero_mul] at h
    have hcoefficient : data.energy * fiveNodeNodalWeight mu i ≠ 0 :=
      mul_ne_zero data.energy_pos.ne'
        (fiveNode_nodalWeight_ne_zero
          (orderedCompletionSpectrum_strictMono hlam data hcard).injective i)
    have hgap : mu i - pivot w = 0 := by
      exact (mul_eq_zero.mp h.symm).resolve_left hcoefficient
    linarith
  have hcoreTerm (i : Fin 5) :
      Tendsto
          (fun n ↦ witness.beta i * Real.log (W (phi n) i))
          atTop atBot ∨
        ∃ a : ℝ, Tendsto
          (fun n ↦ witness.beta i * Real.log (W (phi n) i))
          atTop (nhds a) := by
    have hiSub : Tendsto (fun n ↦ W (phi n) i) atTop (nhds (w i)) :=
      tendsto_pi_nhds.1 hwSub i
    by_cases hiZero : w i = 0
    · left
      have hpivotNode := hzeroPivot i hiZero
      have hmuGap : mu i ∈ Icc ell r := by
        simpa [hpivotNode] using hpivotGap
      have hmuDesired : mu i ≠ desired := by
        intro heq
        have hp : pivot w = desired := hpivotNode.trans heq
        exact hneDesired (by simpa [pivot] using hp)
      have hbetaPos : 0 < witness.beta i :=
        witness.beta_pos_at_possible_zero i hmuGap hmuDesired
      have hlog : Tendsto (fun n ↦ Real.log (W (phi n) i))
          atTop atBot := by
        apply Real.tendsto_log_nhdsGT_zero.comp
        exact tendsto_nhdsWithin_iff.mpr ⟨by simpa [hiZero] using hiSub,
          Eventually.of_forall fun n ↦
            data.ordered_retraction_pos_of_spectralWeight_ne_zero
              hlam (fun m j ↦ by
                change y m j ^ 2 ≠ 0
                exact pow_ne_zero 2 (hnonzero m j))
                hcard (phi n) i⟩
      exact hlog.const_mul_atBot hbetaPos
    · right
      have hiPos : 0 < w i := lt_of_le_of_ne (hwNonneg i) (Ne.symm hiZero)
      refine ⟨witness.beta i * Real.log (w i), ?_⟩
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log hiPos.ne').tendsto.comp hiSub)
  have hbaseCore : Tendsto
      (fun n ↦ Real.log (spectralWeight (y (2 * phi n)) external) +
        ∑ i : Fin 5, witness.beta i * Real.log (W (phi n) i))
      atTop atBot := by
    exact tendsto_atBot_add_finset_of_atBot_or_finite_summableCocycle
      (S := Finset.univ) hextLog (fun i _ ↦ hcoreTerm i)
  have hbot : Tendsto (fun n ↦ J (phi n)) atTop atBot := by
    have h := hbaseCore.atBot_add hcorrectionSub
    simpa [J, W, fiveNodeCompletionIndividualLogCocycle,
      Function.comp_def, add_assoc] using h
  have hlower : ∀ᶠ n in atTop,
      -witness.error n ≤ J (n + 1) - J n := by
    simpa [J] using witness.eventually_increment_ge_neg_error
  exact
    false_of_eventually_increment_ge_neg_summable_and_subseq_tendsto_atBot
      witness.error_summable hlower hphi hbot

/-- Summable-cocycle witnesses for every neutral node on either side of one
selected pivot gap. -/
def FiveNodeCompletionIndividualSummableCocycleSelectionWitnesses
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (ell r : ℝ) : Prop :=
  ∀ k ∈ threeStepCompletionNeutralIndices data,
    (lam k < ell → Nonempty
      (FiveNodeCompletionIndividualSummableCocycleWitness
        hlam data hcard k ell r r)) ∧
    (r < lam k → Nonempty
      (FiveNodeCompletionIndividualSummableCocycleWitness
        hlam data hcard k ell r ell))

/-- The endpoint-selection predicate follows from summably controlled
individual cocycles. -/
theorem fiveNodeCompletion_individualNeutralEndpointSelection_of_summableCocycleWitnesses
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
    (hwitness : FiveNodeCompletionIndividualSummableCocycleSelectionWitnesses
      hlam data hcard ell r) :
    FiveNodeCompletionIndividualNeutralEndpointSelection
      hlam data hcard alpha ell r := by
  constructor
  · intro _hrAlpha _hallLeft k hk
    have hkNeutral : ThreeStepCompletionNeutralIndex data k :=
      (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
    constructor
    · intro hkell w hw
      obtain ⟨witness⟩ := (hwitness k hk).1 hkell
      exact fiveNodeCompletion_clusterPivot_eq_of_individualSummableCocycleWitness
        hlam hblock hnonzero data hcard hkNeutral hpivotIcc witness hw
    · intro hrk w hw
      obtain ⟨witness⟩ := (hwitness k hk).2 hrk
      exact fiveNodeCompletion_clusterPivot_eq_of_individualSummableCocycleWitness
        hlam hblock hnonzero data hcard hkNeutral hpivotIcc witness hw
  · intro _hAlphaEll _hallRight k hk
    have hkNeutral : ThreeStepCompletionNeutralIndex data k :=
      (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
    constructor
    · intro hkell w hw
      obtain ⟨witness⟩ := (hwitness k hk).1 hkell
      exact fiveNodeCompletion_clusterPivot_eq_of_individualSummableCocycleWitness
        hlam hblock hnonzero data hcard hkNeutral hpivotIcc witness hw
    · intro hrk w hw
      obtain ⟨witness⟩ := (hwitness k hk).2 hrk
      exact fiveNodeCompletion_clusterPivot_eq_of_individualSummableCocycleWitness
        hlam hblock hnonzero data hcard hkNeutral hpivotIcc witness hw

/-- Completion-level closure from summably controlled individual cocycles.
This is the direct analogue of the existing literal-monotonicity consumer. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_individualSummableCocycleWitnesses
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
    (hwitness :
      let mu := orderedCompletionSpectrum hlam data hcard
      FiveNodeCompletionIndividualSummableCocycleSelectionWitnesses
          hlam data hcard (mu 1) (mu 2) ∧
        FiveNodeCompletionIndividualSummableCocycleSelectionWitnesses
          hlam data hcard (mu 2) (mu 3)) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  dsimp only at hwitness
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
      fiveNodeCompletion_individualNeutralEndpointSelection_of_summableCocycleWitnesses
        hlam hblock hnonzero data hcard alpha (mu 1) (mu 2)
          hpivotIcc hwitness.1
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
      fiveNodeCompletion_individualNeutralEndpointSelection_of_summableCocycleWitnesses
        hlam hblock hnonzero data hcard alpha (mu 2) (mu 3)
          hpivotIcc hwitness.2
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

end

end ProofProject
