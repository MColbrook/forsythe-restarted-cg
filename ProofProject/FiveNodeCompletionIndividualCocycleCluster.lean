module

public import ProofProject.FiveNodeCompletionEndpointFamilyCocycle
public import ProofProject.ThreeStepCompletionRetractionPositive
public import ProofProject.CocycleContradiction

@[expose] public section


/-!
# The individual five-node cocycle: cluster contradiction

This module contains the order/topology part of the five-node estimates. It does
not assume the desired endpoint conclusion. Instead it asks for exactly
the output of the distinct or confluent local cocycle calculation: a
moving pivot tracking the affine recovered pivot, fixed core exponents, a
gap correction continuous on the selected closed pivot interval, and an
eventually nonnegative logarithmic increment.

The theorem below proves that this data forces every completion cluster
pivot to the endpoint at which the cocycle does not vanish. Thus the only
remaining input is the uniform estimate producing the
eventual-increment field.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized-core version of one individual logarithmic cocycle.
The external coordinate is kept in the original ambient squared weight;
the five retained coordinates use the ordered completion retraction. -/
def fiveNodeCompletionIndividualLogCocycle
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ)
    (theta : ℕ → ℝ) (correction : ℝ → ℝ) (n : ℕ) : ℝ :=
  Real.log (spectralWeight (y (2 * n)) external) +
    ∑ i : Fin 5, beta i *
      Real.log (orderedCompletionRetraction hlam data hcard n i) +
    correction (theta n)

/-- The precise interface supplied by an individual distinct or
confluent cocycle estimate on one selected pivot gap.

`theta_tracks` permits the cocycle to use the moving factor root,
while the endpoint conclusion is expressed using the affine recovery pivot.
The exponent condition is required only at a completion node which can
vanish in the selected interval away from `desired`. -/
structure FiveNodeCompletionIndividualCocycleWitness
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
  eventually_nonneg_increment :
    ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionIndividualLogCocycle
            hlam data hcard external beta theta correction (n + 1) -
          fiveNodeCompletionIndividualLogCocycle
            hlam data hcard external beta theta correction n

private theorem tendsto_atBot_add_finset_of_atBot_or_finite_individual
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

/-- Five-node estimates after the local cocycle estimate: an individual
eventually increasing cocycle forces every cluster pivot to its prescribed
endpoint.

The hypothesis `hpivotIcc` is the fixed-pair branch information furnished
by the positive omega point. No recurrence, subsequence, positivity, or
endpoint-deletion assumption is hidden: those are all discharged in the
proof from the exact orbit and completion data. -/
theorem fiveNodeCompletion_clusterPivot_eq_of_individualCocycleWitness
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
    (witness : FiveNodeCompletionIndividualCocycleWitness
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
    have hcoefficient :
        data.energy * fiveNodeNodalWeight mu i ≠ 0 :=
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
    exact tendsto_atBot_add_finset_of_atBot_or_finite_individual
      (S := Finset.univ) hextLog (fun i _ ↦ hcoreTerm i)
  have hbot : Tendsto (fun n ↦ J (phi n)) atTop atBot := by
    have h := hbaseCore.atBot_add hcorrectionSub
    simpa [J, W, fiveNodeCompletionIndividualLogCocycle,
      Function.comp_def, add_assoc] using h
  have hmono : ∀ᶠ n in atTop, 0 ≤ J (n + 1) - J n := by
    simpa [J] using witness.eventually_nonneg_increment
  exact false_of_eventually_nonneg_increment_and_subseq_tendsto_atBot
    hmono hphi hbot

/-- A positive omega point supplies not only the selected endpoint conormal
law but also the closed pivot interval containing the recovery pivot of
every completion cluster point.  This is the exact compact domain on which
the individual distinct/confluent correction must be controlled. -/
theorem fiveNodeCompletion_exists_selectedCocycleGap_of_positiveOmega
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
    let mu := orderedCompletionSpectrum hlam data hcard
    ∃ ell r : ℝ,
      ((ell = mu 1 ∧ r = mu 2 ∧ r < alpha) ∨
        (ell = mu 2 ∧ r = mu 3 ∧ alpha < ell)) ∧
      (∀ {w : Fin 5 → ℝ},
        MapClusterPt w atTop
            (orderedCompletionRetraction hlam data hcard) →
          fiveNodeCompletionRecoveryPivot hlam data hcard w ∈ Icc ell r) ∧
      FiveNodeCompletionClusterConormalSideLaw
        hlam data hcard ell r := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfactorOrdered : P * Q - C data.energy =
      Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [P, Q, threeStepCompletionPolynomial, hnodal] using hfactor
  obtain ⟨theta₀, htheta₀, horder, hrec₀⟩ :=
    fiveNodeCompletion_positiveOmega_fixedPairOrder
      hlam hblock hnonzero data hcard hfactorOrdered hw₀Cluster hw₀pos
  have hselected :=
    fiveNodeCompletion_exists_clusterConormalSideLaw_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
  dsimp only at hselected
  obtain ⟨ell, r, hbranch, hlaw⟩ := hselected
  have hclusterRec {w : Fin 5 → ℝ}
      (hw : MapClusterPt w atTop
        (orderedCompletionRetraction hlam data hcard)) :
      (∀ i, 0 ≤ w i) ∧
      ∀ i, w i = fiveNodeNodalWeight mu i *
        (mu i - fiveNodeCompletionRecoveryPivot hlam data hcard w) *
          Q.eval (mu i) := by
    obtain ⟨hwNonneg, _hdetP, _hPcanonical, _henergy,
        _hdetRaw, _hQcanonical, hprod⟩ :=
      fiveNodeCompletion_cluster_fixedPairRegularData
        hlam hblock hnonzero data hcard hw
    have hraw : ∀ i,
        w i * P.eval (mu i) =
          data.energy * fiveNodeNodalWeight mu i *
            (mu i - fiveNodeCompletionRecoveryPivot hlam data hcard w) := by
      intro i
      simpa [P, mu, threeStepLimitPolynomial_eval] using
        orderedCompletionRetraction_mapClusterPt_recovery
          hlam hblock data hcard hw i
    exact ⟨hwNonneg,
      fiveNode_fixedPair_recovery_of_raw data.energy_pos hraw hprod⟩
  cases horder with
  | lower hthetaLeft hthetaRight halphaLeft _halphaRight =>
      rcases hbranch with hLower | hUpper
      · rcases hLower with ⟨rfl, rfl, halpha⟩
        refine ⟨mu 1, mu 2, Or.inl ⟨rfl, rfl, halpha⟩, ?_, hlaw⟩
        intro w hw
        obtain ⟨hwNonneg, hrec⟩ := hclusterRec hw
        exact fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
          hwNonneg hw₀pos ⟨hthetaLeft, hthetaRight⟩ hrec hrec₀
      · rcases hUpper with ⟨_hell, _hr, hAlphaMu2⟩
        exfalso
        linarith
  | upper hthetaLeft hthetaRight _halphaLeft halphaRight =>
      rcases hbranch with hLower | hUpper
      · rcases hLower with ⟨_hell, _hr, hMu2Alpha⟩
        exfalso
        linarith
      · rcases hUpper with ⟨rfl, rfl, halpha⟩
        refine ⟨mu 2, mu 3, Or.inr ⟨rfl, rfl, halpha⟩, ?_, hlaw⟩
        intro w hw
        obtain ⟨hwNonneg, hrec⟩ := hclusterRec hw
        exact fiveNode_recoveredPivot_mem_upper_Icc_of_positive_reference
          hwNonneg hw₀pos ⟨hthetaLeft, hthetaRight⟩ hrec hrec₀

/-- One individual cocycle witness for every neutral node on either exterior
side of a selected pivot interval. The desired endpoint is the opposite
one, exactly. -/
def FiveNodeCompletionIndividualCocycleSelectionWitnesses
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (ell r : ℝ) : Prop :=
  ∀ k ∈ threeStepCompletionNeutralIndices data,
    (lam k < ell → Nonempty
      (FiveNodeCompletionIndividualCocycleWitness
        hlam data hcard k ell r r)) ∧
    (r < lam k → Nonempty
      (FiveNodeCompletionIndividualCocycleWitness
        hlam data hcard k ell r ell))

/-- The exact endpoint-selection predicate follows from the individual
cocycle witnesses. Notice that the hypotheses about which side of
`alpha` contains all neutral nodes are not used here: they are needed only
upstream to establish the favourable sign in the increment. -/
theorem fiveNodeCompletion_individualNeutralEndpointSelection_of_cocycleWitnesses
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
    (hwitness : FiveNodeCompletionIndividualCocycleSelectionWitnesses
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
      exact fiveNodeCompletion_clusterPivot_eq_of_individualCocycleWitness
        hlam hblock hnonzero data hcard hkNeutral hpivotIcc witness hw
    · intro hrk w hw
      obtain ⟨witness⟩ := (hwitness k hk).2 hrk
      exact fiveNodeCompletion_clusterPivot_eq_of_individualCocycleWitness
        hlam hblock hnonzero data hcard hkNeutral hpivotIcc witness hw
  · intro _hAlphaEll _hallRight k hk
    have hkNeutral : ThreeStepCompletionNeutralIndex data k :=
      (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
    constructor
    · intro hkell w hw
      obtain ⟨witness⟩ := (hwitness k hk).1 hkell
      exact fiveNodeCompletion_clusterPivot_eq_of_individualCocycleWitness
        hlam hblock hnonzero data hcard hkNeutral hpivotIcc witness hw
    · intro hrk w hw
      obtain ⟨witness⟩ := (hwitness k hk).2 hrk
      exact fiveNodeCompletion_clusterPivot_eq_of_individualCocycleWitness
        hlam hblock hnonzero data hcard hkNeutral hpivotIcc witness hw

/-- Completion-level closure from the two possible families of individual
cocycle witnesses. Everything after the uniform estimates is
proved here, including selection of the active pivot gap. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_individualCocycleWitnesses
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
    (hwitness :
      let mu := orderedCompletionSpectrum hlam data hcard
      FiveNodeCompletionIndividualCocycleSelectionWitnesses
          hlam data hcard (mu 1) (mu 2) ∧
        FiveNodeCompletionIndividualCocycleSelectionWitnesses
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
      hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
  dsimp only at hselected
  obtain ⟨ell, r, hbranch, hpivotIcc, hlaw⟩ := hselected
  rcases hbranch with hLower | hUpper
  · rcases hLower with ⟨rfl, rfl, halpha⟩
    have hselection :=
      fiveNodeCompletion_individualNeutralEndpointSelection_of_cocycleWitnesses
        hlam hblock hnonzero data hcard alpha (mu 1) (mu 2)
          hpivotIcc hwitness.1
    have hellr : mu 1 < mu 2 := hstrict (by decide)
    have hfamilies :=
      fiveNodeCompletion_noOppositeEndpointNeutralFamilies_of_individualSelection
        hlam hblock hnonzero data hcard hellr hfactor hw₀Cluster hw₀pos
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
      fiveNodeCompletion_individualNeutralEndpointSelection_of_cocycleWitnesses
        hlam hblock hnonzero data hcard alpha (mu 2) (mu 3)
          hpivotIcc hwitness.2
    have hellr : mu 2 < mu 3 := hstrict (by decide)
    have hfamilies :=
      fiveNodeCompletion_noOppositeEndpointNeutralFamilies_of_individualSelection
        hlam hblock hnonzero data hcard hellr hfactor hw₀Cluster hw₀pos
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
