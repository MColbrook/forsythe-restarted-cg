module

public import ProofProject.FiveNodeCompletionClusterRegularity
public import ProofProject.FiveNodeCompletionClusterTube

@[expose] public section


/-!
# Endpoint-family reduction for the five-node completion

This module isolates the exact finite alternative in the finite alternative.
Once the neutral nodes avoid the closed pivot interval, one-sidedness with
respect to the sixth completion root leaves two possible families on the
pivot side. The endpoint cocycles have only to rule out coexistence of
those two families. The surviving family then has one common conormal
sign, and the existing compact-tube argument gives the actual completion
one-crossing conclusion.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The joint regular domain is open -/

/-- The determinant/evaluation conditions used by the finite-external
joint chart form an open set.  The proof is local, since the returned-core
map is only asserted smooth on its determinant-safe domain. -/
theorem isOpen_fiveNodeExternalReturnedJointRegular
    (lam : Fin 5 → ℝ) (eta : ι → ℝ) (C0 : ℝ) :
    IsOpen {p : FiveNodeExternalReturnPoint ι |
      FiveNodeExternalReturnedJointRegular lam eta C0 p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let weightA : FiveNodeExternalReturnPoint ι → Sum (Fin 5) ι → ℝ :=
    fun q ↦ fiveNodeExternalAmbientWeight q.1 q.2
  let rawA : FiveNodeExternalReturnPoint ι → Sum (Fin 5) ι → ℝ :=
    fun q ↦ threeStepUnnormalizedNextWeight lamA (weightA q)
  let v : FiveNodeExternalReturnPoint ι → Fin 5 → ℝ :=
    fiveNodeExternalReturnedCoreRescaledJoint lam eta C0
  have hweight : ContDiffAt ℝ ⊤ weightA p := by
    simpa only [weightA] using
      (contDiff_fiveNodeExternalAmbientWeight_joint
        (κ := ι)).contDiffAt
  have hdetAcont : ContinuousAt
      (fun q ↦ (finiteMomentGram 3 lamA (weightA q)).det) p :=
    (contDiff_finiteMomentGram_det 3 lamA).continuous.continuousAt.comp
      hweight.continuousAt
  have hdetA : ∀ᶠ q in nhds p,
      (finiteMomentGram 3 lamA (weightA q)).det ≠ 0 :=
    hdetAcont.eventually_ne hp.1
  have hraw : ContDiffAt ℝ ⊤ rawA p := by
    exact (contDiffAt_threeStepUnnormalizedNextWeight lamA hp.1).comp
      p hweight
  have hdetRawCont : ContinuousAt
      (fun q ↦ (finiteMomentGram 3 lamA (rawA q)).det) p :=
    (contDiff_finiteMomentGram_det 3 lamA).continuous.continuousAt.comp
      hraw.continuousAt
  have hdetRaw : ∀ᶠ q in nhds p,
      (finiteMomentGram 3 lamA (rawA q)).det ≠ 0 :=
    hdetRawCont.eventually_ne hp.2.1
  have hv : ContDiffAt ℝ ⊤ v p := by
    simpa only [v] using
      contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
        lam eta C0 hp
  have hdetVcont : ContinuousAt
      (fun q ↦ (finiteMomentGram 3 lam (v q)).det) p :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
      hv.continuousAt
  have hdetV : ∀ᶠ q in nhds p,
      (finiteMomentGram 3 lam (v q)).det ≠ 0 :=
    hdetVcont.eventually_ne hp.2.2.1
  have heval : ∀ᶠ q in nhds p, ∀ i,
      (threeStepWeightPolynomial lam (v q)).eval (lam i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hi :=
      ((contDiffAt_threeStepWeightEval lam hp.2.2.1 (lam i)).comp
        p hv).continuousAt
    have hiValue : threeStepWeightEval lam (v p) (lam i) ≠ 0 := by
      simpa only [v, fiveNodeExternalReturnedCoreRescaledJoint,
        threeStepWeightPolynomial_eval] using hp.2.2.2 i
    have hiEventually := hi.eventually_ne hiValue
    simpa only [Function.comp_apply, threeStepWeightPolynomial_eval] using
      hiEventually
  change ∀ᶠ q in nhds p,
    FiveNodeExternalReturnedJointRegular lam eta C0 q
  filter_upwards [hdetA, hdetRaw, hdetV, heval] with q hA hRaw hV hEval
  simpa only [FiveNodeExternalReturnedJointRegular, lamA, weightA, rawA, v,
    fiveNodeExternalReturnedCoreRescaledJoint]
    using And.intro hA (And.intro hRaw (And.intro hV hEval))

/-! ## Exact family predicates -/

/-- Every signed-neutral node lies strictly outside the selected closed
pivot interval. -/
def FiveNodeCompletionNeutralAvoidsPivotInterval
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (ell r : ℝ) : Prop :=
  ∀ k ∈ threeStepCompletionNeutralIndices data,
    lam k < ell ∨ r < lam k

/-- The precise endpoint-cocycle exclusion required in the finite alternative.

If `r < alpha`, it forbids simultaneous lower-exterior (`L`) and
right-of-pivot-but-left-of-alpha (`M`) neutral nodes. If `alpha < ell`,
it forbids simultaneous left-of-pivot-but-right-of-alpha (`M`) and
upper-exterior (`R`) neutral nodes. -/
def FiveNodeCompletionNoOppositeEndpointNeutralFamilies
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (alpha ell r : ℝ) : Prop :=
  (r < alpha →
    ¬ ((∃ k ∈ threeStepCompletionNeutralIndices data, lam k < ell) ∧
      (∃ k ∈ threeStepCompletionNeutralIndices data,
        r < lam k ∧ lam k < alpha))) ∧
  (alpha < ell →
    ¬ ((∃ k ∈ threeStepCompletionNeutralIndices data,
          alpha < lam k ∧ lam k < ell) ∧
      (∃ k ∈ threeStepCompletionNeutralIndices data, r < lam k)))

/-- Finite order reduction for the boundary alternatives. No analytic or
orbit input occurs here. -/
theorem fiveNodeCompletion_neutral_all_left_or_all_right_of_oneSided_noOppositeFamilies
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    {alpha ell r : ℝ}
    (hposition : alpha < ell ∨ r < alpha)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (havoid : FiveNodeCompletionNeutralAvoidsPivotInterval data ell r)
    (hfamilies :
      FiveNodeCompletionNoOppositeEndpointNeutralFamilies
        data alpha ell r)
    (honeSided : FiveNodeCompletionNeutralIndicesOneSided data alpha) :
    (∀ k ∈ threeStepCompletionNeutralIndices data, lam k < ell) ∨
      (∀ k ∈ threeStepCompletionNeutralIndices data, r < lam k) := by
  have hone :
      (∀ k ∈ threeStepCompletionNeutralIndices data, lam k < alpha) ∨
        (∀ k ∈ threeStepCompletionNeutralIndices data, alpha < lam k) := by
    rcases honeSided with hleft | hright
    · left
      intro k hk
      apply hleft k
      simpa only [FiveNodeCompletionNeutralIndex,
        ThreeStepCompletionNeutralIndex] using
        (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
    · right
      intro k hk
      apply hright k
      simpa only [FiveNodeCompletionNeutralIndex,
        ThreeStepCompletionNeutralIndex] using
        (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
  rcases hposition with halpha | halpha
  · rcases hone with hbelow | habove
    · left
      intro k hk
      exact (hbelow k hk).trans halpha
    · by_cases hmiddle : ∃ k ∈ threeStepCompletionNeutralIndices data,
          lam k < ell
      · left
        intro k hk
        rcases havoid k hk with hkLeft | hkRight
        · exact hkLeft
        · exfalso
          apply (hfamilies.2 halpha)
          exact ⟨by
            obtain ⟨j, hj, hjLeft⟩ := hmiddle
            exact ⟨j, hj, habove j hj, hjLeft⟩,
            ⟨k, hk, hkRight⟩⟩
      · right
        intro k hk
        rcases havoid k hk with hkLeft | hkRight
        · exact False.elim (hmiddle ⟨k, hk, hkLeft⟩)
        · exact hkRight
  · rcases hone with hbelow | habove
    · by_cases hleft : ∃ k ∈ threeStepCompletionNeutralIndices data,
          lam k < ell
      · left
        intro k hk
        rcases havoid k hk with hkLeft | hkRight
        · exact hkLeft
        · exfalso
          apply (hfamilies.1 halpha)
          exact ⟨hleft, ⟨k, hk, hkRight, hbelow k hk⟩⟩
      · right
        intro k hk
        rcases havoid k hk with hkLeft | hkRight
        · exact False.elim (hleft ⟨k, hk, hkLeft⟩)
        · exact hkRight
    · right
      intro k hk
      exact halpha.trans (habove k hk)

/-! ## Conormal side law and completion consumer -/

/-- Endpoint-safe strict sign law on the whole zero-external omega
cluster set. This is the narrow analytic interface supplied by an interior
Uvarov calculation plus its endpoint continuation. -/
def FiveNodeCompletionClusterConormalSideLaw
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (ell r : ℝ) : Prop :=
  ∀ {w : Fin 5 → ℝ},
    MapClusterPt w atTop (orderedCompletionRetraction hlam data hcard) →
    ∀ k ∈ threeStepCompletionNeutralIndices data,
      (lam k < ell →
        0 < (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint
            (orderedCompletionSpectrum hlam data hcard)
            lam data.energy) (w, 0))
              (fiveNodeExternalJointDirection k)) ∧
      (r < lam k →
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint
            (orderedCompletionSpectrum hlam data hcard)
            lam data.energy) (w, 0))
              (fiveNodeExternalJointDirection k) < 0)

/-- A common side of the pivot interval plus the strict cluster conormal
law gives the orientation of the moment normal for finitely many external nodes. -/
theorem fiveNodeCompletion_momentNormalEventuallyOriented_of_clusterConormalSideLaw
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {ell r : ℝ}
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (hside :
      (∀ k ∈ threeStepCompletionNeutralIndices data, lam k < ell) ∨
        (∀ k ∈ threeStepCompletionNeutralIndices data, r < lam k))
    (hlaw : FiveNodeCompletionClusterConormalSideLaw
      hlam data hcard ell r) :
    FiveNodeCompletionMomentNormalEventuallyOriented hlam data hcard := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let U : Set (FiveNodeExternalReturnPoint ι) :=
    {p | FiveNodeExternalReturnedJointRegular mu lam data.energy p}
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_fiveNodeExternalReturnedJointRegular mu lam data.energy
  have hKU : fiveNodeCompletionZeroExternalClusterSet
      hlam data hcard ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact fiveNodeCompletion_cluster_zeroExternal_jointRegular
      hlam hblock hnonzero data hcard hw
  rcases hside with hleft | hright
  · apply fiveNodeCompletion_momentNormalEventuallyOriented_of_cluster_signs
      hlam hblock hnonzero data hcard 1 (Or.inl rfl) hneutral
      hU hKU
    · intro p hp
      exact hp
    · rintro _ ⟨w, hw, rfl⟩ k hk
      simpa only [one_mul] using (hlaw hw k hk).1 (hleft k hk)
  · apply fiveNodeCompletion_momentNormalEventuallyOriented_of_cluster_signs
      hlam hblock hnonzero data hcard (-1) (Or.inr rfl) hneutral
      hU hKU
    · intro p hp
      exact hp
    · rintro _ ⟨w, hw, rfl⟩ k hk
      have hneg := (hlaw hw k hk).2 (hright k hk)
      simpa only [neg_mul, one_mul] using (neg_pos.mpr hneg)

/-- Strong completion-level consumer. The only dynamical
premise not already discharged by the compact tube is the explicitly named
endpoint-family exclusion together with the strict endpoint continuation
of the checked conormal sign. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_endpointFamilyElimination
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha ell r : ℝ)
    (hposition : alpha < ell ∨ r < alpha)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (havoid : FiveNodeCompletionNeutralAvoidsPivotInterval data ell r)
    (hfamilies : FiveNodeCompletionNoOppositeEndpointNeutralFamilies
      data alpha ell r)
    (hlaw : FiveNodeCompletionClusterConormalSideLaw
      hlam data hcard ell r) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  apply fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_momentNormal
    hlam hblock hnonzero data hcard alpha
  intro honeSided
  apply fiveNodeCompletion_momentNormalEventuallyOriented_of_clusterConormalSideLaw
    hlam hblock hnonzero data hcard hneutral
  · exact
      fiveNodeCompletion_neutral_all_left_or_all_right_of_oneSided_noOppositeFamilies
        data hposition hneutral havoid hfamilies honeSided
  · exact hlaw

end

end ProofProject
