module

public import ProofProject.SixNodeCompletionExternalMovingRootClusterTube

@[expose] public section


/-!
# Endpoint-conormal interface for six-node moving-root completion returns

The interior calculation gives strict external-coordinate signs at a
positive six-node fixed state. A completion cluster may lie on a root face,
so the analytic statement actually needed by the compact continuation is the
same strict sign on the endpoint-inclusive zero-external cluster set.

This module treats that endpoint statement and removes all open-neighbourhood,
tube, and coordinate-box bookkeeping from its completion-level consumers.
The regular locus is proved open directly from the determinant formulas. The
only remaining analytic premise is therefore the endpoint-safe conormal law
itself; it is the exact six-node analogue of the endpoint continuation used on
the adjacent five-node stratum.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Openness of the moving-root regular locus -/

/-- All determinant and separated-root conditions defining the moving-root return form an open set. This lets pointwise regularity on a
compact cluster set replace a separately supplied regular neighbourhood. -/
theorem isOpen_sixNodeExternalReturnedMovingRootRegular
    (lam : Fin 6 → ℝ) (eta : ι → ℝ)
    (hlam : Function.Injective lam) :
    IsOpen {p : SixNodeExternalReturnPoint ι |
      SixNodeExternalReturnedMovingRootRegular lam eta p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let lamA := sixNodeExternalAmbientSpectrum lam eta
  let weightA : SixNodeExternalReturnPoint ι → Sum (Fin 6) ι → ℝ :=
    fun q ↦ sixNodeExternalAmbientWeight q.1.1 q.2
  let rawA : SixNodeExternalReturnPoint ι → Sum (Fin 6) ι → ℝ :=
    fun q ↦ threeStepUnnormalizedNextWeight lamA (weightA q)
  let v : SixNodeExternalReturnPoint ι → Fin 6 → ℝ :=
    sixNodeExternalReturnedCoreJointChart lam eta
  let Tv : SixNodeExternalReturnPoint ι → Fin 6 → ℝ :=
    fun q ↦ threeStepWeightMap lam (v q)
  let Kc : SixNodeExternalReturnPoint ι → Fin 2 → ℝ :=
    sixNodeExternalReturnedQuadraticCoefficientsJoint lam eta
  have hbase : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnPoint ι ↦ q.1.1) p := by
    fun_prop
  have hweight : ContDiffAt ℝ ⊤ weightA p := by
    have hpair : ContDiffAt ℝ ⊤
        (fun q : SixNodeExternalReturnPoint ι ↦ (q.1.1, q.2)) p := by
      fun_prop
    simpa [weightA, Function.comp_def] using
      contDiff_sixNodeExternalAmbientWeight_joint.contDiffAt.comp p hpair
  have hraw : ContDiffAt ℝ ⊤ rawA p := by
    exact (contDiffAt_threeStepUnnormalizedNextWeight lamA hp.1.2.2.1).comp
      p hweight
  have hv : ContDiffAt ℝ ⊤ v p := by
    simpa only [v] using
      contDiffAt_sixNodeExternalReturnedCoreJointChart lam eta hp.1
  have hTv : ContDiffAt ℝ ⊤ Tv p := by
    exact (contDiffAt_threeStepWeightMap lam
      hp.1.2.2.2.2.1 hp.1.2.2.2.2.2.1).comp p hv
  have hKc : ContDiffAt ℝ ⊤ Kc p := by
    rw [contDiffAt_pi]
    intro j
    simpa [Kc, sixNodeExternalReturnedQuadraticCoefficientsJoint,
      sixNodeExplicitRecoveredQuadraticCoefficients, Function.comp_def] using
      (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
        (lam := lam) (w := v p) hlam hp.1.2.2.2.2.1
          hp.1.2.2.2.2.2.1 (j : ℕ)).comp p hv
  have hbaseDet : ContinuousAt
      (fun q : SixNodeExternalReturnPoint ι ↦
        (finiteMomentGram 3 lam q.1.1).det) p :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
      hbase.continuousAt
  have hbaseEnergy : ContinuousAt
      (fun q : SixNodeExternalReturnPoint ι ↦
        threeStepWeightEnergy lam q.1.1) p :=
    by
      have houter : ContDiffAt ℝ ⊤
          (fun w : Fin 6 → ℝ ↦ threeStepWeightEnergy lam w) p.1.1 :=
        contDiffAt_threeStepWeightEnergy lam hp.1.1
      simpa [Function.comp_def] using (houter.comp p hbase).continuousAt
  have hambDet : ContinuousAt
      (fun q : SixNodeExternalReturnPoint ι ↦
        (finiteMomentGram 3 lamA (weightA q)).det) p :=
    (contDiff_finiteMomentGram_det 3 lamA).continuous.continuousAt.comp
      hweight.continuousAt
  have hrawDet : ContinuousAt
      (fun q : SixNodeExternalReturnPoint ι ↦
        (finiteMomentGram 3 lamA (rawA q)).det) p :=
    (contDiff_finiteMomentGram_det 3 lamA).continuous.continuousAt.comp
      hraw.continuousAt
  have hvDet : ContinuousAt
      (fun q : SixNodeExternalReturnPoint ι ↦
        (finiteMomentGram 3 lam (v q)).det) p :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
      hv.continuousAt
  have hvEnergy : ContinuousAt
      (fun q : SixNodeExternalReturnPoint ι ↦
        threeStepWeightEnergy lam (v q)) p :=
    by
      have houter : ContDiffAt ℝ ⊤
          (fun w : Fin 6 → ℝ ↦ threeStepWeightEnergy lam w) (v p) :=
        contDiffAt_threeStepWeightEnergy lam hp.1.2.2.2.2.1
      simpa [Function.comp_def] using (houter.comp p hv).continuousAt
  have hTvDet : ContinuousAt
      (fun q : SixNodeExternalReturnPoint ι ↦
        (finiteMomentGram 3 lam (Tv q)).det) p :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
      hTv.continuousAt
  have hdisc : ContinuousAt
      (fun q : SixNodeExternalReturnPoint ι ↦
        sixNodeQuadraticDiscriminant (Kc q)) p := by
    have hd : ContDiffAt ℝ ⊤
        (fun q : SixNodeExternalReturnPoint ι ↦
          sixNodeQuadraticDiscriminant (Kc q)) p := by
      unfold sixNodeQuadraticDiscriminant
      fun_prop
    exact hd.continuousAt
  have eBaseDet := hbaseDet.eventually_ne hp.1.1
  have eBaseEnergy := hbaseEnergy.eventually_ne hp.1.2.1
  have eAmbDet := hambDet.eventually_ne hp.1.2.2.1
  have eRawDet := hrawDet.eventually_ne hp.1.2.2.2.1
  have eVDet := hvDet.eventually_ne hp.1.2.2.2.2.1
  have eVEnergy := hvEnergy.eventually_ne hp.1.2.2.2.2.2.1
  have eTvDet := hTvDet.eventually_ne hp.1.2.2.2.2.2.2
  have eDisc := hdisc.eventually_ne hp.2
  change ∀ᶠ q in nhds p,
    SixNodeExternalReturnedMovingRootRegular lam eta q
  filter_upwards [eBaseDet, eBaseEnergy, eAmbDet, eRawDet, eVDet,
      eVEnergy, eTvDet, eDisc] with q h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, h7⟩

/-! ## Closed-rectangle information for cluster endpoints -/

/-- Every core/endpoint cluster point remains in the same closed simplex
and endpoint interval as the sequence which generates it. -/
theorem sixNodeCompletionReturnBaseClusterSet_subset_rectangle
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (t : ℕ → ℝ)
    {a b : ℝ} (ht : ∀ n, t n ∈ Icc a b) :
    sixNodeCompletionReturnBaseClusterSet hlam data hcard N t ⊆
      stdSimplex ℝ (Fin 6) ×ˢ Icc a b := by
  intro p hp
  apply ((isClosed_stdSimplex ℝ (Fin 6)).prod isClosed_Icc)
    |>.mem_of_mapClusterPt hp
  exact Filter.Eventually.of_forall fun n ↦ ⟨
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) (N + n), ht n⟩

/-! ## The endpoint-safe conormal laws -/

/-- Exact six-node lower endpoint continuation required after the normal derivative.
It asserts regularity at every possibly boundary cluster point and retains
the strict right-of-root sign of the neutral coordinate derivative. -/
def SixNodeCompletionLowerMovingClusterConormalLaw
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (rho : ℕ → ℝ) : Prop :=
  ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
      hlam data hcard N rho,
    SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam data hcard) lam p ∧
      ∀ k ∈ threeStepCompletionNeutralIndices data,
        p.1.2 < lam k →
          0 < (fderiv ℝ
            (sixNodeExternalReturnedMovingLowerNormalJoint
              (orderedCompletionSpectrum hlam data hcard) lam) p)
                (sixNodeExternalJointDirection k)

/-- Reflected upper endpoint continuation: a neutral node strictly to the
left of the upper root has a strictly positive upper response. -/
def SixNodeCompletionUpperMovingClusterConormalLaw
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (sigma : ℕ → ℝ) : Prop :=
  ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
      hlam data hcard N sigma,
    SixNodeExternalReturnedMovingRootRegular
        (orderedCompletionSpectrum hlam data hcard) lam p ∧
      ∀ k ∈ threeStepCompletionNeutralIndices data,
        lam k < p.1.2 →
          0 < (fderiv ℝ
            (sixNodeExternalReturnedMovingUpperNormalJoint
              (orderedCompletionSpectrum hlam data hcard) lam) p)
                (sixNodeExternalJointDirection k)

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {completion : ThreeStepCompletionData lam y}
  {hcard : completion.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
  {factorData : SixNodePseudoOrbitFactorSequenceData
    (orderedCompletionSpectrum hlam completion hcard)
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
    rho sigma rhoReturn sigmaReturn}

/-- Lower one crossing from the endpoint conormal law.  The side hypothesis
is stated at the fixed outer endpoint `mu 2`, so it automatically applies to
every lower-root cluster value in the closed interval. -/
theorem eventually_oneSided_lowerIncoming_of_completion_movingConormalLaw
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    (hlaw : SixNodeCompletionLowerMovingClusterConormalLaw
      hlam completion hcard N rho)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n) :
    (∀ᶠ n in atTop, 0 ≤ factorData.lowerIncomingNormal n) ∨
      (∀ᶠ n in atTop, factorData.lowerIncomingNormal n ≤ 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N rho
  let U : Set (SixNodeExternalReturnPoint ι) :=
    {p | SixNodeExternalReturnedMovingRootRegular mu lam p}
  have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_sixNodeExternalReturnedMovingRootRegular mu lam
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective
  have hKU : K ⊆ U := by
    intro p hp
    exact (hlaw p hp).1
  apply factorData.eventually_oneSided_lowerIncoming_of_completion_movingClusterSigns
    hblock hnonzero hneutral hcoreForward hU hKU
  · intro p hp
    exact hp
  · intro p hp k hk
    obtain ⟨q, hq, rfl⟩ := hp
    have hrect := sixNodeCompletionReturnBaseClusterSet_subset_rectangle
      hlam hnonzero completion hcard N rho hrho hq
    exact (hlaw (q, 0) ⟨q, hq, rfl⟩).2 k hk
      (hrect.2.2.trans_lt (hside k hk))

/-- Reflected upper one crossing.  Here all selected neutral nodes lie to
the left of the fixed inner endpoint `mu 3`. -/
theorem eventually_oneSided_upperIncoming_of_completion_movingConormalLaw
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    (hlaw : SixNodeCompletionUpperMovingClusterConormalLaw
      hlam completion hcard N sigma)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n) :
    (∀ᶠ n in atTop, 0 ≤ factorData.upperIncomingNormal n) ∨
      (∀ᶠ n in atTop, factorData.upperIncomingNormal n ≤ 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let K := sixNodeCompletionZeroExternalMovingClusterSet
    hlam completion hcard N sigma
  let U : Set (SixNodeExternalReturnPoint ι) :=
    {p | SixNodeExternalReturnedMovingRootRegular mu lam p}
  have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_sixNodeExternalReturnedMovingRootRegular mu lam
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective
  have hKU : K ⊆ U := by
    intro p hp
    exact (hlaw p hp).1
  apply factorData.eventually_oneSided_upperIncoming_of_completion_movingClusterSigns
    hblock hnonzero hneutral hcoreForward hU hKU
  · intro p hp
    exact hp
  · intro p hp k hk
    obtain ⟨q, hq, rfl⟩ := hp
    have hrect := sixNodeCompletionReturnBaseClusterSet_subset_rectangle
      hlam hnonzero completion hcard N sigma hsigma hq
    exact (hlaw (q, 0) ⟨q, hq, rfl⟩).2 k hk
      ((hside k hk).trans_le hrect.2.1)

/-! ## Maximal componentwise convergence wrappers -/

/-- Lower-root convergence with all regular-neighbourhood, compact-tube,
finite-mass, stable-absorption, and coordinate-box premises discharged. -/
theorem lowerRoot_tendsto_of_completion_movingConormalLaw
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    (hlaw : SixNodeCompletionLowerMovingClusterConormalLaw
      hlam completion hcard N rho)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.lowerIncomingNormal n →
        0 ≤ factorData.lowerReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|)) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      ∃ rhoStar : ℝ,
        rhoStar ∈ Icc
          (orderedCompletionSpectrum hlam completion hcard 1)
          (orderedCompletionSpectrum hlam completion hcard 2) ∧
        Tendsto rho atTop (nhds rhoStar) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let U : Set (SixNodeExternalReturnPoint ι) :=
    {p | SixNodeExternalReturnedMovingRootRegular mu lam p}
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_sixNodeExternalReturnedMovingRootRegular mu lam
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective
  have hKU : sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N rho ⊆ U := by
    intro p hp
    exact (hlaw p hp).1
  apply factorData.lowerRoot_tendsto_of_completion_movingClusterSigns
    hblock hnonzero hneutral hcoreForward uniform hU hKU
  · intro p hp
    exact hp
  · intro p hp k hk
    obtain ⟨q, hq, rfl⟩ := hp
    have hrho (n : ℕ) : rho n ∈ Icc (mu 1) (mu 2) :=
      ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
    have hrect := sixNodeCompletionReturnBaseClusterSet_subset_rectangle
      hlam hnonzero completion hcard N rho hrho hq
    exact (hlaw (q, 0) ⟨q, hq, rfl⟩).2 k hk
      (hrect.2.2.trans_lt (hside k hk))
  · exact hrootRho

/-- Upper-root analogue of the preceding maximal closure theorem. -/
theorem upperRoot_tendsto_of_completion_movingConormalLaw
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    (hlaw : SixNodeCompletionUpperMovingClusterConormalLaw
      hlam completion hcard N sigma)
    (hcoreForward : ∀ᶠ n in atTop,
      0 ≤ factorData.upperIncomingNormal n →
        0 ≤ factorData.upperReturnedNormal n)
    (uniform : UniformCurrentReturnRootNormalForm
      (by
        have hmono := orderedCompletionSpectrum_strictMono
          hlam completion hcard
        exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
          hmono (by decide), hmono (by decide)⟩)
      factorData)
    (hrootSigma : Summable
      (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ sigmaStar : ℝ,
        sigmaStar ∈ Icc
          (orderedCompletionSpectrum hlam completion hcard 3)
          (orderedCompletionSpectrum hlam completion hcard 4) ∧
        Tendsto sigma atTop (nhds sigmaStar) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let U : Set (SixNodeExternalReturnPoint ι) :=
    {p | SixNodeExternalReturnedMovingRootRegular mu lam p}
  have hU : IsOpen U := by
    simpa only [U, mu] using
      isOpen_sixNodeExternalReturnedMovingRootRegular mu lam
        (orderedCompletionSpectrum_strictMono
          hlam completion hcard).injective
  have hKU : sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N sigma ⊆ U := by
    intro p hp
    exact (hlaw p hp).1
  apply factorData.upperRoot_tendsto_of_completion_movingClusterSigns
    hblock hnonzero hneutral hcoreForward uniform hU hKU
  · intro p hp
    exact hp
  · intro p hp k hk
    obtain ⟨q, hq, rfl⟩ := hp
    have hsigma (n : ℕ) : sigma n ∈ Icc (mu 3) (mu 4) :=
      ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
    have hrect := sixNodeCompletionReturnBaseClusterSet_subset_rectangle
      hlam hnonzero completion hcard N sigma hsigma hq
    exact (hlaw (q, 0) ⟨q, hq, rfl⟩).2 k hk
      ((hside k hk).trans_le hrect.2.1)
  · exact hrootSigma

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
