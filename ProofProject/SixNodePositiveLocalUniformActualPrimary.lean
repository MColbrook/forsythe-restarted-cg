module

public import ProofProject.SixNodePositiveActualPrimaryColonSampling
public import ProofProject.SixNodePositiveLinearGcdCurvatureTransport

@[expose] public section


/-!
# A locally uniform positive-chart actual-primary sampler

Local colon coefficients constructed at one positive fixed point remain valid
for every sufficiently nearby positive fixed point. This module gives the
open neighbourhood and, crucially, chooses one transverse bound before the
nearby convergent subsequence is selected.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodePseudoOrbitFactorSequenceData

/-- The pointwise properties retained on the open tangent neighbourhood used
by the positive local-uniform sampler. -/
structure PositiveLocalColonGood
    (lam center : Fin 6 → ℝ)
    (lowerA lowerB upperA upperB : SixNodeProbabilityTangent → ℝ)
    (crossBound : ℝ) (p : SixNodeProbabilityTangent) : Prop where
  lowerA_continuous : ContinuousAt lowerA p
  lowerB_continuous : ContinuousAt lowerB p
  upperA_continuous : ContinuousAt upperA p
  upperB_continuous : ContinuousAt upperB p
  lowerRegularized_continuous : ContinuousAt
    (sixNodePositiveTangentLowerRootRegularizedPrincipal lam center) p
  upperRegularized_continuous : ContinuousAt
    (sixNodePositiveTangentUpperRootRegularizedPrincipal lam center) p
  lower_fixed :
    sixNodePositiveTangentCurrentLowerNormal lam center p = 0 →
    sixNodePositiveTangentCurrentUpperNormal lam center p = 0 →
    lowerA p =
      sixNodePositiveTangentLowerRootRegularizedPrincipal lam center p
  upper_fixed :
    sixNodePositiveTangentCurrentUpperNormal lam center p = 0 →
    sixNodePositiveTangentCurrentLowerNormal lam center p = 0 →
    upperA p =
      sixNodePositiveTangentUpperRootRegularizedPrincipal lam center p
  lower_colon :
    sixNodePositiveTangentLowerRootGapNormalizedIncrement lam center p =
      sixNodePositiveTangentCurrentLowerNormal lam center p * lowerA p +
        sixNodeUpperRootGapWeight lam
            (sixNodePositiveTangentCurrentUpperRoot lam center p) *
          sixNodePositiveTangentCurrentUpperNormal lam center p ^ 2 *
            lowerB p
  upper_colon :
    sixNodePositiveTangentUpperRootGapNormalizedIncrement lam center p =
      sixNodePositiveTangentCurrentUpperNormal lam center p * upperA p +
        sixNodeLowerRootGapWeight lam
            (sixNodePositiveTangentCurrentLowerRoot lam center p) *
          sixNodePositiveTangentCurrentLowerNormal lam center p ^ 2 *
            upperB p
  transverse_bound : |lowerB p| ≤ crossBound ∧ |upperB p| ≤ crossBound

/-- A pair of locally continuous positive colons, agreeing with the actual
principal coefficients on the whole local fixed sheet, supplies an open
weight neighbourhood and one bound which work for every convergent
subsequence whose limit lies in that neighbourhood. -/
theorem exists_positive_localUniform_actualPrimary_neighborhood
    {lam center : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (hcenterPos : ∀ i, 0 < center i)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (lowerA lowerB upperA upperB : SixNodeProbabilityTangent → ℝ)
    (hlowerAContinuous : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt lowerA p)
    (hlowerBContinuous : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt lowerB p)
    (hupperAContinuous : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt upperA p)
    (hupperBContinuous : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt upperB p)
    (hlowerRegularizedContinuous : ∀ᶠ p in
        nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt
        (sixNodePositiveTangentLowerRootRegularizedPrincipal lam center) p)
    (hupperRegularizedContinuous : ∀ᶠ p in
        nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt
        (sixNodePositiveTangentUpperRootRegularizedPrincipal lam center) p)
    (hlowerFixed : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentCurrentLowerNormal lam center p = 0 →
      sixNodePositiveTangentCurrentUpperNormal lam center p = 0 →
      lowerA p =
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam center p)
    (hupperFixed : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentCurrentUpperNormal lam center p = 0 →
      sixNodePositiveTangentCurrentLowerNormal lam center p = 0 →
      upperA p =
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam center p)
    (hlowerColon : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentLowerRootGapNormalizedIncrement lam center p =
        sixNodePositiveTangentCurrentLowerNormal lam center p * lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodePositiveTangentCurrentUpperRoot lam center p) *
            sixNodePositiveTangentCurrentUpperNormal lam center p ^ 2 *
              lowerB p)
    (hupperColon : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentUpperRootGapNormalizedIncrement lam center p =
        sixNodePositiveTangentCurrentUpperNormal lam center p * upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodePositiveTangentCurrentLowerRoot lam center p) *
            sixNodePositiveTangentCurrentLowerNormal lam center p ^ 2 *
              upperB p) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (htargetSum : ∑ i : Fin 6, target i = 1) →
          (htargetFixed : sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  have hlowerBAt : ContinuousAt lowerB 0 :=
    hlowerBContinuous.self_of_nhds
  have hupperBAt : ContinuousAt upperB 0 :=
    hupperBContinuous.self_of_nhds
  let crossBound : ℝ := max (|lowerB 0| + 1) (|upperB 0| + 1)
  have hcrossBound : 0 ≤ crossBound := by
    exact (by positivity : 0 ≤ |lowerB 0| + 1).trans
      (le_max_left _ _)
  have hlowerAbs : Tendsto (fun p ↦ |lowerB p|)
      (nhds (0 : SixNodeProbabilityTangent)) (nhds |lowerB 0|) :=
    (continuous_abs.tendsto (lowerB 0)).comp hlowerBAt.tendsto
  have hupperAbs : Tendsto (fun p ↦ |upperB p|)
      (nhds (0 : SixNodeProbabilityTangent)) (nhds |upperB 0|) :=
    (continuous_abs.tendsto (upperB 0)).comp hupperBAt.tendsto
  have hlowerBound : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      |lowerB p| ≤ crossBound := by
    have hlt : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        |lowerB p| < |lowerB 0| + 1 :=
      (tendsto_order.1 hlowerAbs).2 _ (by linarith)
    exact hlt.mono fun _ hp ↦ hp.le.trans (le_max_left _ _)
  have hupperBound : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      |upperB p| ≤ crossBound := by
    have hlt : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        |upperB p| < |upperB 0| + 1 :=
      (tendsto_order.1 hupperAbs).2 _ (by linarith)
    exact hlt.mono fun _ hp ↦ hp.le.trans (le_max_right _ _)
  have hgood : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      PositiveLocalColonGood lam center lowerA lowerB upperA upperB
        crossBound p := by
    filter_upwards [hlowerAContinuous, hlowerBContinuous,
      hupperAContinuous, hupperBContinuous,
      hlowerRegularizedContinuous, hupperRegularizedContinuous,
      hlowerFixed, hupperFixed, hlowerColon, hupperColon,
      hlowerBound, hupperBound] with p hla hlb hua hub hlr hur hlf huf
        hlc huc hlbd hubd
    exact {
      lowerA_continuous := hla
      lowerB_continuous := hlb
      upperA_continuous := hua
      upperB_continuous := hub
      lowerRegularized_continuous := hlr
      upperRegularized_continuous := hur
      lower_fixed := hlf
      upper_fixed := huf
      lower_colon := hlc
      upper_colon := huc
      transverse_bound := ⟨hlbd, hubd⟩ }
  obtain ⟨V, hVsub, hVopen, hzeroV⟩ := mem_nhds_iff.mp hgood
  let source : (Fin 6 → ℝ) → SixNodeProbabilityTangent := fun v ↦
    sixNodeProbabilityTangentProjection (v - center)
  have hsourceContinuous : Continuous source := by
    dsimp only [source, sixNodeProbabilityTangentProjection]
    fun_prop
  let positiveWeights : Set (Fin 6 → ℝ) := {v | ∀ i, 0 < v i}
  have hpositiveOpen : IsOpen positiveWeights := by
    rw [show positiveWeights = ⋂ i, (fun v : Fin 6 → ℝ ↦ v i) ⁻¹' Ioi 0 by
      ext v
      simp [positiveWeights]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioi.preimage (continuous_apply i)
  let U : Set (Fin 6 → ℝ) := source ⁻¹' V ∩ positiveWeights
  have hUopen : IsOpen U :=
    (hVopen.preimage hsourceContinuous).inter hpositiveOpen
  have hcenterU : center ∈ U := by
    constructor
    · change source center ∈ V
      simpa [source] using hzeroV
    · exact hcenterPos
  refine ⟨U, hUopen, hcenterU, crossBound, hcrossBound, ?_⟩
  intro phi target htargetSum htargetFixed hwSum hw htargetU
  let pTarget : SixNodeProbabilityTangent :=
    sixNodeProbabilityTangentBetween target center htargetSum hcenterSum
  have hsourceTarget : source target = pTarget := by
    apply Subtype.ext
    funext i
    simp [source, pTarget, sixNodeProbabilityTangentProjection,
      sixNodeProbabilityTangentBetween, Finset.sum_sub_distrib,
      htargetSum, hcenterSum]
  have hpTargetV : pTarget ∈ V := by
    rw [← hsourceTarget]
    exact htargetU.1
  have htargetPos : ∀ i, 0 < target i := htargetU.2
  have hVmem : ∀ᶠ p in nhds pTarget, p ∈ V :=
    hVopen.mem_nhds hpTargetV
  have hgoodAt : ∀ᶠ p in nhds pTarget,
      PositiveLocalColonGood lam center lowerA lowerB upperA upperB
        crossBound p := by
    filter_upwards [hVmem] with p hp
    exact hVsub hp
  have hgoodTarget : PositiveLocalColonGood lam center
      lowerA lowerB upperA upperB crossBound pTarget :=
    hgoodAt.self_of_nhds
  have htargetChart :
      sixNodeProbabilityAffineChart center pTarget = target := by
    funext i
    have hi := congrFun
      (sixNodeTangentWeight_probabilityTangentBetween
        target center htargetSum hcenterSum) i
    simpa [pTarget, sixNodeProbabilityAffineChart,
      sixNodeTangentWeight] using hi
  have hnormalBase :=
    (sixNode_explicit_fixedSheet_base_coordinates
      hord.injective htargetPos htargetFixed).2.2
  have hnormalCoeff :
      sixNodeExplicitFactorNormalCoefficients lam target = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormalBase]
  have hlowerNormal :
      sixNodePositiveTangentCurrentLowerNormal lam center pTarget = 0 := by
    simp [sixNodePositiveTangentCurrentLowerNormal, htargetChart,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  have hupperNormal :
      sixNodePositiveTangentCurrentUpperNormal lam center pTarget = 0 := by
    simp [sixNodePositiveTangentCurrentUpperNormal, htargetChart,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]
  have hlowerAeq : lowerA pTarget =
      sixNodePositiveTangentLowerRootRegularizedPrincipal lam center
        pTarget :=
    hgoodTarget.lower_fixed hlowerNormal hupperNormal
  have hupperAeq : upperA pTarget =
      sixNodePositiveTangentUpperRootRegularizedPrincipal lam center
        pTarget :=
    hgoodTarget.upper_fixed hupperNormal hlowerNormal
  have hlowerColonAt : ∀ᶠ p in nhds pTarget,
      sixNodePositiveTangentLowerRootGapNormalizedIncrement lam center p =
        sixNodePositiveTangentCurrentLowerNormal lam center p * lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodePositiveTangentCurrentUpperRoot lam center p) *
            sixNodePositiveTangentCurrentUpperNormal lam center p ^ 2 *
              lowerB p :=
    hgoodAt.mono fun _ hp ↦ hp.lower_colon
  have hupperColonAt : ∀ᶠ p in nhds pTarget,
      sixNodePositiveTangentUpperRootGapNormalizedIncrement lam center p =
        sixNodePositiveTangentCurrentUpperNormal lam center p * upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodePositiveTangentCurrentLowerRoot lam center p) *
            sixNodePositiveTangentCurrentLowerNormal lam center p ^ 2 *
              upperB p :=
    hgoodAt.mono fun _ hp ↦ hp.upper_colon
  have hboundAt : ∀ᶠ p in nhds pTarget,
      |lowerB p| ≤ crossBound ∧ |upperB p| ≤ crossBound :=
    hgoodAt.mono fun _ hp ↦ hp.transverse_bound
  exact data.nonempty_actualPrimarySubsequenceWitnessData_of_positive_localColons_at
    phi hord hcenterSum htargetSum hwSum hw
      lowerA lowerB upperA upperB crossBound hcrossBound
        hgoodTarget.lowerA_continuous hgoodTarget.upperA_continuous
          hgoodTarget.lowerRegularized_continuous
          hgoodTarget.upperRegularized_continuous hlowerAeq hupperAeq
          hlowerColonAt hupperColonAt hboundAt

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
