module

public import ProofProject.SixNodePositiveRankTwoActualPrimarySubsequence
public import ProofProject.SixNodePositiveRootIncrementNormalCrossingColon

@[expose] public section


/-!
# Sampling arbitrary locally continuous positive actual-primary colons

This isolates the sequence part of the positive argument from the
geometric mechanism which constructs the local colons. It applies equally
to a rank-two normal pair and to a rank-one normal-crossing chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodePseudoOrbitFactorSequenceData

/-- Any pair of locally continuous positive-chart colons with the correct
central primary coefficients gives the actual-primary subsequence
witness. -/
theorem nonempty_actualPrimarySubsequenceWitnessData_of_positive_localColons
    {lam base : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ)
    (hord : SixNodeStrictOrder lam)
    (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (hrho₀ : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hsigma₀ : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds base))
    (lowerA lowerB upperA upperB : SixNodeProbabilityTangent → ℝ)
    (hlowerAContinuous : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt lowerA p)
    (hlowerBContinuous : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt lowerB p)
    (hupperAContinuous : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt upperA p)
    (hupperBContinuous : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      ContinuousAt upperB p)
    (hlowerA₀ : lowerA 0 =
      sixNodePositiveTangentLowerRootRegularizedPrincipal lam base 0)
    (hupperA₀ : upperA 0 =
      sixNodePositiveTangentUpperRootRegularizedPrincipal lam base 0)
    (hlowerColon : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p =
        sixNodePositiveTangentCurrentLowerNormal lam base p * lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodePositiveTangentCurrentUpperRoot lam base p) *
            sixNodePositiveTangentCurrentUpperNormal lam base p ^ 2 *
              lowerB p)
    (hupperColon : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p =
        sixNodePositiveTangentCurrentUpperNormal lam base p * upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodePositiveTangentCurrentLowerRoot lam base p) *
            sixNodePositiveTangentCurrentLowerNormal lam base p ^ 2 *
              upperB p) :
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      Nonempty (SixNodeActualPrimarySubsequenceWitnessData
        data phi crossBound) := by
  have horder : rho₀ < sigma₀ :=
    hrho₀.2.trans (hord.2.2.1.trans hsigma₀.1)
  have hdet : (finiteMomentGram 3 lam base).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hbasePos
  have henergyPos : 0 < threeStepWeightEnergy lam base :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hbasePos
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam base i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hord.injective hbasePos hfixed
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hnextPos
  have henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hnextPos).ne'
  have hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho₀).ne'
  have hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma₀).ne'
  let p : ℕ → SixNodeProbabilityTangent := fun n ↦
    sixNodeProbabilityTangentBetween
      (w (phi n)) base (hwSum (phi n)) hbaseSum
  have hp : Tendsto p atTop (nhds (0 : SixNodeProbabilityTangent)) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ w (phi n) - base) atTop
      (nhds (0 : Fin 6 → ℝ))
    have hsub : Tendsto (fun n ↦ w (phi n) - base) atTop
        (nhds (base - base)) := hw.sub tendsto_const_nhds
    simpa only [sub_self] using hsub
  have hlowerAAt : ContinuousAt lowerA 0 :=
    hlowerAContinuous.self_of_nhds
  have hlowerBAt : ContinuousAt lowerB 0 :=
    hlowerBContinuous.self_of_nhds
  have hupperAAt : ContinuousAt upperA 0 :=
    hupperAContinuous.self_of_nhds
  have hupperBAt : ContinuousAt upperB 0 :=
    hupperBContinuous.self_of_nhds
  obtain ⟨_hrho, _hsigma, _hlowerDelta, _hupperDelta, _hlowerQ,
      _hupperQ, hlowerRegularizedSmooth, hupperRegularizedSmooth⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hord.injective hdet henergyPos.ne' hdetNext henergyNext hfixed hK
        horder hlowerGap hupperGap
  let lowerPrimary : ℕ → ℝ := fun n ↦ lowerA (p n)
  let upperPrimary : ℕ → ℝ := fun n ↦ upperA (p n)
  let lowerTransverse : ℕ → ℝ := fun n ↦ lowerB (p n)
  let upperTransverse : ℕ → ℝ := fun n ↦ upperB (p n)
  have hlowerTrackingRegularized : Tendsto (fun n ↦
      lowerPrimary n -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam base (p n))
      atTop (nhds 0) := by
    have ht := (hlowerAAt.sub
      hlowerRegularizedSmooth.continuousAt).tendsto.comp hp
    change Tendsto (fun n ↦ lowerA (p n) -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam base (p n))
      atTop (nhds (lowerA 0 -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam base 0)) at ht
    rw [hlowerA₀, sub_self] at ht
    simpa only [lowerPrimary] using ht
  have hupperTrackingRegularized : Tendsto (fun n ↦
      upperPrimary n -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam base (p n))
      atTop (nhds 0) := by
    have ht := (hupperAAt.sub
      hupperRegularizedSmooth.continuousAt).tendsto.comp hp
    change Tendsto (fun n ↦ upperA (p n) -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam base (p n))
      atTop (nhds (upperA 0 -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam base 0)) at ht
    rw [hupperA₀, sub_self] at ht
    simpa only [upperPrimary] using ht
  have hcurrentRoots (n : ℕ) :
      sixNodePositiveTangentCurrentLowerRoot lam base (p n) = rho (phi n) ∧
        sixNodePositiveTangentCurrentUpperRoot lam base (p n) =
          sigma (phi n) := by
    simpa only [p] using
      positiveTangent_currentRoots_probabilityTangentBetween_eq
        hord data hbaseSum hwSum (phi n)
  have hreturnedRoots (n : ℕ) :
      sixNodePositiveTangentReturnedLowerRoot lam base (p n) =
          rhoReturn (phi n) ∧
        sixNodePositiveTangentReturnedUpperRoot lam base (p n) =
          sigmaReturn (phi n) := by
    simpa only [p] using
      positiveTangent_returnedRoots_probabilityTangentBetween_eq
        hord data hbaseSum hwSum (phi n)
  have hchart (n : ℕ) :
      sixNodeProbabilityAffineChart base (p n) = w (phi n) := by
    funext i
    have hi := congrFun
      (sixNodeTangentWeight_probabilityTangentBetween
        (w (phi n)) base (hwSum (phi n)) hbaseSum) i
    simpa [p, sixNodeProbabilityAffineChart,
      sixNodeTangentWeight] using hi
  have hlowerRegularizedSample (n : ℕ) :
      sixNodePositiveTangentLowerRootRegularizedPrincipal lam base (p n) =
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    unfold sixNodePositiveTangentLowerRootRegularizedPrincipal
    rw [hchart n, (hcurrentRoots n).1, (hcurrentRoots n).2]
    exact (data.rootPrincipalCoefficients_eq_regularized
      hord (phi n)).1.symm
  have hupperRegularizedSample (n : ℕ) :
      sixNodePositiveTangentUpperRootRegularizedPrincipal lam base (p n) =
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    unfold sixNodePositiveTangentUpperRootRegularizedPrincipal
    rw [hchart n, (hcurrentRoots n).1, (hcurrentRoots n).2]
    exact (data.rootPrincipalCoefficients_eq_regularized
      hord (phi n)).2.symm
  have hlowerTracking : Tendsto (fun n ↦
      lowerPrimary n - sixNodeLowerRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply hlowerTrackingRegularized.congr'
    filter_upwards [] with n
    rw [hlowerRegularizedSample n]
  have hupperTracking : Tendsto (fun n ↦
      upperPrimary n - sixNodeUpperRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply hupperTrackingRegularized.congr'
    filter_upwards [] with n
    rw [hupperRegularizedSample n]
  have hlowerTransverseTendsto : Tendsto lowerTransverse atTop
      (nhds (lowerB 0)) := by
    change Tendsto (lowerB ∘ p) atTop (nhds (lowerB 0))
    exact hlowerBAt.tendsto.comp hp
  have hupperTransverseTendsto : Tendsto upperTransverse atTop
      (nhds (upperB 0)) := by
    change Tendsto (upperB ∘ p) atTop (nhds (upperB 0))
    exact hupperBAt.tendsto.comp hp
  obtain ⟨Clower, hClower, hlowerBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto
      hlowerTransverseTendsto
  obtain ⟨Cupper, hCupper, hupperBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto
      hupperTransverseTendsto
  let crossBound := max Clower Cupper
  have hcrossBound : 0 ≤ crossBound :=
    hClower.trans (le_max_left Clower Cupper)
  have htransverseBound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
        |upperTransverse n| ≤ crossBound := by
    filter_upwards [hlowerBound, hupperBound] with n hnLower hnUpper
    exact ⟨hnLower.trans (le_max_left _ _),
      hnUpper.trans (le_max_right _ _)⟩
  have hlocalColon : ∀ᶠ n in atTop,
      sixNodePositiveTangentLowerRootGapNormalizedIncrement
            lam base (p n) =
        sixNodePositiveTangentCurrentLowerNormal lam base (p n) *
            lowerA (p n) +
          sixNodeUpperRootGapWeight lam
              (sixNodePositiveTangentCurrentUpperRoot lam base (p n)) *
            sixNodePositiveTangentCurrentUpperNormal lam base (p n) ^ 2 *
              lowerB (p n) ∧
      sixNodePositiveTangentUpperRootGapNormalizedIncrement
            lam base (p n) =
        sixNodePositiveTangentCurrentUpperNormal lam base (p n) *
            upperA (p n) +
          sixNodeLowerRootGapWeight lam
              (sixNodePositiveTangentCurrentLowerRoot lam base (p n)) *
            sixNodePositiveTangentCurrentLowerNormal lam base (p n) ^ 2 *
              upperB (p n) :=
    hp.eventually (hlowerColon.and hupperColon)
  have hcolon : ∀ᶠ n in atTop,
      rhoReturn (phi n) - rho (phi n) =
          sixNodeLowerRootGapWeight lam (rho (phi n)) *
            (data.lowerIncomingNormal (phi n) * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (phi n)) *
                data.upperIncomingNormal (phi n) ^ 2 * lowerTransverse n) ∧
        sigmaReturn (phi n) - sigma (phi n) =
          sixNodeUpperRootGapWeight lam (sigma (phi n)) *
            (data.upperIncomingNormal (phi n) * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho (phi n)) *
                data.lowerIncomingNormal (phi n) ^ 2 * upperTransverse n) := by
    filter_upwards [hlocalColon] with n hn
    have hlowerNormal := data.cleanFactorCoordinateCurrentLowerNormal_eq_incoming
      hord (phi n)
    have hupperNormal := data.cleanFactorCoordinateCurrentUpperNormal_eq_incoming
      hord (phi n)
    have hlowerGapN : sixNodeLowerRootGapWeight lam (rho (phi n)) ≠ 0 :=
      (sixNodeLowerRootGapWeight_pos (data.root0 (phi n)).2.1).ne'
    have hupperGapN : sixNodeUpperRootGapWeight lam (sigma (phi n)) ≠ 0 :=
      (sixNodeUpperRootGapWeight_pos (data.root0 (phi n)).2.2).ne'
    have hlower := hn.1
    have hupper := hn.2
    rw [sixNodePositiveTangentLowerRootGapNormalizedIncrement,
      sixNodePositiveTangentLowerRootIncrement,
      (hreturnedRoots n).1, (hcurrentRoots n).1,
      (hcurrentRoots n).2] at hlower
    rw [sixNodePositiveTangentUpperRootGapNormalizedIncrement,
      sixNodePositiveTangentUpperRootIncrement,
      (hreturnedRoots n).2, (hcurrentRoots n).2,
      (hcurrentRoots n).1] at hupper
    have hcurrentLowerNormal :
        sixNodePositiveTangentCurrentLowerNormal lam base (p n) =
          data.lowerIncomingNormal (phi n) := by
      simpa only [sixNodePositiveTangentCurrentLowerNormal, hchart n] using
        hlowerNormal
    have hcurrentUpperNormal :
        sixNodePositiveTangentCurrentUpperNormal lam base (p n) =
          data.upperIncomingNormal (phi n) := by
      simpa only [sixNodePositiveTangentCurrentUpperNormal, hchart n] using
        hupperNormal
    rw [hcurrentLowerNormal, hcurrentUpperNormal] at hlower hupper
    constructor
    · have hm := (div_eq_iff hlowerGapN).mp hlower
      simpa only [lowerPrimary, lowerTransverse, mul_comm] using hm
    · have hm := (div_eq_iff hupperGapN).mp hupper
      simpa only [upperPrimary, upperTransverse, mul_comm] using hm
  refine ⟨crossBound, hcrossBound, ⟨{
    lowerPrimary := lowerPrimary
    upperPrimary := upperPrimary
    lowerTransverse := lowerTransverse
    upperTransverse := upperTransverse
    lowerTracking := hlowerTracking
    upperTracking := hupperTracking
    transverseBound := htransverseBound
    colon := hcolon }⟩⟩

/-- The sequence positive-chart sampler with the chart centred at
`center` and the convergent fixed-sheet state allowed to be a nearby point
`target`. All local hypotheses are imposed at the tangent representing
`target`; in particular, one transverse bound can be selected on a whole
neighbourhood before the target subsequence is chosen. -/
theorem nonempty_actualPrimarySubsequenceWitnessData_of_positive_localColons_at
    {lam center target : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ)
    (hord : SixNodeStrictOrder lam)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (htargetSum : ∑ i : Fin 6, target i = 1)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds target))
    (lowerA lowerB upperA upperB : SixNodeProbabilityTangent → ℝ)
    (crossBound : ℝ) (hcrossBound : 0 ≤ crossBound)
    (hlowerAContinuous : ContinuousAt lowerA
      (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum))
    (hupperAContinuous : ContinuousAt upperA
      (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum))
    (hlowerRegularizedContinuous : ContinuousAt
      (sixNodePositiveTangentLowerRootRegularizedPrincipal lam center)
      (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum))
    (hupperRegularizedContinuous : ContinuousAt
      (sixNodePositiveTangentUpperRootRegularizedPrincipal lam center)
      (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum))
    (hlowerAeq : lowerA
        (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum) =
      sixNodePositiveTangentLowerRootRegularizedPrincipal lam center
        (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum))
    (hupperAeq : upperA
        (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum) =
      sixNodePositiveTangentUpperRootRegularizedPrincipal lam center
        (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum))
    (hlowerColon : ∀ᶠ p in nhds
        (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum),
      sixNodePositiveTangentLowerRootGapNormalizedIncrement lam center p =
        sixNodePositiveTangentCurrentLowerNormal lam center p * lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodePositiveTangentCurrentUpperRoot lam center p) *
            sixNodePositiveTangentCurrentUpperNormal lam center p ^ 2 *
              lowerB p)
    (hupperColon : ∀ᶠ p in nhds
        (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum),
      sixNodePositiveTangentUpperRootGapNormalizedIncrement lam center p =
        sixNodePositiveTangentCurrentUpperNormal lam center p * upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodePositiveTangentCurrentLowerRoot lam center p) *
            sixNodePositiveTangentCurrentLowerNormal lam center p ^ 2 *
              upperB p)
    (htransverseBound : ∀ᶠ p in nhds
        (sixNodeProbabilityTangentBetween target center htargetSum hcenterSum),
      |lowerB p| ≤ crossBound ∧ |upperB p| ≤ crossBound) :
    Nonempty (SixNodeActualPrimarySubsequenceWitnessData
      data phi crossBound) := by
  let p : ℕ → SixNodeProbabilityTangent := fun n ↦
    sixNodeProbabilityTangentBetween
      (w (phi n)) center (hwSum (phi n)) hcenterSum
  let pTarget : SixNodeProbabilityTangent :=
    sixNodeProbabilityTangentBetween target center htargetSum hcenterSum
  have hp : Tendsto p atTop (nhds pTarget) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ w (phi n) - center) atTop
      (nhds (target - center))
    exact hw.sub tendsto_const_nhds
  let lowerPrimary : ℕ → ℝ := fun n ↦ lowerA (p n)
  let upperPrimary : ℕ → ℝ := fun n ↦ upperA (p n)
  let lowerTransverse : ℕ → ℝ := fun n ↦ lowerB (p n)
  let upperTransverse : ℕ → ℝ := fun n ↦ upperB (p n)
  have hlowerTrackingRegularized : Tendsto (fun n ↦
      lowerPrimary n -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam center (p n))
      atTop (nhds 0) := by
    have ht := (hlowerAContinuous.sub hlowerRegularizedContinuous).tendsto.comp hp
    change Tendsto (fun n ↦ lowerA (p n) -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam center (p n))
      atTop (nhds (lowerA pTarget -
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam center
          pTarget)) at ht
    rw [show lowerA pTarget =
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam center
          pTarget by simpa only [pTarget] using hlowerAeq,
      sub_self] at ht
    simpa only [lowerPrimary] using ht
  have hupperTrackingRegularized : Tendsto (fun n ↦
      upperPrimary n -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam center (p n))
      atTop (nhds 0) := by
    have ht := (hupperAContinuous.sub hupperRegularizedContinuous).tendsto.comp hp
    change Tendsto (fun n ↦ upperA (p n) -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam center (p n))
      atTop (nhds (upperA pTarget -
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam center
          pTarget)) at ht
    rw [show upperA pTarget =
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam center
          pTarget by simpa only [pTarget] using hupperAeq,
      sub_self] at ht
    simpa only [upperPrimary] using ht
  have hcurrentRoots (n : ℕ) :
      sixNodePositiveTangentCurrentLowerRoot lam center (p n) = rho (phi n) ∧
        sixNodePositiveTangentCurrentUpperRoot lam center (p n) =
          sigma (phi n) := by
    simpa only [p] using
      positiveTangent_currentRoots_probabilityTangentBetween_eq
        hord data hcenterSum hwSum (phi n)
  have hreturnedRoots (n : ℕ) :
      sixNodePositiveTangentReturnedLowerRoot lam center (p n) =
          rhoReturn (phi n) ∧
        sixNodePositiveTangentReturnedUpperRoot lam center (p n) =
          sigmaReturn (phi n) := by
    simpa only [p] using
      positiveTangent_returnedRoots_probabilityTangentBetween_eq
        hord data hcenterSum hwSum (phi n)
  have hchart (n : ℕ) :
      sixNodeProbabilityAffineChart center (p n) = w (phi n) := by
    funext i
    have hi := congrFun
      (sixNodeTangentWeight_probabilityTangentBetween
        (w (phi n)) center (hwSum (phi n)) hcenterSum) i
    simpa [p, sixNodeProbabilityAffineChart,
      sixNodeTangentWeight] using hi
  have hlowerRegularizedSample (n : ℕ) :
      sixNodePositiveTangentLowerRootRegularizedPrincipal lam center (p n) =
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    unfold sixNodePositiveTangentLowerRootRegularizedPrincipal
    rw [hchart n, (hcurrentRoots n).1, (hcurrentRoots n).2]
    exact (data.rootPrincipalCoefficients_eq_regularized
      hord (phi n)).1.symm
  have hupperRegularizedSample (n : ℕ) :
      sixNodePositiveTangentUpperRootRegularizedPrincipal lam center (p n) =
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    unfold sixNodePositiveTangentUpperRootRegularizedPrincipal
    rw [hchart n, (hcurrentRoots n).1, (hcurrentRoots n).2]
    exact (data.rootPrincipalCoefficients_eq_regularized
      hord (phi n)).2.symm
  have hlowerTracking : Tendsto (fun n ↦
      lowerPrimary n - sixNodeLowerRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply hlowerTrackingRegularized.congr'
    filter_upwards [] with n
    rw [hlowerRegularizedSample n]
  have hupperTracking : Tendsto (fun n ↦
      upperPrimary n - sixNodeUpperRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply hupperTrackingRegularized.congr'
    filter_upwards [] with n
    rw [hupperRegularizedSample n]
  have hlocalColon := hp.eventually (hlowerColon.and hupperColon)
  have hcolon : ∀ᶠ n in atTop,
      rhoReturn (phi n) - rho (phi n) =
          sixNodeLowerRootGapWeight lam (rho (phi n)) *
            (data.lowerIncomingNormal (phi n) * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (phi n)) *
                data.upperIncomingNormal (phi n) ^ 2 * lowerTransverse n) ∧
        sigmaReturn (phi n) - sigma (phi n) =
          sixNodeUpperRootGapWeight lam (sigma (phi n)) *
            (data.upperIncomingNormal (phi n) * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho (phi n)) *
                data.lowerIncomingNormal (phi n) ^ 2 * upperTransverse n) := by
    filter_upwards [hlocalColon] with n hn
    have hlowerNormal := data.cleanFactorCoordinateCurrentLowerNormal_eq_incoming
      hord (phi n)
    have hupperNormal := data.cleanFactorCoordinateCurrentUpperNormal_eq_incoming
      hord (phi n)
    have hlowerGapN : sixNodeLowerRootGapWeight lam (rho (phi n)) ≠ 0 :=
      (sixNodeLowerRootGapWeight_pos (data.root0 (phi n)).2.1).ne'
    have hupperGapN : sixNodeUpperRootGapWeight lam (sigma (phi n)) ≠ 0 :=
      (sixNodeUpperRootGapWeight_pos (data.root0 (phi n)).2.2).ne'
    have hlower := hn.1
    have hupper := hn.2
    rw [sixNodePositiveTangentLowerRootGapNormalizedIncrement,
      sixNodePositiveTangentLowerRootIncrement,
      (hreturnedRoots n).1, (hcurrentRoots n).1,
      (hcurrentRoots n).2] at hlower
    rw [sixNodePositiveTangentUpperRootGapNormalizedIncrement,
      sixNodePositiveTangentUpperRootIncrement,
      (hreturnedRoots n).2, (hcurrentRoots n).2,
      (hcurrentRoots n).1] at hupper
    have hcurrentLowerNormal :
        sixNodePositiveTangentCurrentLowerNormal lam center (p n) =
          data.lowerIncomingNormal (phi n) := by
      simpa only [sixNodePositiveTangentCurrentLowerNormal, hchart n] using
        hlowerNormal
    have hcurrentUpperNormal :
        sixNodePositiveTangentCurrentUpperNormal lam center (p n) =
          data.upperIncomingNormal (phi n) := by
      simpa only [sixNodePositiveTangentCurrentUpperNormal, hchart n] using
        hupperNormal
    rw [hcurrentLowerNormal, hcurrentUpperNormal] at hlower hupper
    constructor
    · have hm := (div_eq_iff hlowerGapN).mp hlower
      simpa only [lowerPrimary, lowerTransverse, mul_comm] using hm
    · have hm := (div_eq_iff hupperGapN).mp hupper
      simpa only [upperPrimary, upperTransverse, mul_comm] using hm
  have hbound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
        |upperTransverse n| ≤ crossBound := by
    simpa only [lowerTransverse, upperTransverse] using
      hp.eventually htransverseBound
  exact ⟨{
    lowerPrimary := lowerPrimary
    upperPrimary := upperPrimary
    lowerTransverse := lowerTransverse
    upperTransverse := upperTransverse
    lowerTracking := hlowerTracking
    upperTracking := hupperTracking
    transverseBound := hbound
    colon := hcolon }⟩

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
