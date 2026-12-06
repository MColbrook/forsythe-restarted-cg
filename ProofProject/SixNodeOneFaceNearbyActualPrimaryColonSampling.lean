module

public import ProofProject.SixNodeOneFaceActualPrimaryColonSampling

@[expose] public section


/-!
# Nearby-target sampling in a one-face signed chart

The pointwise one-face samplers choose their transverse bound after the
convergent subsequence is known.  Compact uniformization instead needs one
bound fixed on a chart neighbourhood and valid for every nearby cluster
target.  The two results below are exactly that nearby-target form.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodePseudoOrbitFactorSequenceData

/-- Nearby-target sampler when the deleted one-face node is the lower
moving-root endpoint. -/
theorem
    nonempty_actualPrimarySubsequenceWitnessData_of_oneFaceLowerDeleted_localColons_at
    {lam center target : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ)
    (hord : SixNodeStrictOrder lam)
    (hcenterAlpha : center alpha = 0)
    (hap : alpha ≠ pivot)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (htargetSum : ∑ i : Fin 6, target i = 1)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds target))
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (crossBound : ℝ) (hcrossBound : 0 ≤ crossBound)
    (hlowerAContinuous : ContinuousAt lowerA
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hupperAContinuous : ContinuousAt upperA
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hlowerUnitContinuous : ContinuousAt
      (sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot)
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hlowerRegularizedContinuous : ContinuousAt
      (sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot)
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hupperRegularizedContinuous : ContinuousAt
      (sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot)
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hlowerAeq :
      sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot
          (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
            hcenterSum target htargetSum) *
        lowerA (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum) =
      sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum))
    (hupperAeq :
      upperA (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum) =
        sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot
          (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
            hcenterSum target htargetSum))
    (hlowerColon : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum),
      sixNodeOneFaceLowerRootIncrement lam center alpha pivot p =
        p.2 ^ 2 *
          (sixNodeOneFaceCurrentLowerMovingNormal
                lam center alpha pivot p * lowerA p +
            sixNodeUpperRootGapWeight lam
                  (sixNodeOneFaceCurrentUpperRoot
                    lam center alpha pivot p) *
              sixNodeOneFaceCurrentUpperMovingNormal
                  lam center alpha pivot p ^ 2 * lowerB p))
    (hupperColon : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum),
      sixNodeOneFaceUpperRootGapNormalizedIncrement
            lam center alpha pivot p =
        sixNodeOneFaceCurrentUpperMovingNormal
              lam center alpha pivot p * upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodeOneFaceCurrentLowerRoot
                lam center alpha pivot p) *
            sixNodeOneFaceCurrentLowerMovingNormal
              lam center alpha pivot p ^ 2 * upperB p)
    (hrecovery : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum),
      p.2 ^ 2 =
        sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p *
          sixNodeLowerRootGapWeight lam
            (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p))
    (htransverseBound : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum),
      |sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p *
          lowerB p| ≤ crossBound ∧
        |upperB p| ≤ crossBound) :
    Nonempty (SixNodeActualPrimarySubsequenceWitnessData
      data phi crossBound) := by
  let p : ℕ → SixNodeOneFaceWeightChartSpace alpha := fun n ↦
    sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap hcenterSum
      (w (phi n)) (hwSum (phi n))
  let pTarget : SixNodeOneFaceWeightChartSpace alpha :=
    sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap hcenterSum
      target htargetSum
  have hp : Tendsto p atTop (nhds pTarget) := by
    simpa only [p, pTarget] using
      tendsto_sixNodeOneFaceSourceOfWeight hcenterAlpha hap hcenterSum
        htargetSum (fun n ↦ hwSum (phi n)) hw
  let lowerUnit : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot
  let lowerRegularized : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot
  let upperRegularized : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot
  let lowerPrimary : ℕ → ℝ := fun n ↦ lowerUnit (p n) * lowerA (p n)
  let upperPrimary : ℕ → ℝ := fun n ↦ upperA (p n)
  let lowerTransverse : ℕ → ℝ := fun n ↦
    lowerUnit (p n) * lowerB (p n)
  let upperTransverse : ℕ → ℝ := fun n ↦ upperB (p n)
  have hlowerTrackingRegularized : Tendsto (fun n ↦
      lowerPrimary n - lowerRegularized (p n)) atTop (nhds 0) := by
    have ht := ((hlowerUnitContinuous.mul hlowerAContinuous).sub
      hlowerRegularizedContinuous).tendsto.comp hp
    change Tendsto (fun n ↦
      lowerUnit (p n) * lowerA (p n) - lowerRegularized (p n)) atTop
        (nhds (lowerUnit pTarget * lowerA pTarget -
          lowerRegularized pTarget)) at ht
    rw [show lowerUnit pTarget * lowerA pTarget = lowerRegularized pTarget by
      simpa only [lowerUnit, lowerRegularized, pTarget] using hlowerAeq,
      sub_self] at ht
    simpa only [lowerPrimary] using ht
  have hupperTrackingRegularized : Tendsto (fun n ↦
      upperPrimary n - upperRegularized (p n)) atTop (nhds 0) := by
    have ht := (hupperAContinuous.sub
      hupperRegularizedContinuous).tendsto.comp hp
    change Tendsto (fun n ↦ upperA (p n) - upperRegularized (p n)) atTop
      (nhds (upperA pTarget - upperRegularized pTarget)) at ht
    rw [show upperA pTarget = upperRegularized pTarget by
      simpa only [upperRegularized, pTarget] using hupperAeq, sub_self] at ht
    simpa only [upperPrimary] using ht
  have hlowerRegularizedSample (n : ℕ) :
      lowerRegularized (p n) =
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hcenterAlpha hap
      hcenterSum (hwSum (phi n)) (hwNonneg (phi n) alpha)
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    change sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight center alpha pivot (p n))
        (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n))
        (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n)) = _
    rw [show sixNodeOneFaceWeight center alpha pivot (p n) = w (phi n) by
        simpa only [p] using hweight,
      show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1,
      show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
    exact (data.rootPrincipalCoefficients_eq_regularized hord (phi n)).1.symm
  have hupperRegularizedSample (n : ℕ) :
      upperRegularized (p n) =
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hcenterAlpha hap
      hcenterSum (hwSum (phi n)) (hwNonneg (phi n) alpha)
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    change sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight center alpha pivot (p n))
        (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n))
        (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n)) = _
    rw [show sixNodeOneFaceWeight center alpha pivot (p n) = w (phi n) by
        simpa only [p] using hweight,
      show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1,
      show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
    exact (data.rootPrincipalCoefficients_eq_regularized hord (phi n)).2.symm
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
  have hlocal := hp.eventually
    (hlowerColon.and (hupperColon.and (hrecovery.and htransverseBound)))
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
    filter_upwards [hlocal] with n hn
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    have hlowerNormal :=
      data.sixNodeOneFaceCurrentLowerMovingNormal_sourceOfWeight_eq
        hord hcenterAlpha hap hcenterSum hwSum hwNonneg (phi n)
    have hupperNormal :=
      data.sixNodeOneFaceCurrentUpperMovingNormal_sourceOfWeight_eq
        hord hcenterAlpha hap hcenterSum hwSum hwNonneg (phi n)
    have hlowerIncrement := sixNodeOneFaceLowerRootIncrement_sourceOfWeight_eq
      hord hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    have hupperIncrement := sixNodeOneFaceUpperRootIncrement_sourceOfWeight_eq
      hord hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    have hupperGapNe : sixNodeUpperRootGapWeight lam (sigma (phi n)) ≠ 0 :=
      (sixNodeUpperRootGapWeight_pos (data.root0 (phi n)).2.2).ne'
    constructor
    · calc
        rhoReturn (phi n) - rho (phi n) =
            sixNodeOneFaceLowerRootIncrement lam center alpha pivot (p n) := by
              simpa only [p] using hlowerIncrement.symm
        _ = (p n).2 ^ 2 *
            (sixNodeOneFaceCurrentLowerMovingNormal
                  lam center alpha pivot (p n) * lowerA (p n) +
              sixNodeUpperRootGapWeight lam
                  (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n)) *
                sixNodeOneFaceCurrentUpperMovingNormal
                  lam center alpha pivot (p n) ^ 2 * lowerB (p n)) := hn.1
        _ = sixNodeLowerRootGapWeight lam (rho (phi n)) *
            (data.lowerIncomingNormal (phi n) * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (phi n)) *
                data.upperIncomingNormal (phi n) ^ 2 * lowerTransverse n) := by
          rw [hn.2.2.1]
          rw [show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
                  rho (phi n) by simpa only [p] using hroots.1,
            show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
                  sigma (phi n) by simpa only [p] using hroots.2,
            show sixNodeOneFaceCurrentLowerMovingNormal
                  lam center alpha pivot (p n) =
                  data.lowerIncomingNormal (phi n) by
                    simpa only [p] using hlowerNormal,
            show sixNodeOneFaceCurrentUpperMovingNormal
                  lam center alpha pivot (p n) =
                  data.upperIncomingNormal (phi n) by
                    simpa only [p] using hupperNormal]
          dsimp only [lowerPrimary, lowerTransverse]
          ring
    · have hnormalized := hn.2.1
      unfold sixNodeOneFaceUpperRootGapNormalizedIncrement at hnormalized
      have hmul := (div_eq_iff (by
        rw [show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
        exact hupperGapNe)).mp hnormalized
      calc
        sigmaReturn (phi n) - sigma (phi n) =
            sixNodeOneFaceUpperRootIncrement lam center alpha pivot (p n) := by
              simpa only [p] using hupperIncrement.symm
        _ = (sixNodeOneFaceCurrentUpperMovingNormal
                lam center alpha pivot (p n) * upperA (p n) +
              sixNodeLowerRootGapWeight lam
                (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n)) *
                sixNodeOneFaceCurrentLowerMovingNormal
                  lam center alpha pivot (p n) ^ 2 * upperB (p n)) *
            sixNodeUpperRootGapWeight lam
              (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n)) := hmul
        _ = sixNodeUpperRootGapWeight lam (sigma (phi n)) *
            (data.upperIncomingNormal (phi n) * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho (phi n)) *
                data.lowerIncomingNormal (phi n) ^ 2 * upperTransverse n) := by
          rw [show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
                  rho (phi n) by simpa only [p] using hroots.1,
            show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
                  sigma (phi n) by simpa only [p] using hroots.2,
            show sixNodeOneFaceCurrentLowerMovingNormal
                  lam center alpha pivot (p n) =
                  data.lowerIncomingNormal (phi n) by
                    simpa only [p] using hlowerNormal,
            show sixNodeOneFaceCurrentUpperMovingNormal
                  lam center alpha pivot (p n) =
                  data.upperIncomingNormal (phi n) by
                    simpa only [p] using hupperNormal]
          dsimp only [upperPrimary, upperTransverse]
          ring
  have hbound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
        |upperTransverse n| ≤ crossBound := by
    simpa only [lowerTransverse, upperTransverse, lowerUnit] using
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

/-- Nearby-target sampler when the deleted one-face node is the upper
moving-root endpoint. -/
theorem
    nonempty_actualPrimarySubsequenceWitnessData_of_oneFaceUpperDeleted_localColons_at
    {lam center target : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ)
    (hord : SixNodeStrictOrder lam)
    (hcenterAlpha : center alpha = 0)
    (hap : alpha ≠ pivot)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (htargetSum : ∑ i : Fin 6, target i = 1)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds target))
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (crossBound : ℝ) (hcrossBound : 0 ≤ crossBound)
    (hlowerAContinuous : ContinuousAt lowerA
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hupperAContinuous : ContinuousAt upperA
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hupperUnitContinuous : ContinuousAt
      (sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot)
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hlowerRegularizedContinuous : ContinuousAt
      (sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot)
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hupperRegularizedContinuous : ContinuousAt
      (sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot)
      (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
        hcenterSum target htargetSum))
    (hlowerAeq :
      lowerA (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum) =
        sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot
          (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
            hcenterSum target htargetSum))
    (hupperAeq :
      sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot
          (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
            hcenterSum target htargetSum) *
        upperA (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum) =
      sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum))
    (hlowerColon : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum),
      sixNodeOneFaceLowerRootGapNormalizedIncrement
            lam center alpha pivot p =
        sixNodeOneFaceCurrentLowerMovingNormal
              lam center alpha pivot p * lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodeOneFaceCurrentUpperRoot
                lam center alpha pivot p) *
            sixNodeOneFaceCurrentUpperMovingNormal
              lam center alpha pivot p ^ 2 * lowerB p)
    (hupperColon : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum),
      sixNodeOneFaceUpperRootIncrement lam center alpha pivot p =
        p.2 ^ 2 *
          (sixNodeOneFaceCurrentUpperMovingNormal
                lam center alpha pivot p * upperA p +
            sixNodeLowerRootGapWeight lam
                  (sixNodeOneFaceCurrentLowerRoot
                    lam center alpha pivot p) *
              sixNodeOneFaceCurrentLowerMovingNormal
                  lam center alpha pivot p ^ 2 * upperB p))
    (hrecovery : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum),
      p.2 ^ 2 =
        sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p *
          sixNodeUpperRootGapWeight lam
            (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p))
    (htransverseBound : ∀ᶠ p in nhds
        (sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap
          hcenterSum target htargetSum),
      |lowerB p| ≤ crossBound ∧
        |sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p *
          upperB p| ≤ crossBound) :
    Nonempty (SixNodeActualPrimarySubsequenceWitnessData
      data phi crossBound) := by
  let p : ℕ → SixNodeOneFaceWeightChartSpace alpha := fun n ↦
    sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap hcenterSum
      (w (phi n)) (hwSum (phi n))
  let pTarget : SixNodeOneFaceWeightChartSpace alpha :=
    sixNodeOneFaceSourceOfWeight center alpha pivot hcenterAlpha hap hcenterSum
      target htargetSum
  have hp : Tendsto p atTop (nhds pTarget) := by
    simpa only [p, pTarget] using
      tendsto_sixNodeOneFaceSourceOfWeight hcenterAlpha hap hcenterSum
        htargetSum (fun n ↦ hwSum (phi n)) hw
  let upperUnit : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot
  let lowerRegularized : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot
  let upperRegularized : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot
  let lowerPrimary : ℕ → ℝ := fun n ↦ lowerA (p n)
  let upperPrimary : ℕ → ℝ := fun n ↦ upperUnit (p n) * upperA (p n)
  let lowerTransverse : ℕ → ℝ := fun n ↦ lowerB (p n)
  let upperTransverse : ℕ → ℝ := fun n ↦
    upperUnit (p n) * upperB (p n)
  have hlowerTrackingRegularized : Tendsto (fun n ↦
      lowerPrimary n - lowerRegularized (p n)) atTop (nhds 0) := by
    have ht := (hlowerAContinuous.sub
      hlowerRegularizedContinuous).tendsto.comp hp
    change Tendsto (fun n ↦ lowerA (p n) - lowerRegularized (p n)) atTop
      (nhds (lowerA pTarget - lowerRegularized pTarget)) at ht
    rw [show lowerA pTarget = lowerRegularized pTarget by
      simpa only [lowerRegularized, pTarget] using hlowerAeq, sub_self] at ht
    simpa only [lowerPrimary] using ht
  have hupperTrackingRegularized : Tendsto (fun n ↦
      upperPrimary n - upperRegularized (p n)) atTop (nhds 0) := by
    have ht := ((hupperUnitContinuous.mul hupperAContinuous).sub
      hupperRegularizedContinuous).tendsto.comp hp
    change Tendsto (fun n ↦
      upperUnit (p n) * upperA (p n) - upperRegularized (p n)) atTop
        (nhds (upperUnit pTarget * upperA pTarget -
          upperRegularized pTarget)) at ht
    rw [show upperUnit pTarget * upperA pTarget = upperRegularized pTarget by
      simpa only [upperUnit, upperRegularized, pTarget] using hupperAeq,
      sub_self] at ht
    simpa only [upperPrimary] using ht
  have hlowerRegularizedSample (n : ℕ) :
      lowerRegularized (p n) =
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hcenterAlpha hap
      hcenterSum (hwSum (phi n)) (hwNonneg (phi n) alpha)
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    change sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight center alpha pivot (p n))
        (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n))
        (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n)) = _
    rw [show sixNodeOneFaceWeight center alpha pivot (p n) = w (phi n) by
        simpa only [p] using hweight,
      show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1,
      show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
    exact (data.rootPrincipalCoefficients_eq_regularized hord (phi n)).1.symm
  have hupperRegularizedSample (n : ℕ) :
      upperRegularized (p n) =
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hcenterAlpha hap
      hcenterSum (hwSum (phi n)) (hwNonneg (phi n) alpha)
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    change sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight center alpha pivot (p n))
        (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n))
        (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n)) = _
    rw [show sixNodeOneFaceWeight center alpha pivot (p n) = w (phi n) by
        simpa only [p] using hweight,
      show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1,
      show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
    exact (data.rootPrincipalCoefficients_eq_regularized hord (phi n)).2.symm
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
  have hlocal := hp.eventually
    (hlowerColon.and (hupperColon.and (hrecovery.and htransverseBound)))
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
    filter_upwards [hlocal] with n hn
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    have hlowerNormal :=
      data.sixNodeOneFaceCurrentLowerMovingNormal_sourceOfWeight_eq
        hord hcenterAlpha hap hcenterSum hwSum hwNonneg (phi n)
    have hupperNormal :=
      data.sixNodeOneFaceCurrentUpperMovingNormal_sourceOfWeight_eq
        hord hcenterAlpha hap hcenterSum hwSum hwNonneg (phi n)
    have hlowerIncrement := sixNodeOneFaceLowerRootIncrement_sourceOfWeight_eq
      hord hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    have hupperIncrement := sixNodeOneFaceUpperRootIncrement_sourceOfWeight_eq
      hord hcenterAlpha hap hcenterSum data hwSum hwNonneg (phi n)
    have hlowerGapNe : sixNodeLowerRootGapWeight lam (rho (phi n)) ≠ 0 :=
      (sixNodeLowerRootGapWeight_pos (data.root0 (phi n)).2.1).ne'
    constructor
    · have hnormalized := hn.1
      unfold sixNodeOneFaceLowerRootGapNormalizedIncrement at hnormalized
      have hmul := (div_eq_iff (by
        rw [show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1]
        exact hlowerGapNe)).mp hnormalized
      calc
        rhoReturn (phi n) - rho (phi n) =
            sixNodeOneFaceLowerRootIncrement lam center alpha pivot (p n) := by
              simpa only [p] using hlowerIncrement.symm
        _ = (sixNodeOneFaceCurrentLowerMovingNormal
                lam center alpha pivot (p n) * lowerA (p n) +
              sixNodeUpperRootGapWeight lam
                (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n)) *
                sixNodeOneFaceCurrentUpperMovingNormal
                  lam center alpha pivot (p n) ^ 2 * lowerB (p n)) *
            sixNodeLowerRootGapWeight lam
              (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n)) := hmul
        _ = sixNodeLowerRootGapWeight lam (rho (phi n)) *
            (data.lowerIncomingNormal (phi n) * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (phi n)) *
                data.upperIncomingNormal (phi n) ^ 2 * lowerTransverse n) := by
          rw [show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
                  rho (phi n) by simpa only [p] using hroots.1,
            show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
                  sigma (phi n) by simpa only [p] using hroots.2,
            show sixNodeOneFaceCurrentLowerMovingNormal
                  lam center alpha pivot (p n) =
                  data.lowerIncomingNormal (phi n) by
                    simpa only [p] using hlowerNormal,
            show sixNodeOneFaceCurrentUpperMovingNormal
                  lam center alpha pivot (p n) =
                  data.upperIncomingNormal (phi n) by
                    simpa only [p] using hupperNormal]
          dsimp only [lowerPrimary, lowerTransverse]
          ring
    · calc
        sigmaReturn (phi n) - sigma (phi n) =
            sixNodeOneFaceUpperRootIncrement lam center alpha pivot (p n) := by
              simpa only [p] using hupperIncrement.symm
        _ = (p n).2 ^ 2 *
            (sixNodeOneFaceCurrentUpperMovingNormal
                  lam center alpha pivot (p n) * upperA (p n) +
              sixNodeLowerRootGapWeight lam
                  (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n)) *
                sixNodeOneFaceCurrentLowerMovingNormal
                  lam center alpha pivot (p n) ^ 2 * upperB (p n)) := hn.2.1
        _ = sixNodeUpperRootGapWeight lam (sigma (phi n)) *
            (data.upperIncomingNormal (phi n) * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho (phi n)) *
                data.lowerIncomingNormal (phi n) ^ 2 * upperTransverse n) := by
          rw [hn.2.2.1]
          rw [show sixNodeOneFaceCurrentLowerRoot lam center alpha pivot (p n) =
                  rho (phi n) by simpa only [p] using hroots.1,
            show sixNodeOneFaceCurrentUpperRoot lam center alpha pivot (p n) =
                  sigma (phi n) by simpa only [p] using hroots.2,
            show sixNodeOneFaceCurrentLowerMovingNormal
                  lam center alpha pivot (p n) =
                  data.lowerIncomingNormal (phi n) by
                    simpa only [p] using hlowerNormal,
            show sixNodeOneFaceCurrentUpperMovingNormal
                  lam center alpha pivot (p n) =
                  data.upperIncomingNormal (phi n) by
                    simpa only [p] using hupperNormal]
          dsimp only [upperPrimary, upperTransverse]
          ring
  have hbound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
        |upperTransverse n| ≤ crossBound := by
    simpa only [lowerTransverse, upperTransverse, upperUnit] using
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
