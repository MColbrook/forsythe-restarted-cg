module

public import ProofProject.SixNodeCompletionRawRootColonSampling
public import ProofProject.SixNodeCompletionClusterwiseActualPrimaryCases

@[expose] public section


/-!
# Nearby-target sampling in a signed two-face chart

The pointwise two-face sampler only treats sequences converging to the chart
origin.  Compact uniformization needs the same raw colons sampled at every
nearby fixed target, with one transverse bound selected before the target
and subsequence.  This file supplies that chart-local sampling statement.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

/-- The upper endpoint-recovery unit evaluated in the lower raw ordering. -/
def sixNodeSignedEndpointLowerRawOppositeRecoveryUnit
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) : ℝ :=
  let pack := sixNodeSignedEndpointLowerRawColonPack p
  let W := sixNodeSignedEndpointWeight base gamma beta pivot pack
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot pack
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot pack
  sixNodeExplicitUpperEndpointRecoveryUnit beta lam W rho sigma

/-- The lower endpoint-recovery unit evaluated in the upper raw ordering. -/
def sixNodeSignedEndpointUpperRawOppositeRecoveryUnit
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) : ℝ :=
  let pack := sixNodeSignedEndpointUpperRawColonPack p
  let W := sixNodeSignedEndpointWeight base gamma beta pivot pack
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot pack
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot pack
  sixNodeExplicitLowerEndpointRecoveryUnit gamma lam W rho sigma

namespace SixNodePseudoOrbitFactorSequenceData

/-- A pair of raw endpoint colons at two (possibly nonzero) source points
produces an actual-primary witness on every pseudo-orbit subsequence
converging to the corresponding nearby target weight. -/
theorem
    nonempty_actualPrimarySubsequenceWitnessData_of_twoFace_localRawColons_at
    {lam center target : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hcenterGamma : center gamma = 0)
    (hcenterBeta : center beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (htargetSum : ∑ i : Fin 6, target i = 1)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds target))
    (lowerA lowerB upperA upperB :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ)
    (crossBound : ℝ) (hcrossBound : 0 ≤ crossBound)
    (hlowerAContinuous : ContinuousAt lowerA
      (sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum))
    (hupperAContinuous : ContinuousAt upperA
      (sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum))
    (hlowerUnitContinuous : ContinuousAt
      (sixNodeSignedEndpointLowerRawRecoveryUnit
        lam center gamma beta pivot)
      (sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum))
    (hupperUnitContinuous : ContinuousAt
      (sixNodeSignedEndpointUpperRawRecoveryUnit
        lam center gamma beta pivot)
      (sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum))
    (hlowerRegularizedContinuous : ContinuousAt
      (sixNodeSignedEndpointLowerRawRegularizedPrincipal
        lam center gamma beta pivot)
      (sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum))
    (hupperRegularizedContinuous : ContinuousAt
      (sixNodeSignedEndpointUpperRawRegularizedPrincipal
        lam center gamma beta pivot)
      (sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum))
    (hlowerAeq :
      sixNodeSignedEndpointLowerRawRecoveryUnit
          lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
              hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum) *
        lowerA (sixNodeSignedEndpointLowerRawSourceOfWeight
          center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp
            hcenterSum target htargetSum) =
      sixNodeSignedEndpointLowerRawRegularizedPrincipal
        lam center gamma beta pivot
          (sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
            hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum))
    (hupperAeq :
      sixNodeSignedEndpointUpperRawRecoveryUnit
          lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
              hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum) *
        upperA (sixNodeSignedEndpointUpperRawSourceOfWeight
          center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp
            hcenterSum target htargetSum) =
      sixNodeSignedEndpointUpperRawRegularizedPrincipal
        lam center gamma beta pivot
          (sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
            hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum))
    (hlowerColon : ∀ᶠ p in nhds
        (sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
          hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum),
      sixNodeSignedEndpointLowerRootIncrement lam center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) =
        p.1.2 ^ 2 *
          (sixNodeSignedEndpointLowerRawPrimaryNormal
                lam center gamma beta pivot p * lowerA p +
            p.2 ^ 2 *
              sixNodeSignedEndpointLowerRawOppositeNormal
                lam center gamma beta pivot p ^ 2 * lowerB p))
    (hupperColon : ∀ᶠ p in nhds
        (sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
          hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum),
      sixNodeSignedEndpointUpperRootIncrement lam center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) =
        p.1.2 ^ 2 *
          (sixNodeSignedEndpointUpperRawPrimaryNormal
                lam center gamma beta pivot p * upperA p +
            p.2 ^ 2 *
              sixNodeSignedEndpointUpperRawOppositeNormal
                lam center gamma beta pivot p ^ 2 * upperB p))
    (htransverseLower : ∀ᶠ p in nhds
        (sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
          hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum),
      |sixNodeSignedEndpointLowerRawRecoveryUnit
            lam center gamma beta pivot p *
          sixNodeSignedEndpointLowerRawOppositeRecoveryUnit
            lam center gamma beta pivot p * lowerB p| ≤ crossBound)
    (htransverseUpper : ∀ᶠ p in nhds
        (sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
          hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum),
      |sixNodeSignedEndpointUpperRawRecoveryUnit
            lam center gamma beta pivot p *
          sixNodeSignedEndpointUpperRawOppositeRecoveryUnit
            lam center gamma beta pivot p * upperB p| ≤ crossBound) :
    Nonempty (SixNodeActualPrimarySubsequenceWitnessData
      data phi crossBound) := by
  let Raw := (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let lowerSource : ℕ → Raw := fun n ↦
    sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
      hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
        (w (phi n)) (hwSum (phi n))
  let upperSource : ℕ → Raw := fun n ↦
    sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
      hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
        (w (phi n)) (hwSum (phi n))
  let lowerTarget : Raw :=
    sixNodeSignedEndpointLowerRawSourceOfWeight center gamma beta pivot
      hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum
  let upperTarget : Raw :=
    sixNodeSignedEndpointUpperRawSourceOfWeight center gamma beta pivot
      hcenterGamma hcenterBeta hgb hgp hbp hcenterSum target htargetSum
  have hlowerSourceT : Tendsto lowerSource atTop (nhds lowerTarget) := by
    let source := sixNodeSignedEndpointLowerRawAmbientSource
      center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
    have ht := (continuous_sixNodeSignedEndpointLowerRawAmbientSource
      center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp
        hcenterSum).continuousAt.tendsto.comp hw
    have hseq : (fun n ↦ source (w (phi n))) = lowerSource := by
      funext n
      exact sixNodeSignedEndpointLowerRawAmbientSource_eq_sourceOfWeight
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum (hwSum (phi n))
    have htarget : source target = lowerTarget :=
      sixNodeSignedEndpointLowerRawAmbientSource_eq_sourceOfWeight
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum htargetSum
    change Tendsto (fun n ↦ source (w (phi n))) atTop
      (nhds (source target)) at ht
    rw [hseq, htarget] at ht
    exact ht
  have hupperSourceT : Tendsto upperSource atTop (nhds upperTarget) := by
    let source := sixNodeSignedEndpointUpperRawAmbientSource
      center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
    have ht := (continuous_sixNodeSignedEndpointUpperRawAmbientSource
      center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp
        hcenterSum).continuousAt.tendsto.comp hw
    have hseq : (fun n ↦ source (w (phi n))) = upperSource := by
      funext n
      exact sixNodeSignedEndpointUpperRawAmbientSource_eq_sourceOfWeight
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum (hwSum (phi n))
    have htarget : source target = upperTarget :=
      sixNodeSignedEndpointUpperRawAmbientSource_eq_sourceOfWeight
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum htargetSum
    change Tendsto (fun n ↦ source (w (phi n))) atTop
      (nhds (source target)) at ht
    rw [hseq, htarget] at ht
    exact ht
  let lowerUnit : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRecoveryUnit lam center gamma beta pivot
  let upperUnit : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRecoveryUnit lam center gamma beta pivot
  let lowerOppUnit : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawOppositeRecoveryUnit
      lam center gamma beta pivot
  let upperOppUnit : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawOppositeRecoveryUnit
      lam center gamma beta pivot
  let lowerRegularized : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRegularizedPrincipal
      lam center gamma beta pivot
  let upperRegularized : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRegularizedPrincipal
      lam center gamma beta pivot
  let lowerPrimary : ℕ → ℝ := fun n ↦
    lowerUnit (lowerSource n) * lowerA (lowerSource n)
  let upperPrimary : ℕ → ℝ := fun n ↦
    upperUnit (upperSource n) * upperA (upperSource n)
  let lowerTransverse : ℕ → ℝ := fun n ↦
    lowerUnit (lowerSource n) * lowerOppUnit (lowerSource n) *
      lowerB (lowerSource n)
  let upperTransverse : ℕ → ℝ := fun n ↦
    upperUnit (upperSource n) * upperOppUnit (upperSource n) *
      upperB (upperSource n)
  have hlowerTrackingRegularized : Tendsto (fun n ↦
      lowerPrimary n - lowerRegularized (lowerSource n)) atTop (nhds 0) := by
    have ht := ((hlowerUnitContinuous.mul hlowerAContinuous).sub
      hlowerRegularizedContinuous).tendsto.comp hlowerSourceT
    change Tendsto (fun n ↦ lowerUnit (lowerSource n) *
      lowerA (lowerSource n) - lowerRegularized (lowerSource n)) atTop
        (nhds (lowerUnit lowerTarget * lowerA lowerTarget -
          lowerRegularized lowerTarget)) at ht
    rw [show lowerUnit lowerTarget * lowerA lowerTarget =
        lowerRegularized lowerTarget by
      simpa only [lowerUnit, lowerRegularized, lowerTarget] using hlowerAeq,
      sub_self] at ht
    simpa only [lowerPrimary] using ht
  have hupperTrackingRegularized : Tendsto (fun n ↦
      upperPrimary n - upperRegularized (upperSource n)) atTop (nhds 0) := by
    have ht := ((hupperUnitContinuous.mul hupperAContinuous).sub
      hupperRegularizedContinuous).tendsto.comp hupperSourceT
    change Tendsto (fun n ↦ upperUnit (upperSource n) *
      upperA (upperSource n) - upperRegularized (upperSource n)) atTop
        (nhds (upperUnit upperTarget * upperA upperTarget -
          upperRegularized upperTarget)) at ht
    rw [show upperUnit upperTarget * upperA upperTarget =
        upperRegularized upperTarget by
      simpa only [upperUnit, upperRegularized, upperTarget] using hupperAeq,
      sub_self] at ht
    simpa only [upperPrimary] using ht
  have hlowerRegularizedSample (n : ℕ) :
      lowerRegularized (lowerSource n) =
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
        (hwSum (phi n)) (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)
    have hroots :=
      data.sixNodeSignedEndpointLowerRaw_currentRoots_sourceOfWeight_eq
        hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
          (phi n)
    change sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (sixNodeSignedEndpointWeight center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)))
        (sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)))
        (sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack (lowerSource n))) = _
    rw [show sixNodeSignedEndpointWeight center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
          w (phi n) by
        simpa only [lowerSource, sixNodeSignedEndpointLowerRawSourceOfWeight,
          sixNodeSignedEndpointLowerRawColonPack,
          sixNodeSignedEndpointParameterizedWeight] using hweight,
      show sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
          rho (phi n) by simpa only [lowerSource, Raw] using hroots.1,
      show sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
          sigma (phi n) by simpa only [lowerSource, Raw] using hroots.2]
    exact (data.rootPrincipalCoefficients_eq_regularized hord (phi n)).1.symm
  have hupperRegularizedSample (n : ℕ) :
      upperRegularized (upperSource n) =
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
        (hwSum (phi n)) (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)
    have hroots :=
      data.sixNodeSignedEndpointUpperRaw_currentRoots_sourceOfWeight_eq
        hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
          (phi n)
    change sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (sixNodeSignedEndpointWeight center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack (upperSource n)))
        (sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack (upperSource n)))
        (sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack (upperSource n))) = _
    rw [show sixNodeSignedEndpointWeight center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
          w (phi n) by
        simpa only [upperSource, sixNodeSignedEndpointUpperRawSourceOfWeight,
          sixNodeSignedEndpointUpperRawColonPack,
          sixNodeSignedEndpointParameterizedWeight] using hweight,
      show sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
          rho (phi n) by simpa only [upperSource, Raw] using hroots.1,
      show sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
          sigma (phi n) by simpa only [upperSource, Raw] using hroots.2]
    exact (data.rootPrincipalCoefficients_eq_regularized hord (phi n)).2.symm
  have hlowerTracking : Tendsto (fun n ↦ lowerPrimary n -
      sixNodeLowerRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply hlowerTrackingRegularized.congr'
    filter_upwards [] with n
    rw [hlowerRegularizedSample n]
  have hupperTracking : Tendsto (fun n ↦ upperPrimary n -
      sixNodeUpperRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply hupperTrackingRegularized.congr'
    filter_upwards [] with n
    rw [hupperRegularizedSample n]
  have hlocal := hlowerSourceT.eventually
    (hlowerColon.and htransverseLower)
  have hlocalUpper := hupperSourceT.eventually
    (hupperColon.and htransverseUpper)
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
    filter_upwards [hlocal, hlocalUpper] with n hl hu
    have hrecovery := data.endpointRecovery_actualWeight
      hord hgamma hbeta (phi n)
    have hlowerIncrement :=
      data.sixNodeSignedEndpointLowerRootIncrement_rawSourceOfWeight_eq
        hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
          (phi n)
    have hupperIncrement :=
      data.sixNodeSignedEndpointUpperRootIncrement_rawSourceOfWeight_eq
        hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
          (phi n)
    have hlowerNormal :=
      data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
        hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
          (phi n)
    have hupperNormal :=
      data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
        hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
          (phi n)
    have hlowerOpposite :
        sixNodeSignedEndpointLowerRawOppositeNormal
            lam center gamma beta pivot (lowerSource n) =
          data.upperIncomingNormal (phi n) := by
      calc
        _ = sixNodeSignedEndpointUpperRawPrimaryNormal
              lam center gamma beta pivot (upperSource n) := by rfl
        _ = data.upperIncomingNormal (phi n) := by
          simpa only [upperSource, Raw] using hupperNormal
    have hupperOpposite :
        sixNodeSignedEndpointUpperRawOppositeNormal
            lam center gamma beta pivot (upperSource n) =
          data.lowerIncomingNormal (phi n) := by
      calc
        _ = sixNodeSignedEndpointLowerRawPrimaryNormal
              lam center gamma beta pivot (lowerSource n) := by rfl
        _ = data.lowerIncomingNormal (phi n) := by
          simpa only [lowerSource, Raw] using hlowerNormal
    have hampGammaLower : (lowerSource n).1.2 ^ 2 = w (phi n) gamma := by
      change Real.sqrt (w (phi n) gamma) ^ 2 = w (phi n) gamma
      exact Real.sq_sqrt (hwNonneg (phi n) gamma)
    have hampBetaLower : (lowerSource n).2 ^ 2 = w (phi n) beta := by
      change Real.sqrt (w (phi n) beta) ^ 2 = w (phi n) beta
      exact Real.sq_sqrt (hwNonneg (phi n) beta)
    have hampBetaUpper : (upperSource n).1.2 ^ 2 = w (phi n) beta := by
      change Real.sqrt (w (phi n) beta) ^ 2 = w (phi n) beta
      exact Real.sq_sqrt (hwNonneg (phi n) beta)
    have hampGammaUpper : (upperSource n).2 ^ 2 = w (phi n) gamma := by
      change Real.sqrt (w (phi n) gamma) ^ 2 = w (phi n) gamma
      exact Real.sq_sqrt (hwNonneg (phi n) gamma)
    have hlowerOwn : lowerUnit (lowerSource n) =
        sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (w (phi n))
          (rho (phi n)) (sigma (phi n)) := by
      have hroots :=
        data.sixNodeSignedEndpointLowerRaw_currentRoots_sourceOfWeight_eq
          hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
            (phi n)
      have hweight := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
          (hwSum (phi n)) (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)
      change sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
          (sixNodeSignedEndpointWeight center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)))
          (sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)))
          (sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n))) = _
      rw [show sixNodeSignedEndpointWeight center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
            w (phi n) by
          simpa only [lowerSource, sixNodeSignedEndpointLowerRawSourceOfWeight,
            sixNodeSignedEndpointLowerRawColonPack,
            sixNodeSignedEndpointParameterizedWeight] using hweight,
        show sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
            rho (phi n) by simpa only [lowerSource, Raw] using hroots.1,
        show sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
            sigma (phi n) by simpa only [lowerSource, Raw] using hroots.2]
    have hlowerOppUnit : lowerOppUnit (lowerSource n) =
        sixNodeExplicitUpperEndpointRecoveryUnit beta lam (w (phi n))
          (rho (phi n)) (sigma (phi n)) := by
      have hroots :=
        data.sixNodeSignedEndpointLowerRaw_currentRoots_sourceOfWeight_eq
          hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
            (phi n)
      have hweight := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
          (hwSum (phi n)) (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)
      change sixNodeExplicitUpperEndpointRecoveryUnit beta lam
          (sixNodeSignedEndpointWeight center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)))
          (sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)))
          (sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n))) = _
      rw [show sixNodeSignedEndpointWeight center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
            w (phi n) by
          simpa only [lowerSource, sixNodeSignedEndpointLowerRawSourceOfWeight,
            sixNodeSignedEndpointLowerRawColonPack,
            sixNodeSignedEndpointParameterizedWeight] using hweight,
        show sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
            rho (phi n) by simpa only [lowerSource, Raw] using hroots.1,
        show sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack (lowerSource n)) =
            sigma (phi n) by simpa only [lowerSource, Raw] using hroots.2]
    have hupperOwn : upperUnit (upperSource n) =
        sixNodeExplicitUpperEndpointRecoveryUnit beta lam (w (phi n))
          (rho (phi n)) (sigma (phi n)) := by
      have hroots :=
        data.sixNodeSignedEndpointUpperRaw_currentRoots_sourceOfWeight_eq
          hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
            (phi n)
      have hweight := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
          (hwSum (phi n)) (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)
      change sixNodeExplicitUpperEndpointRecoveryUnit beta lam
          (sixNodeSignedEndpointWeight center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)))
          (sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)))
          (sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n))) = _
      rw [show sixNodeSignedEndpointWeight center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
            w (phi n) by
          simpa only [upperSource, sixNodeSignedEndpointUpperRawSourceOfWeight,
            sixNodeSignedEndpointUpperRawColonPack,
            sixNodeSignedEndpointParameterizedWeight] using hweight,
        show sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
            rho (phi n) by simpa only [upperSource, Raw] using hroots.1,
        show sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
            sigma (phi n) by simpa only [upperSource, Raw] using hroots.2]
    have hupperOppUnit : upperOppUnit (upperSource n) =
        sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (w (phi n))
          (rho (phi n)) (sigma (phi n)) := by
      have hroots :=
        data.sixNodeSignedEndpointUpperRaw_currentRoots_sourceOfWeight_eq
          hord hcenterGamma hcenterBeta hgb hgp hbp hcenterSum hwSum hwNonneg
            (phi n)
      have hweight := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
        hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
          (hwSum (phi n)) (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)
      change sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
          (sixNodeSignedEndpointWeight center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)))
          (sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)))
          (sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n))) = _
      rw [show sixNodeSignedEndpointWeight center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
            w (phi n) by
          simpa only [upperSource, sixNodeSignedEndpointUpperRawSourceOfWeight,
            sixNodeSignedEndpointUpperRawColonPack,
            sixNodeSignedEndpointParameterizedWeight] using hweight,
        show sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
            rho (phi n) by simpa only [upperSource, Raw] using hroots.1,
        show sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack (upperSource n)) =
            sigma (phi n) by simpa only [upperSource, Raw] using hroots.2]
    constructor
    · rw [← hlowerIncrement, hl.1, hampGammaLower, hampBetaLower,
        hrecovery.1, hrecovery.2]
      rw [show sixNodeSignedEndpointLowerRawPrimaryNormal
          lam center gamma beta pivot (lowerSource n) =
          data.lowerIncomingNormal (phi n) by
        simpa only [lowerSource, Raw] using hlowerNormal,
        hlowerOpposite, ← hlowerOwn, ← hlowerOppUnit]
      simp only [lowerPrimary, lowerTransverse, lowerUnit, lowerOppUnit]
      ring
    · rw [← hupperIncrement, hu.1, hampBetaUpper, hampGammaUpper,
        hrecovery.1, hrecovery.2]
      rw [show sixNodeSignedEndpointUpperRawPrimaryNormal
          lam center gamma beta pivot (upperSource n) =
          data.upperIncomingNormal (phi n) by
        simpa only [upperSource, Raw] using hupperNormal,
        hupperOpposite, ← hupperOwn, ← hupperOppUnit]
      simp only [upperPrimary, upperTransverse, upperUnit, upperOppUnit]
      ring
  have hbound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
        |upperTransverse n| ≤ crossBound := by
    filter_upwards [hlocal, hlocalUpper] with n hl hu
    exact ⟨by simpa only [lowerTransverse, lowerUnit, lowerOppUnit] using hl.2,
      by simpa only [upperTransverse, upperUnit, upperOppUnit] using hu.2⟩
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
