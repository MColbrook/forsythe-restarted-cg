module

public import ProofProject.SixNodeOneFaceRootIncrementNormalCrossingColon
public import ProofProject.SixNodeCompletionClusterwiseActualPrimaryCases
public import ProofProject.SixNodeCompletionRawRootColonSampling
public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceGeometry

@[expose] public section


/-!
# Sampling locally continuous actual-primary colons at one-face clusters

The deleted labelled root is handled by the signed-amplitude colon
and the full-neighbourhood endpoint recovery identity. The retained root is
handled by its gap-normalized colon. Direct sampling of an actual positive
pseudo-orbit then gives the two exact scalar colon equations, primary
tracking, and a finite transverse bound on the chosen convergent
subsequence.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 12000000

namespace SixNodePseudoOrbitFactorSequenceData

/-- A lower-deleted one-face local-colon germ gives an actual-primary witness
on every actual positive factor subsequence converging to its base. -/
theorem
    nonempty_actualPrimarySubsequenceWitnessData_of_oneFaceLowerDeleted_localColons
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds base))
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (hlowerAContinuous : ContinuousAt lowerA
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerBContinuous : ContinuousAt lowerB
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupperAContinuous : ContinuousAt upperA
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupperBContinuous : ContinuousAt upperB
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerA₀ : lowerA (sixNodeOneFaceWeightChartOrigin alpha) =
      sixNodeOneFaceLowerRootRecoveredPrimary
        lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha))
    (hupperA₀ : upperA (sixNodeOneFaceWeightChartOrigin alpha) =
      sixNodeOneFaceUpperRootRegularizedPrincipal
        lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceLowerRootIncrement lam base alpha pivot p =
        p.2 ^ 2 *
          (sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot p * lowerA p +
            sixNodeUpperRootGapWeight lam
                  (sixNodeOneFaceCurrentUpperRoot
                    lam base alpha pivot p) *
              sixNodeOneFaceCurrentUpperMovingNormal
                  lam base alpha pivot p ^ 2 * lowerB p))
    (hupperColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceUpperRootGapNormalizedIncrement
            lam base alpha pivot p =
        sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot p * upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodeOneFaceCurrentLowerRoot
                lam base alpha pivot p) *
            sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot p ^ 2 * upperB p) :
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      Nonempty (SixNodeActualPrimarySubsequenceWitnessData
        data phi crossBound) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let p : ℕ → SixNodeOneFaceWeightChartSpace alpha := fun n ↦
    sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap hsum
      (w (phi n)) (hwSum (phi n))
  have hp : Tendsto p atTop (nhds origin) := by
    simpa only [p, origin] using
      tendsto_sixNodeOneFaceSourceOfWeight_origin
        hbaseAlpha hap hsum (fun n ↦ hwSum (phi n)) hw
  let W : SixNodeOneFaceWeightChartSpace alpha → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rhoF : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigmaF : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let lowerUnit : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRecoveryUnit lam base alpha pivot
  let lowerRegularized : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot
  let upperRegularized : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hK horder
  have hrhoF : ContDiffAt ℝ ⊤ rhoF origin := by
    simpa only [rhoF, origin] using hrhoA.contDiffAt
  have hsigmaF : ContDiffAt ℝ ⊤ sigmaF origin := by
    simpa only [sigmaF, origin] using hsigmaA.contDiffAt
  obtain ⟨hrho₀, hsigma₀⟩ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : ContDiffAt ℝ ⊤
      (fun q ↦ (W q, (rhoF q, sigmaF q))) origin :=
    hW.prodMk (hrhoF.prodMk hsigmaF)
  have hstate₀ : (W origin, (rhoF origin, sigmaF origin)) =
      (base, (lam alpha, sigma₀)) := by
    apply Prod.ext
    · simpa only [W, origin] using
        sixNodeOneFaceWeight_origin base alpha pivot
    · apply Prod.ext
      · simpa only [rhoF, origin] using hrho₀
      · simpa only [sigmaF, origin] using hsigma₀
  have hlowerUnitContDiff : ContDiffAt ℝ ⊤ lowerUnit origin := by
    have hout := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord halpha hdet hP (sigma := sigma₀)
    rw [← hstate₀] at hout
    have hcomp := hout.comp origin hstate
    change ContDiffAt ℝ ⊤ (fun q ↦
      sixNodeExplicitLowerEndpointRecoveryUnit alpha lam (W q)
        (rhoF q) (sigmaF q)) origin
    exact hcomp
  have hlowerRegularizedContDiff : ContDiffAt ℝ ⊤
      lowerRegularized origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergyPos.ne' horder.ne
    rw [← hstate₀] at hout
    have hcomp := hout.comp origin hstate
    change ContDiffAt ℝ ⊤ (fun q ↦
      sixNodeLowerRootRegularizedPrincipalCoefficient lam (W q)
        (rhoF q) (sigmaF q)) origin
    exact hcomp
  have hupperRegularizedContDiff : ContDiffAt ℝ ⊤
      upperRegularized origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergyPos.ne' horder.ne
    rw [← hstate₀] at hout
    have hcomp := hout.comp origin hstate
    change ContDiffAt ℝ ⊤ (fun q ↦
      sixNodeUpperRootRegularizedPrincipalCoefficient lam (W q)
        (rhoF q) (sigmaF q)) origin
    exact hcomp
  have hlowerUnitNe : lowerUnit origin ≠ 0 := by
    have hne := (contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
        henergyPos hP hK horder hsigma).2.self_of_nhds
    simpa only [lowerUnit, origin] using hne
  have hlowerAAt : ContinuousAt lowerA origin :=
    hlowerAContinuous
  have hlowerBAt : ContinuousAt lowerB origin :=
    hlowerBContinuous
  have hupperAAt : ContinuousAt upperA origin :=
    hupperAContinuous
  have hupperBAt : ContinuousAt upperB origin :=
    hupperBContinuous
  let lowerPrimary : ℕ → ℝ := fun n ↦ lowerUnit (p n) * lowerA (p n)
  let upperPrimary : ℕ → ℝ := fun n ↦ upperA (p n)
  let lowerTransverse : ℕ → ℝ := fun n ↦
    lowerUnit (p n) * lowerB (p n)
  let upperTransverse : ℕ → ℝ := fun n ↦ upperB (p n)
  have hlowerCenter : lowerUnit origin * lowerA origin =
      lowerRegularized origin := by
    rw [hlowerA₀]
    change lowerUnit origin *
        (lowerRegularized origin / lowerUnit origin) =
      lowerRegularized origin
    field_simp [hlowerUnitNe]
  have hupperCenter : upperA origin = upperRegularized origin := by
    simpa only [upperRegularized, origin] using hupperA₀
  have hlowerTrackingRegularized : Tendsto (fun n ↦
      lowerPrimary n - lowerRegularized (p n)) atTop (nhds 0) := by
    have ht := ((hlowerUnitContDiff.continuousAt.mul hlowerAAt).sub
      hlowerRegularizedContDiff.continuousAt).tendsto.comp hp
    change Tendsto (fun n ↦
      lowerUnit (p n) * lowerA (p n) - lowerRegularized (p n)) atTop
        (nhds (lowerUnit origin * lowerA origin -
          lowerRegularized origin)) at ht
    rw [hlowerCenter, sub_self] at ht
    simpa only [lowerPrimary] using ht
  have hupperTrackingRegularized : Tendsto (fun n ↦
      upperPrimary n - upperRegularized (p n)) atTop (nhds 0) := by
    have ht := (hupperAAt.sub
      hupperRegularizedContDiff.continuousAt).tendsto.comp hp
    change Tendsto (fun n ↦
      upperA (p n) - upperRegularized (p n)) atTop
        (nhds (upperA origin - upperRegularized origin)) at ht
    rw [hupperCenter, sub_self] at ht
    simpa only [upperPrimary] using ht
  have hlowerRegularizedSample (n : ℕ) :
      lowerRegularized (p n) =
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap
      hsum (hwSum (phi n)) (hwNonneg (phi n) alpha)
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    change sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight base alpha pivot (p n))
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n))
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n)) = _
    rw [show sixNodeOneFaceWeight base alpha pivot (p n) = w (phi n) by
        simpa only [p] using hweight,
      show sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1,
      show sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
    exact (data.rootPrincipalCoefficients_eq_regularized
      hord (phi n)).1.symm
  have hupperRegularizedSample (n : ℕ) :
      upperRegularized (p n) =
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap
      hsum (hwSum (phi n)) (hwNonneg (phi n) alpha)
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    change sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight base alpha pivot (p n))
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n))
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n)) = _
    rw [show sixNodeOneFaceWeight base alpha pivot (p n) = w (phi n) by
        simpa only [p] using hweight,
      show sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1,
      show sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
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
      (nhds (lowerUnit origin * lowerB origin)) := by
    have ht :=
      (hlowerUnitContDiff.continuousAt.mul hlowerBAt).tendsto.comp hp
    change Tendsto (fun n ↦ lowerUnit (p n) * lowerB (p n)) atTop
      (nhds (lowerUnit origin * lowerB origin)) at ht
    exact ht
  have hupperTransverseTendsto : Tendsto upperTransverse atTop
      (nhds (upperB origin)) := by
    have ht := hupperBAt.tendsto.comp hp
    change Tendsto (fun n ↦ upperB (p n)) atTop
      (nhds (upperB origin)) at ht
    exact ht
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
    filter_upwards [hlowerBound, hupperBound] with n hlower hupper
    exact ⟨hlower.trans (le_max_left _ _),
      hupper.trans (le_max_right _ _)⟩
  have hrecovery :=
    eventually_sixNodeOneFaceLower_endpoint_recovery_full_neighborhood
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hdet henergyPos.ne' hdetNext henergyNext hP hK horder
  have hlocalColon : ∀ᶠ n in atTop,
      sixNodeOneFaceLowerRootIncrement lam base alpha pivot (p n) =
        (p n).2 ^ 2 *
          (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot (p n) *
              lowerA (p n) +
            sixNodeUpperRootGapWeight lam
                (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n)) *
              sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot (p n) ^ 2 * lowerB (p n)) ∧
      sixNodeOneFaceUpperRootGapNormalizedIncrement
            lam base alpha pivot (p n) =
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot (p n) *
            upperA (p n) +
          sixNodeLowerRootGapWeight lam
              (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n)) *
            sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot (p n) ^ 2 * upperB (p n) ∧
      (p n).2 ^ 2 = lowerUnit (p n) *
        sixNodeLowerRootGapWeight lam
          (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n)) := by
    exact hp.eventually (hlowerColon.and (hupperColon.and
      (by simpa only [lowerUnit, origin] using hrecovery)))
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
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    have hlowerNormal :=
      data.sixNodeOneFaceCurrentLowerMovingNormal_sourceOfWeight_eq
        hord hbaseAlpha hap hsum hwSum hwNonneg (phi n)
    have hupperNormal :=
      data.sixNodeOneFaceCurrentUpperMovingNormal_sourceOfWeight_eq
        hord hbaseAlpha hap hsum hwSum hwNonneg (phi n)
    have hlowerIncrement := sixNodeOneFaceLowerRootIncrement_sourceOfWeight_eq
      hord hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    have hupperIncrement := sixNodeOneFaceUpperRootIncrement_sourceOfWeight_eq
      hord hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    have hupperGapNe : sixNodeUpperRootGapWeight lam (sigma (phi n)) ≠ 0 :=
      (sixNodeUpperRootGapWeight_pos (data.root0 (phi n)).2.2).ne'
    constructor
    · calc
        rhoReturn (phi n) - rho (phi n) =
            sixNodeOneFaceLowerRootIncrement lam base alpha pivot (p n) := by
              simpa only [p] using hlowerIncrement.symm
        _ = (p n).2 ^ 2 *
            (sixNodeOneFaceCurrentLowerMovingNormal
                  lam base alpha pivot (p n) * lowerA (p n) +
              sixNodeUpperRootGapWeight lam
                  (sixNodeOneFaceCurrentUpperRoot
                    lam base alpha pivot (p n)) *
                sixNodeOneFaceCurrentUpperMovingNormal
                  lam base alpha pivot (p n) ^ 2 * lowerB (p n)) := hn.1
        _ = sixNodeLowerRootGapWeight lam (rho (phi n)) *
            (data.lowerIncomingNormal (phi n) * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (phi n)) *
                data.upperIncomingNormal (phi n) ^ 2 *
                  lowerTransverse n) := by
          rw [hn.2.2]
          rw [show sixNodeOneFaceCurrentLowerRoot
              lam base alpha pivot (p n) = rho (phi n) by
                simpa only [p] using hroots.1,
            show sixNodeOneFaceCurrentUpperRoot
              lam base alpha pivot (p n) = sigma (phi n) by
                simpa only [p] using hroots.2,
            show sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot (p n) =
                data.lowerIncomingNormal (phi n) by
                  simpa only [p] using hlowerNormal,
            show sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot (p n) =
                data.upperIncomingNormal (phi n) by
                  simpa only [p] using hupperNormal]
          dsimp only [lowerPrimary, lowerTransverse]
          ring
    · have hnormalized := hn.2.1
      unfold sixNodeOneFaceUpperRootGapNormalizedIncrement at hnormalized
      have hmul := (div_eq_iff (by
        rw [show sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
        exact hupperGapNe)).mp hnormalized
      calc
        sigmaReturn (phi n) - sigma (phi n) =
            sixNodeOneFaceUpperRootIncrement lam base alpha pivot (p n) := by
              simpa only [p] using hupperIncrement.symm
        _ = (sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot (p n) * upperA (p n) +
              sixNodeLowerRootGapWeight lam
                (sixNodeOneFaceCurrentLowerRoot
                  lam base alpha pivot (p n)) *
                sixNodeOneFaceCurrentLowerMovingNormal
                  lam base alpha pivot (p n) ^ 2 * upperB (p n)) *
            sixNodeUpperRootGapWeight lam
              (sixNodeOneFaceCurrentUpperRoot
                lam base alpha pivot (p n)) := hmul
        _ = sixNodeUpperRootGapWeight lam (sigma (phi n)) *
            (data.upperIncomingNormal (phi n) * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho (phi n)) *
                data.lowerIncomingNormal (phi n) ^ 2 *
                  upperTransverse n) := by
          rw [show sixNodeOneFaceCurrentLowerRoot
              lam base alpha pivot (p n) = rho (phi n) by
                simpa only [p] using hroots.1,
            show sixNodeOneFaceCurrentUpperRoot
              lam base alpha pivot (p n) = sigma (phi n) by
                simpa only [p] using hroots.2,
            show sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot (p n) =
                data.lowerIncomingNormal (phi n) by
                  simpa only [p] using hlowerNormal,
            show sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot (p n) =
                data.upperIncomingNormal (phi n) by
                  simpa only [p] using hupperNormal]
          dsimp only [upperPrimary, upperTransverse]
          ring
  exact ⟨crossBound, hcrossBound, ⟨{
    lowerPrimary := lowerPrimary
    upperPrimary := upperPrimary
    lowerTransverse := lowerTransverse
    upperTransverse := upperTransverse
    lowerTracking := hlowerTracking
    upperTracking := hupperTracking
    transverseBound := htransverseBound
    colon := hcolon }⟩⟩

/-- An upper-deleted one-face local-colon germ gives the reflected
actual-primary witness on every actual positive factor subsequence
converging to its base. -/
theorem
    nonempty_actualPrimarySubsequenceWitnessData_of_oneFaceUpperDeleted_localColons
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds base))
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (hlowerAContinuous : ContinuousAt lowerA
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerBContinuous : ContinuousAt lowerB
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupperAContinuous : ContinuousAt upperA
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hupperBContinuous : ContinuousAt upperB
      (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerA₀ : lowerA (sixNodeOneFaceWeightChartOrigin alpha) =
      sixNodeOneFaceLowerRootRegularizedPrincipal
        lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha))
    (hupperA₀ : upperA (sixNodeOneFaceWeightChartOrigin alpha) =
      sixNodeOneFaceUpperRootRecoveredPrimary
        lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha))
    (hlowerColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceLowerRootGapNormalizedIncrement
            lam base alpha pivot p =
        sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot p * lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodeOneFaceCurrentUpperRoot
                lam base alpha pivot p) *
            sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot p ^ 2 * lowerB p)
    (hupperColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceUpperRootIncrement lam base alpha pivot p =
        p.2 ^ 2 *
          (sixNodeOneFaceCurrentUpperMovingNormal
                lam base alpha pivot p * upperA p +
            sixNodeLowerRootGapWeight lam
                  (sixNodeOneFaceCurrentLowerRoot
                    lam base alpha pivot p) *
              sixNodeOneFaceCurrentLowerMovingNormal
                  lam base alpha pivot p ^ 2 * upperB p)) :
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      Nonempty (SixNodeActualPrimarySubsequenceWitnessData
        data phi crossBound) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let p : ℕ → SixNodeOneFaceWeightChartSpace alpha := fun n ↦
    sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap hsum
      (w (phi n)) (hwSum (phi n))
  have hp : Tendsto p atTop (nhds origin) := by
    simpa only [p, origin] using
      tendsto_sixNodeOneFaceSourceOfWeight_origin
        hbaseAlpha hap hsum (fun n ↦ hwSum (phi n)) hw
  let W : SixNodeOneFaceWeightChartSpace alpha → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rhoF : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigmaF : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let upperUnit : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRecoveryUnit lam base alpha pivot
  let lowerRegularized : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot
  let upperRegularized : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hK horder
  have hrhoF : ContDiffAt ℝ ⊤ rhoF origin := by
    simpa only [rhoF, origin] using hrhoA.contDiffAt
  have hsigmaF : ContDiffAt ℝ ⊤ sigmaF origin := by
    simpa only [sigmaF, origin] using hsigmaA.contDiffAt
  obtain ⟨hrho₀, hsigma₀⟩ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : ContDiffAt ℝ ⊤
      (fun q ↦ (W q, (rhoF q, sigmaF q))) origin :=
    hW.prodMk (hrhoF.prodMk hsigmaF)
  have hstate₀ : (W origin, (rhoF origin, sigmaF origin)) =
      (base, (rho₀, lam alpha)) := by
    apply Prod.ext
    · simpa only [W, origin] using
        sixNodeOneFaceWeight_origin base alpha pivot
    · apply Prod.ext
      · simpa only [rhoF, origin] using hrho₀
      · simpa only [sigmaF, origin] using hsigma₀
  have hupperUnitContDiff : ContDiffAt ℝ ⊤ upperUnit origin := by
    have hout := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord halpha hdet hP (rho := rho₀)
    rw [← hstate₀] at hout
    have hcomp := hout.comp origin hstate
    change ContDiffAt ℝ ⊤ (fun q ↦
      sixNodeExplicitUpperEndpointRecoveryUnit alpha lam (W q)
        (rhoF q) (sigmaF q)) origin
    exact hcomp
  have hlowerRegularizedContDiff : ContDiffAt ℝ ⊤
      lowerRegularized origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergyPos.ne' horder.ne
    rw [← hstate₀] at hout
    have hcomp := hout.comp origin hstate
    change ContDiffAt ℝ ⊤ (fun q ↦
      sixNodeLowerRootRegularizedPrincipalCoefficient lam (W q)
        (rhoF q) (sigmaF q)) origin
    exact hcomp
  have hupperRegularizedContDiff : ContDiffAt ℝ ⊤
      upperRegularized origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergyPos.ne' horder.ne
    rw [← hstate₀] at hout
    have hcomp := hout.comp origin hstate
    change ContDiffAt ℝ ⊤ (fun q ↦
      sixNodeUpperRootRegularizedPrincipalCoefficient lam (W q)
        (rhoF q) (sigmaF q)) origin
    exact hcomp
  have hupperUnitNe : upperUnit origin ≠ 0 := by
    have hne := (contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
        henergyPos hP hK horder hrho).2.self_of_nhds
    simpa only [upperUnit, origin] using hne
  have hlowerAAt : ContinuousAt lowerA origin :=
    hlowerAContinuous
  have hlowerBAt : ContinuousAt lowerB origin :=
    hlowerBContinuous
  have hupperAAt : ContinuousAt upperA origin :=
    hupperAContinuous
  have hupperBAt : ContinuousAt upperB origin :=
    hupperBContinuous
  let lowerPrimary : ℕ → ℝ := fun n ↦ lowerA (p n)
  let upperPrimary : ℕ → ℝ := fun n ↦ upperUnit (p n) * upperA (p n)
  let lowerTransverse : ℕ → ℝ := fun n ↦ lowerB (p n)
  let upperTransverse : ℕ → ℝ := fun n ↦
    upperUnit (p n) * upperB (p n)
  have hlowerCenter : lowerA origin = lowerRegularized origin := by
    simpa only [lowerRegularized, origin] using hlowerA₀
  have hupperCenter : upperUnit origin * upperA origin =
      upperRegularized origin := by
    rw [hupperA₀]
    change upperUnit origin *
        (upperRegularized origin / upperUnit origin) =
      upperRegularized origin
    field_simp [hupperUnitNe]
  have hlowerTrackingRegularized : Tendsto (fun n ↦
      lowerPrimary n - lowerRegularized (p n)) atTop (nhds 0) := by
    have ht := (hlowerAAt.sub
      hlowerRegularizedContDiff.continuousAt).tendsto.comp hp
    change Tendsto (fun n ↦ lowerA (p n) - lowerRegularized (p n))
      atTop (nhds (lowerA origin - lowerRegularized origin)) at ht
    rw [hlowerCenter, sub_self] at ht
    simpa only [lowerPrimary] using ht
  have hupperTrackingRegularized : Tendsto (fun n ↦
      upperPrimary n - upperRegularized (p n)) atTop (nhds 0) := by
    have ht := ((hupperUnitContDiff.continuousAt.mul hupperAAt).sub
      hupperRegularizedContDiff.continuousAt).tendsto.comp hp
    change Tendsto (fun n ↦
      upperUnit (p n) * upperA (p n) - upperRegularized (p n)) atTop
        (nhds (upperUnit origin * upperA origin -
          upperRegularized origin)) at ht
    rw [hupperCenter, sub_self] at ht
    simpa only [upperPrimary] using ht
  have hlowerRegularizedSample (n : ℕ) :
      lowerRegularized (p n) =
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap
      hsum (hwSum (phi n)) (hwNonneg (phi n) alpha)
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    change sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight base alpha pivot (p n))
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n))
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n)) = _
    rw [show sixNodeOneFaceWeight base alpha pivot (p n) = w (phi n) by
        simpa only [p] using hweight,
      show sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1,
      show sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
    exact (data.rootPrincipalCoefficients_eq_regularized
      hord (phi n)).1.symm
  have hupperRegularizedSample (n : ℕ) :
      upperRegularized (p n) =
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n)) := by
    have hweight := sixNodeOneFaceWeight_sourceOfWeight hbaseAlpha hap
      hsum (hwSum (phi n)) (hwNonneg (phi n) alpha)
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    change sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight base alpha pivot (p n))
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n))
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n)) = _
    rw [show sixNodeOneFaceWeight base alpha pivot (p n) = w (phi n) by
        simpa only [p] using hweight,
      show sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1,
      show sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n) =
          sigma (phi n) by simpa only [p] using hroots.2]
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
      (nhds (lowerB origin)) := by
    have ht := hlowerBAt.tendsto.comp hp
    change Tendsto (fun n ↦ lowerB (p n)) atTop
      (nhds (lowerB origin)) at ht
    exact ht
  have hupperTransverseTendsto : Tendsto upperTransverse atTop
      (nhds (upperUnit origin * upperB origin)) := by
    have ht :=
      (hupperUnitContDiff.continuousAt.mul hupperBAt).tendsto.comp hp
    change Tendsto (fun n ↦ upperUnit (p n) * upperB (p n)) atTop
      (nhds (upperUnit origin * upperB origin)) at ht
    exact ht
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
    filter_upwards [hlowerBound, hupperBound] with n hlower hupper
    exact ⟨hlower.trans (le_max_left _ _),
      hupper.trans (le_max_right _ _)⟩
  have hrecovery :=
    eventually_sixNodeOneFaceUpper_endpoint_recovery_full_neighborhood
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hdet henergyPos.ne' hdetNext henergyNext hP hK horder
  have hlocalColon : ∀ᶠ n in atTop,
      sixNodeOneFaceLowerRootGapNormalizedIncrement
            lam base alpha pivot (p n) =
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot (p n) *
            lowerA (p n) +
          sixNodeUpperRootGapWeight lam
              (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n)) *
            sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot (p n) ^ 2 * lowerB (p n) ∧
      sixNodeOneFaceUpperRootIncrement lam base alpha pivot (p n) =
        (p n).2 ^ 2 *
          (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot (p n) *
              upperA (p n) +
            sixNodeLowerRootGapWeight lam
                (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n)) *
              sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot (p n) ^ 2 * upperB (p n)) ∧
      (p n).2 ^ 2 = upperUnit (p n) *
        sixNodeUpperRootGapWeight lam
          (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p n)) := by
    exact hp.eventually (hlowerColon.and (hupperColon.and
      (by simpa only [upperUnit, origin] using hrecovery)))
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
    have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
      hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    have hlowerNormal :=
      data.sixNodeOneFaceCurrentLowerMovingNormal_sourceOfWeight_eq
        hord hbaseAlpha hap hsum hwSum hwNonneg (phi n)
    have hupperNormal :=
      data.sixNodeOneFaceCurrentUpperMovingNormal_sourceOfWeight_eq
        hord hbaseAlpha hap hsum hwSum hwNonneg (phi n)
    have hlowerIncrement := sixNodeOneFaceLowerRootIncrement_sourceOfWeight_eq
      hord hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    have hupperIncrement := sixNodeOneFaceUpperRootIncrement_sourceOfWeight_eq
      hord hbaseAlpha hap hsum data hwSum hwNonneg (phi n)
    have hlowerGapNe : sixNodeLowerRootGapWeight lam (rho (phi n)) ≠ 0 :=
      (sixNodeLowerRootGapWeight_pos (data.root0 (phi n)).2.1).ne'
    constructor
    · have hnormalized := hn.1
      unfold sixNodeOneFaceLowerRootGapNormalizedIncrement at hnormalized
      have hmul := (div_eq_iff (by
        rw [show sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p n) =
          rho (phi n) by simpa only [p] using hroots.1]
        exact hlowerGapNe)).mp hnormalized
      calc
        rhoReturn (phi n) - rho (phi n) =
            sixNodeOneFaceLowerRootIncrement lam base alpha pivot (p n) := by
              simpa only [p] using hlowerIncrement.symm
        _ = (sixNodeOneFaceCurrentLowerMovingNormal
                lam base alpha pivot (p n) * lowerA (p n) +
              sixNodeUpperRootGapWeight lam
                (sixNodeOneFaceCurrentUpperRoot
                  lam base alpha pivot (p n)) *
                sixNodeOneFaceCurrentUpperMovingNormal
                  lam base alpha pivot (p n) ^ 2 * lowerB (p n)) *
            sixNodeLowerRootGapWeight lam
              (sixNodeOneFaceCurrentLowerRoot
                lam base alpha pivot (p n)) := hmul
        _ = sixNodeLowerRootGapWeight lam (rho (phi n)) *
            (data.lowerIncomingNormal (phi n) * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (phi n)) *
                data.upperIncomingNormal (phi n) ^ 2 *
                  lowerTransverse n) := by
          rw [show sixNodeOneFaceCurrentLowerRoot
              lam base alpha pivot (p n) = rho (phi n) by
                simpa only [p] using hroots.1,
            show sixNodeOneFaceCurrentUpperRoot
              lam base alpha pivot (p n) = sigma (phi n) by
                simpa only [p] using hroots.2,
            show sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot (p n) =
                data.lowerIncomingNormal (phi n) by
                  simpa only [p] using hlowerNormal,
            show sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot (p n) =
                data.upperIncomingNormal (phi n) by
                  simpa only [p] using hupperNormal]
          dsimp only [lowerPrimary, lowerTransverse]
          ring
    · calc
        sigmaReturn (phi n) - sigma (phi n) =
            sixNodeOneFaceUpperRootIncrement lam base alpha pivot (p n) := by
              simpa only [p] using hupperIncrement.symm
        _ = (p n).2 ^ 2 *
            (sixNodeOneFaceCurrentUpperMovingNormal
                  lam base alpha pivot (p n) * upperA (p n) +
              sixNodeLowerRootGapWeight lam
                  (sixNodeOneFaceCurrentLowerRoot
                    lam base alpha pivot (p n)) *
                sixNodeOneFaceCurrentLowerMovingNormal
                  lam base alpha pivot (p n) ^ 2 * upperB (p n)) := hn.2.1
        _ = sixNodeUpperRootGapWeight lam (sigma (phi n)) *
            (data.upperIncomingNormal (phi n) * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho (phi n)) *
                data.lowerIncomingNormal (phi n) ^ 2 *
                  upperTransverse n) := by
          rw [hn.2.2]
          rw [show sixNodeOneFaceCurrentLowerRoot
              lam base alpha pivot (p n) = rho (phi n) by
                simpa only [p] using hroots.1,
            show sixNodeOneFaceCurrentUpperRoot
              lam base alpha pivot (p n) = sigma (phi n) by
                simpa only [p] using hroots.2,
            show sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot (p n) =
                data.lowerIncomingNormal (phi n) by
                  simpa only [p] using hlowerNormal,
            show sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot (p n) =
                data.upperIncomingNormal (phi n) by
                  simpa only [p] using hupperNormal]
          dsimp only [upperPrimary, upperTransverse]
          ring
  exact ⟨crossBound, hcrossBound, ⟨{
    lowerPrimary := lowerPrimary
    upperPrimary := upperPrimary
    lowerTransverse := lowerTransverse
    upperTransverse := upperTransverse
    lowerTracking := hlowerTracking
    upperTracking := hupperTracking
    transverseBound := htransverseBound
    colon := hcolon }⟩⟩

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject

