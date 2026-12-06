module

public import ProofProject.SixNodeOneFaceNearbyActualPrimaryColonSampling

@[expose] public section


/-!
# Locally uniform one-face actual-primary samplers

The signed one-face colons are local germs at a fixed boundary state.  This
module turns such a germ into an ambient open weight neighbourhood with one
transverse bound chosen before the convergent subsequence and its nearby
fixed target are selected.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodePseudoOrbitFactorSequenceData

structure OneFaceLowerDeletedLocalColonGood
    (lam center : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (crossBound : ℝ) (p : SixNodeOneFaceWeightChartSpace alpha) : Prop where
  lowerA_continuous : ContinuousAt lowerA p
  lowerB_continuous : ContinuousAt lowerB p
  upperA_continuous : ContinuousAt upperA p
  upperB_continuous : ContinuousAt upperB p
  lowerUnit_continuous : ContinuousAt
    (sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot) p
  lowerRegularized_continuous : ContinuousAt
    (sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot) p
  upperRegularized_continuous : ContinuousAt
    (sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot) p
  lower_fixed :
    sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
    sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
    sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p * lowerA p =
      sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot p
  upper_fixed :
    sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
    sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
    upperA p =
      sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot p
  lower_colon :
    sixNodeOneFaceLowerRootIncrement lam center alpha pivot p =
      p.2 ^ 2 *
        (sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p *
            lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p) *
            sixNodeOneFaceCurrentUpperMovingNormal
              lam center alpha pivot p ^ 2 * lowerB p)
  upper_colon :
    sixNodeOneFaceUpperRootGapNormalizedIncrement lam center alpha pivot p =
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p *
          upperA p +
        sixNodeLowerRootGapWeight lam
            (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p) *
          sixNodeOneFaceCurrentLowerMovingNormal
            lam center alpha pivot p ^ 2 * upperB p
  recovery : p.2 ^ 2 =
    sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p *
      sixNodeLowerRootGapWeight lam
        (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p)
  transverse_bound :
    |sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p * lowerB p| ≤
        crossBound ∧
      |upperB p| ≤ crossBound

/-- The recovery unit and the two regularized primary coefficients are
continuous on one common lower-endpoint neighbourhood; the unit stays
nonzero there. -/
theorem eventually_oneFaceLowerDeleted_chartRegularity
    {lam center : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hdet : (finiteMomentGram 3 lam center).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam center)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam center))
    (hK : sixNodeExplicitRecoveredQuadratic lam center =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀) (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4)) :
    (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot) p) ∧
    (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot) p) ∧
    (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot) p) ∧
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p ≠ 0 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : SixNodeOneFaceWeightChartSpace alpha → Fin 6 → ℝ :=
    sixNodeOneFaceWeight center alpha pivot
  let rhoF : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam center alpha pivot
  let sigmaF : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam center alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight center alpha pivot).contDiffAt
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hK horder
  have hrhoF : ContDiffAt ℝ ⊤ rhoF origin := by
    simpa only [rhoF, origin] using hrhoA.contDiffAt
  have hsigmaF : ContDiffAt ℝ ⊤ sigmaF origin := by
    simpa only [sigmaF, origin] using hsigmaA.contDiffAt
  obtain ⟨hrho₀, hsigma₀'⟩ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : ContDiffAt ℝ ⊤
      (fun q ↦ (W q, (rhoF q, sigmaF q))) origin :=
    hW.prodMk (hrhoF.prodMk hsigmaF)
  have hstate₀ : (W origin, (rhoF origin, sigmaF origin)) =
      (center, (lam alpha, sigma₀)) := by
    apply Prod.ext
    · simpa only [W, origin] using
        sixNodeOneFaceWeight_origin center alpha pivot
    · apply Prod.ext
      · simpa only [rhoF, origin] using hrho₀
      · simpa only [sigmaF, origin] using hsigma₀'
  have hunit : ContDiffAt ℝ ⊤
      (sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot) origin := by
    have hout := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord halpha hdet hP (sigma := sigma₀)
    rw [← hstate₀] at hout
    exact hout.comp origin hstate
  have hlower : ContDiffAt ℝ ⊤
      (sixNodeOneFaceLowerRootRegularizedPrincipal
        lam center alpha pivot) origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergyPos.ne' horder.ne
    rw [← hstate₀] at hout
    exact hout.comp origin hstate
  have hupper : ContDiffAt ℝ ⊤
      (sixNodeOneFaceUpperRootRegularizedPrincipal
        lam center alpha pivot) origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergyPos.ne' horder.ne
    rw [← hstate₀] at hout
    exact hout.comp origin hstate
  have hunitNe := (contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
    (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
      henergyPos hP hK horder hsigma).2
  refine ⟨?_, ?_, ?_, hunitNe⟩
  · filter_upwards [hunit.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hlower.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hupper.eventually (by norm_num)] with p hp
    exact hp.continuousAt

/-- Local-uniform envelope for a lower-deleted one-face colon. -/
theorem exists_oneFaceLowerDeleted_localUniform_actualPrimary_neighborhood
    {lam center : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (hcenterAlpha : center alpha = 0)
    (hap : alpha ≠ pivot)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (hlowerAContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt lowerA p)
    (hlowerBContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt lowerB p)
    (hupperAContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt upperA p)
    (hupperBContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt upperB p)
    (hlowerUnitContinuous : ∀ᶠ p in nhds
        (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot) p)
    (hlowerRegularizedContinuous : ∀ᶠ p in nhds
        (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot) p)
    (hupperRegularizedContinuous : ∀ᶠ p in nhds
        (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot) p)
    (hlowerFixed : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p * lowerA p =
        sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot p)
    (hupperFixed : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      upperA p =
        sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot p)
    (hlowerColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceLowerRootIncrement lam center alpha pivot p =
        p.2 ^ 2 *
          (sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p *
              lowerA p +
            sixNodeUpperRootGapWeight lam
                (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p) *
              sixNodeOneFaceCurrentUpperMovingNormal
                lam center alpha pivot p ^ 2 * lowerB p))
    (hupperColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceUpperRootGapNormalizedIncrement lam center alpha pivot p =
        sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p *
            upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p) *
            sixNodeOneFaceCurrentLowerMovingNormal
              lam center alpha pivot p ^ 2 * upperB p)
    (hrecovery : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      p.2 ^ 2 =
        sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p *
          sixNodeLowerRootGapWeight lam
            (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p)) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (htargetSum : ∑ i : Fin 6, target i = 1) →
          (∀ i, 0 ≤ target i) →
          ((finiteMomentGram 3 lam target).det ≠ 0) →
          (threeStepWeightEnergy lam target ≠ 0) →
          ((finiteMomentGram 3 lam
              (threeStepWeightMap lam target)).det ≠ 0) →
          (threeStepWeightEnergy lam (threeStepWeightMap lam target) ≠ 0) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let lowerUnit : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot
  have hlowerProductAt : ContinuousAt (fun p ↦ lowerUnit p * lowerB p) origin :=
    hlowerUnitContinuous.self_of_nhds.mul hlowerBContinuous.self_of_nhds
  have hupperBAt : ContinuousAt upperB origin :=
    hupperBContinuous.self_of_nhds
  let crossBound := max (|lowerUnit origin * lowerB origin| + 1)
    (|upperB origin| + 1)
  have hcrossBound : 0 ≤ crossBound :=
    (by positivity : 0 ≤ |lowerUnit origin * lowerB origin| + 1).trans
      (le_max_left _ _)
  have hlowerAbs := (continuous_abs.tendsto
    (lowerUnit origin * lowerB origin)).comp hlowerProductAt.tendsto
  have hupperAbs := (continuous_abs.tendsto (upperB origin)).comp
    hupperBAt.tendsto
  have hlowerBound : ∀ᶠ p in nhds origin,
      |lowerUnit p * lowerB p| ≤ crossBound := by
    have hlt : ∀ᶠ p in nhds origin,
        |lowerUnit p * lowerB p| < |lowerUnit origin * lowerB origin| + 1 :=
      (tendsto_order.1 hlowerAbs).2 _ (by linarith)
    exact hlt.mono fun _ hp ↦ hp.le.trans (le_max_left _ _)
  have hupperBound : ∀ᶠ p in nhds origin,
      |upperB p| ≤ crossBound := by
    have hlt : ∀ᶠ p in nhds origin,
        |upperB p| < |upperB origin| + 1 :=
      (tendsto_order.1 hupperAbs).2 _ (by linarith)
    exact hlt.mono fun _ hp ↦ hp.le.trans (le_max_right _ _)
  have hgood : ∀ᶠ p in nhds origin,
      OneFaceLowerDeletedLocalColonGood lam center alpha pivot
        lowerA lowerB upperA upperB crossBound p := by
    filter_upwards [hlowerAContinuous, hlowerBContinuous,
      hupperAContinuous, hupperBContinuous, hlowerUnitContinuous,
      hlowerRegularizedContinuous, hupperRegularizedContinuous,
      hlowerFixed, hupperFixed, hlowerColon, hupperColon, hrecovery,
      hlowerBound, hupperBound] with p hla hlb hua hub hlu hlr hur hlf huf
        hlc huc hrec hlbd hubd
    exact {
      lowerA_continuous := hla
      lowerB_continuous := hlb
      upperA_continuous := hua
      upperB_continuous := hub
      lowerUnit_continuous := hlu
      lowerRegularized_continuous := hlr
      upperRegularized_continuous := hur
      lower_fixed := hlf
      upper_fixed := huf
      lower_colon := hlc
      upper_colon := huc
      recovery := hrec
      transverse_bound := ⟨hlbd, hubd⟩ }
  obtain ⟨V, hVsub, hVopen, horiginV⟩ := mem_nhds_iff.mp hgood
  let source := sixNodeOneFaceAmbientSource center alpha pivot
    hcenterAlpha hap hcenterSum
  let U : Set (Fin 6 → ℝ) := source ⁻¹' V
  have hUopen : IsOpen U := hVopen.preimage
    (continuous_sixNodeOneFaceAmbientSource center alpha pivot
      hcenterAlpha hap hcenterSum)
  have hcenterU : center ∈ U := by
    change source center ∈ V
    simpa only [source, sixNodeOneFaceAmbientSource_self] using horiginV
  refine ⟨U, hUopen, hcenterU, crossBound, hcrossBound, ?_⟩
  intro phi target htargetSum htargetNonneg htargetDet htargetEnergy
    htargetDetNext htargetEnergyNext htargetFixed hwSum hwNonneg hw htargetU
  let pTarget := sixNodeOneFaceSourceOfWeight center alpha pivot
    hcenterAlpha hap hcenterSum target htargetSum
  have hsourceTarget : source target = pTarget := by
    simpa only [source, pTarget] using
      sixNodeOneFaceAmbientSource_eq_sourceOfWeight
        hcenterAlpha hap hcenterSum htargetSum
  have hpTargetV : pTarget ∈ V := by
    rw [← hsourceTarget]
    exact htargetU
  have hVmem : ∀ᶠ p in nhds pTarget, p ∈ V :=
    hVopen.mem_nhds hpTargetV
  have hgoodAt : ∀ᶠ p in nhds pTarget,
      OneFaceLowerDeletedLocalColonGood lam center alpha pivot
        lowerA lowerB upperA upperB crossBound p :=
    hVmem.mono fun _ hp ↦ hVsub hp
  have hgoodTarget := hgoodAt.self_of_nhds
  have hweight : sixNodeOneFaceWeight center alpha pivot pTarget = target := by
    simpa only [pTarget] using sixNodeOneFaceWeight_sourceOfWeight
      hcenterAlpha hap hcenterSum htargetSum (htargetNonneg alpha)
  have hnormal : sixNodeExplicitFactorNormal lam target = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hord.injective htargetDet htargetEnergy htargetDetNext
        htargetEnergyNext htargetFixed).2.2
  have hlowerNormal :
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot pTarget = 0 := by
    simp [sixNodeOneFaceCurrentLowerMovingNormal, hweight, hnormal]
  have hupperNormal :
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot pTarget = 0 := by
    simp [sixNodeOneFaceCurrentUpperMovingNormal, hweight, hnormal]
  have hlowerAeq := hgoodTarget.lower_fixed hlowerNormal hupperNormal
  have hupperAeq := hgoodTarget.upper_fixed hupperNormal hlowerNormal
  exact data.nonempty_actualPrimarySubsequenceWitnessData_of_oneFaceLowerDeleted_localColons_at
    phi hord hcenterAlpha hap hcenterSum htargetSum hwSum hwNonneg hw
      lowerA lowerB upperA upperB crossBound hcrossBound
      hgoodTarget.lowerA_continuous hgoodTarget.upperA_continuous
      hgoodTarget.lowerUnit_continuous
      hgoodTarget.lowerRegularized_continuous
      hgoodTarget.upperRegularized_continuous hlowerAeq hupperAeq
      (hgoodAt.mono fun _ hp ↦ hp.lower_colon)
      (hgoodAt.mono fun _ hp ↦ hp.upper_colon)
      (hgoodAt.mono fun _ hp ↦ hp.recovery)
      (hgoodAt.mono fun _ hp ↦ hp.transverse_bound)

/-- Promote any pair of locally continuous lower-deleted one-face colons to
one ambient neighbourhood and one subsequence-independent bound. -/
theorem
    exists_oneFaceLowerDeleted_localUniform_actualPrimary_neighborhood_of_localColons
    {lam center : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hap : alpha ≠ pivot)
    (hcenterAlpha : center alpha = 0)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (hdet : (finiteMomentGram 3 lam center).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam center)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam center)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam center) ≠ 0)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam center))
    (hK : sixNodeExplicitRecoveredQuadratic lam center =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (hlowerAContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt lowerA p)
    (hlowerBContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt lowerB p)
    (hupperAContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt upperA p)
    (hupperBContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt upperB p)
    (hlowerFixed : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      lowerA p = sixNodeOneFaceLowerRootRecoveredPrimary
        lam center alpha pivot p)
    (hupperFixed : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      upperA p = sixNodeOneFaceUpperRootRegularizedPrincipal
        lam center alpha pivot p)
    (hlowerColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceLowerRootIncrement lam center alpha pivot p =
        p.2 ^ 2 *
          (sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p *
              lowerA p +
            sixNodeUpperRootGapWeight lam
                (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p) *
              sixNodeOneFaceCurrentUpperMovingNormal
                lam center alpha pivot p ^ 2 * lowerB p))
    (hupperColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceUpperRootGapNormalizedIncrement lam center alpha pivot p =
        sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p *
            upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p) *
            sixNodeOneFaceCurrentLowerMovingNormal
              lam center alpha pivot p ^ 2 * upperB p) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (∑ i : Fin 6, target i = 1) →
          (∀ i, 0 ≤ target i) →
          ((finiteMomentGram 3 lam target).det ≠ 0) →
          (threeStepWeightEnergy lam target ≠ 0) →
          ((finiteMomentGram 3 lam
              (threeStepWeightMap lam target)).det ≠ 0) →
          (threeStepWeightEnergy lam (threeStepWeightMap lam target) ≠ 0) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  obtain ⟨hunitContinuous, hlowerRegularizedContinuous,
      hupperRegularizedContinuous, hunitNe⟩ :=
    eventually_oneFaceLowerDeleted_chartRegularity hord halpha hdet
      henergyPos hP hK horder hsigma
  have hlowerFixed' : ∀ᶠ p in nhds
      (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceLowerRootRecoveryUnit lam center alpha pivot p * lowerA p =
        sixNodeOneFaceLowerRootRegularizedPrincipal
          lam center alpha pivot p := by
    filter_upwards [hlowerFixed, hunitNe] with p hfixedP hunitP
    intro hlower hupper
    rw [hfixedP hlower hupper]
    unfold sixNodeOneFaceLowerRootRecoveredPrimary
    field_simp [hunitP]
  have hrecovery :=
    eventually_sixNodeOneFaceLower_endpoint_recovery_full_neighborhood
      (alpha := alpha) (pivot := pivot) hord halpha hap hcenterAlpha
        hdet henergyPos.ne' hdetNext henergyNext hP hK horder
  exact data.exists_oneFaceLowerDeleted_localUniform_actualPrimary_neighborhood
    hord hcenterAlpha hap hcenterSum lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hunitContinuous hlowerRegularizedContinuous hupperRegularizedContinuous
      hlowerFixed' hupperFixed hlowerColon hupperColon hrecovery

structure OneFaceUpperDeletedLocalColonGood
    (lam center : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (crossBound : ℝ) (p : SixNodeOneFaceWeightChartSpace alpha) : Prop where
  lowerA_continuous : ContinuousAt lowerA p
  lowerB_continuous : ContinuousAt lowerB p
  upperA_continuous : ContinuousAt upperA p
  upperB_continuous : ContinuousAt upperB p
  upperUnit_continuous : ContinuousAt
    (sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot) p
  lowerRegularized_continuous : ContinuousAt
    (sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot) p
  upperRegularized_continuous : ContinuousAt
    (sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot) p
  lower_fixed :
    sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
    sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
    lowerA p =
      sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot p
  upper_fixed :
    sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
    sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
    sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p * upperA p =
      sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot p
  lower_colon :
    sixNodeOneFaceLowerRootGapNormalizedIncrement lam center alpha pivot p =
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p *
          lowerA p +
        sixNodeUpperRootGapWeight lam
            (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p) *
          sixNodeOneFaceCurrentUpperMovingNormal
            lam center alpha pivot p ^ 2 * lowerB p
  upper_colon :
    sixNodeOneFaceUpperRootIncrement lam center alpha pivot p =
      p.2 ^ 2 *
        (sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p *
            upperA p +
          sixNodeLowerRootGapWeight lam
              (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p) *
            sixNodeOneFaceCurrentLowerMovingNormal
              lam center alpha pivot p ^ 2 * upperB p)
  recovery : p.2 ^ 2 =
    sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p *
      sixNodeUpperRootGapWeight lam
        (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p)
  transverse_bound :
    |lowerB p| ≤ crossBound ∧
      |sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p * upperB p| ≤
        crossBound

/-- Upper-endpoint counterpart of
`eventually_oneFaceLowerDeleted_chartRegularity`. -/
theorem eventually_oneFaceUpperDeleted_chartRegularity
    {lam center : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hdet : (finiteMomentGram 3 lam center).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam center)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam center))
    (hK : sixNodeExplicitRecoveredQuadratic lam center =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha) (hrho : rho₀ ∈ Ioo (lam 1) (lam 2)) :
    (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot) p) ∧
    (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot) p) ∧
    (∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot) p) ∧
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p ≠ 0 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : SixNodeOneFaceWeightChartSpace alpha → Fin 6 → ℝ :=
    sixNodeOneFaceWeight center alpha pivot
  let rhoF : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam center alpha pivot
  let sigmaF : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam center alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight center alpha pivot).contDiffAt
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergyPos.ne'
      hK horder
  have hrhoF : ContDiffAt ℝ ⊤ rhoF origin := by
    simpa only [rhoF, origin] using hrhoA.contDiffAt
  have hsigmaF : ContDiffAt ℝ ⊤ sigmaF origin := by
    simpa only [sigmaF, origin] using hsigmaA.contDiffAt
  obtain ⟨hrho₀', hsigma₀⟩ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : ContDiffAt ℝ ⊤
      (fun q ↦ (W q, (rhoF q, sigmaF q))) origin :=
    hW.prodMk (hrhoF.prodMk hsigmaF)
  have hstate₀ : (W origin, (rhoF origin, sigmaF origin)) =
      (center, (rho₀, lam alpha)) := by
    apply Prod.ext
    · simpa only [W, origin] using
        sixNodeOneFaceWeight_origin center alpha pivot
    · apply Prod.ext
      · simpa only [rhoF, origin] using hrho₀'
      · simpa only [sigmaF, origin] using hsigma₀
  have hunit : ContDiffAt ℝ ⊤
      (sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot) origin := by
    have hout := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord halpha hdet hP (rho := rho₀)
    rw [← hstate₀] at hout
    exact hout.comp origin hstate
  have hlower : ContDiffAt ℝ ⊤
      (sixNodeOneFaceLowerRootRegularizedPrincipal
        lam center alpha pivot) origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergyPos.ne' horder.ne
    rw [← hstate₀] at hout
    exact hout.comp origin hstate
  have hupper : ContDiffAt ℝ ⊤
      (sixNodeOneFaceUpperRootRegularizedPrincipal
        lam center alpha pivot) origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergyPos.ne' horder.ne
    rw [← hstate₀] at hout
    exact hout.comp origin hstate
  have hunitNe := (contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
    (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
      henergyPos hP hK horder hrho).2
  refine ⟨?_, ?_, ?_, hunitNe⟩
  · filter_upwards [hunit.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hlower.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hupper.eventually (by norm_num)] with p hp
    exact hp.continuousAt

/-- Local-uniform envelope for an upper-deleted one-face colon. -/
theorem exists_oneFaceUpperDeleted_localUniform_actualPrimary_neighborhood
    {lam center : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (hcenterAlpha : center alpha = 0)
    (hap : alpha ≠ pivot)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (hlowerAContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt lowerA p)
    (hlowerBContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt lowerB p)
    (hupperAContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt upperA p)
    (hupperBContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt upperB p)
    (hupperUnitContinuous : ∀ᶠ p in nhds
        (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot) p)
    (hlowerRegularizedContinuous : ∀ᶠ p in nhds
        (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot) p)
    (hupperRegularizedContinuous : ∀ᶠ p in nhds
        (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt
        (sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot) p)
    (hlowerFixed : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      lowerA p =
        sixNodeOneFaceLowerRootRegularizedPrincipal lam center alpha pivot p)
    (hupperFixed : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p * upperA p =
        sixNodeOneFaceUpperRootRegularizedPrincipal lam center alpha pivot p)
    (hlowerColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceLowerRootGapNormalizedIncrement lam center alpha pivot p =
        sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p *
            lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p) *
            sixNodeOneFaceCurrentUpperMovingNormal
              lam center alpha pivot p ^ 2 * lowerB p)
    (hupperColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceUpperRootIncrement lam center alpha pivot p =
        p.2 ^ 2 *
          (sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p *
              upperA p +
            sixNodeLowerRootGapWeight lam
                (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p) *
              sixNodeOneFaceCurrentLowerMovingNormal
                lam center alpha pivot p ^ 2 * upperB p))
    (hrecovery : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      p.2 ^ 2 =
        sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p *
          sixNodeUpperRootGapWeight lam
            (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p)) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (htargetSum : ∑ i : Fin 6, target i = 1) →
          (∀ i, 0 ≤ target i) →
          ((finiteMomentGram 3 lam target).det ≠ 0) →
          (threeStepWeightEnergy lam target ≠ 0) →
          ((finiteMomentGram 3 lam
              (threeStepWeightMap lam target)).det ≠ 0) →
          (threeStepWeightEnergy lam (threeStepWeightMap lam target) ≠ 0) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let upperUnit : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot
  have hlowerBAt : ContinuousAt lowerB origin :=
    hlowerBContinuous.self_of_nhds
  have hupperProductAt : ContinuousAt (fun p ↦ upperUnit p * upperB p) origin :=
    hupperUnitContinuous.self_of_nhds.mul hupperBContinuous.self_of_nhds
  let crossBound := max (|lowerB origin| + 1)
    (|upperUnit origin * upperB origin| + 1)
  have hcrossBound : 0 ≤ crossBound :=
    (by positivity : 0 ≤ |lowerB origin| + 1).trans (le_max_left _ _)
  have hlowerAbs := (continuous_abs.tendsto (lowerB origin)).comp
    hlowerBAt.tendsto
  have hupperAbs := (continuous_abs.tendsto
    (upperUnit origin * upperB origin)).comp hupperProductAt.tendsto
  have hlowerBound : ∀ᶠ p in nhds origin,
      |lowerB p| ≤ crossBound := by
    have hlt : ∀ᶠ p in nhds origin,
        |lowerB p| < |lowerB origin| + 1 :=
      (tendsto_order.1 hlowerAbs).2 _ (by linarith)
    exact hlt.mono fun _ hp ↦ hp.le.trans (le_max_left _ _)
  have hupperBound : ∀ᶠ p in nhds origin,
      |upperUnit p * upperB p| ≤ crossBound := by
    have hlt : ∀ᶠ p in nhds origin,
        |upperUnit p * upperB p| < |upperUnit origin * upperB origin| + 1 :=
      (tendsto_order.1 hupperAbs).2 _ (by linarith)
    exact hlt.mono fun _ hp ↦ hp.le.trans (le_max_right _ _)
  have hgood : ∀ᶠ p in nhds origin,
      OneFaceUpperDeletedLocalColonGood lam center alpha pivot
        lowerA lowerB upperA upperB crossBound p := by
    filter_upwards [hlowerAContinuous, hlowerBContinuous,
      hupperAContinuous, hupperBContinuous, hupperUnitContinuous,
      hlowerRegularizedContinuous, hupperRegularizedContinuous,
      hlowerFixed, hupperFixed, hlowerColon, hupperColon, hrecovery,
      hlowerBound, hupperBound] with p hla hlb hua hub huu hlr hur hlf huf
        hlc huc hrec hlbd hubd
    exact {
      lowerA_continuous := hla
      lowerB_continuous := hlb
      upperA_continuous := hua
      upperB_continuous := hub
      upperUnit_continuous := huu
      lowerRegularized_continuous := hlr
      upperRegularized_continuous := hur
      lower_fixed := hlf
      upper_fixed := huf
      lower_colon := hlc
      upper_colon := huc
      recovery := hrec
      transverse_bound := ⟨hlbd, hubd⟩ }
  obtain ⟨V, hVsub, hVopen, horiginV⟩ := mem_nhds_iff.mp hgood
  let source := sixNodeOneFaceAmbientSource center alpha pivot
    hcenterAlpha hap hcenterSum
  let U : Set (Fin 6 → ℝ) := source ⁻¹' V
  have hUopen : IsOpen U := hVopen.preimage
    (continuous_sixNodeOneFaceAmbientSource center alpha pivot
      hcenterAlpha hap hcenterSum)
  have hcenterU : center ∈ U := by
    change source center ∈ V
    simpa only [source, sixNodeOneFaceAmbientSource_self] using horiginV
  refine ⟨U, hUopen, hcenterU, crossBound, hcrossBound, ?_⟩
  intro phi target htargetSum htargetNonneg htargetDet htargetEnergy
    htargetDetNext htargetEnergyNext htargetFixed hwSum hwNonneg hw htargetU
  let pTarget := sixNodeOneFaceSourceOfWeight center alpha pivot
    hcenterAlpha hap hcenterSum target htargetSum
  have hsourceTarget : source target = pTarget := by
    simpa only [source, pTarget] using
      sixNodeOneFaceAmbientSource_eq_sourceOfWeight
        hcenterAlpha hap hcenterSum htargetSum
  have hpTargetV : pTarget ∈ V := by
    rw [← hsourceTarget]
    exact htargetU
  have hVmem : ∀ᶠ p in nhds pTarget, p ∈ V :=
    hVopen.mem_nhds hpTargetV
  have hgoodAt : ∀ᶠ p in nhds pTarget,
      OneFaceUpperDeletedLocalColonGood lam center alpha pivot
        lowerA lowerB upperA upperB crossBound p :=
    hVmem.mono fun _ hp ↦ hVsub hp
  have hgoodTarget := hgoodAt.self_of_nhds
  have hweight : sixNodeOneFaceWeight center alpha pivot pTarget = target := by
    simpa only [pTarget] using sixNodeOneFaceWeight_sourceOfWeight
      hcenterAlpha hap hcenterSum htargetSum (htargetNonneg alpha)
  have hnormal : sixNodeExplicitFactorNormal lam target = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hord.injective htargetDet htargetEnergy htargetDetNext
        htargetEnergyNext htargetFixed).2.2
  have hlowerNormal :
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot pTarget = 0 := by
    simp [sixNodeOneFaceCurrentLowerMovingNormal, hweight, hnormal]
  have hupperNormal :
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot pTarget = 0 := by
    simp [sixNodeOneFaceCurrentUpperMovingNormal, hweight, hnormal]
  have hlowerAeq := hgoodTarget.lower_fixed hlowerNormal hupperNormal
  have hupperAeq := hgoodTarget.upper_fixed hupperNormal hlowerNormal
  exact data.nonempty_actualPrimarySubsequenceWitnessData_of_oneFaceUpperDeleted_localColons_at
    phi hord hcenterAlpha hap hcenterSum htargetSum hwSum hwNonneg hw
      lowerA lowerB upperA upperB crossBound hcrossBound
      hgoodTarget.lowerA_continuous hgoodTarget.upperA_continuous
      hgoodTarget.upperUnit_continuous
      hgoodTarget.lowerRegularized_continuous
      hgoodTarget.upperRegularized_continuous hlowerAeq hupperAeq
      (hgoodAt.mono fun _ hp ↦ hp.lower_colon)
      (hgoodAt.mono fun _ hp ↦ hp.upper_colon)
      (hgoodAt.mono fun _ hp ↦ hp.recovery)
      (hgoodAt.mono fun _ hp ↦ hp.transverse_bound)

/-- Promote any pair of locally continuous upper-deleted one-face colons to
one ambient neighbourhood and one subsequence-independent bound. -/
theorem
    exists_oneFaceUpperDeleted_localUniform_actualPrimary_neighborhood_of_localColons
    {lam center : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hap : alpha ≠ pivot)
    (hcenterAlpha : center alpha = 0)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (hdet : (finiteMomentGram 3 lam center).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam center)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam center)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam center) ≠ 0)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam center))
    (hK : sixNodeExplicitRecoveredQuadratic lam center =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2))
    (lowerA lowerB upperA upperB :
      SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (hlowerAContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt lowerA p)
    (hlowerBContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt lowerB p)
    (hupperAContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt upperA p)
    (hupperBContinuous : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      ContinuousAt upperB p)
    (hlowerFixed : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      lowerA p = sixNodeOneFaceLowerRootRegularizedPrincipal
        lam center alpha pivot p)
    (hupperFixed : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      upperA p = sixNodeOneFaceUpperRootRecoveredPrimary
        lam center alpha pivot p)
    (hlowerColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceLowerRootGapNormalizedIncrement lam center alpha pivot p =
        sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p *
            lowerA p +
          sixNodeUpperRootGapWeight lam
              (sixNodeOneFaceCurrentUpperRoot lam center alpha pivot p) *
            sixNodeOneFaceCurrentUpperMovingNormal
              lam center alpha pivot p ^ 2 * lowerB p)
    (hupperColon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceUpperRootIncrement lam center alpha pivot p =
        p.2 ^ 2 *
          (sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p *
              upperA p +
            sixNodeLowerRootGapWeight lam
                (sixNodeOneFaceCurrentLowerRoot lam center alpha pivot p) *
              sixNodeOneFaceCurrentLowerMovingNormal
                lam center alpha pivot p ^ 2 * upperB p)) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (∑ i : Fin 6, target i = 1) →
          (∀ i, 0 ≤ target i) →
          ((finiteMomentGram 3 lam target).det ≠ 0) →
          (threeStepWeightEnergy lam target ≠ 0) →
          ((finiteMomentGram 3 lam
              (threeStepWeightMap lam target)).det ≠ 0) →
          (threeStepWeightEnergy lam (threeStepWeightMap lam target) ≠ 0) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  obtain ⟨hunitContinuous, hlowerRegularizedContinuous,
      hupperRegularizedContinuous, hunitNe⟩ :=
    eventually_oneFaceUpperDeleted_chartRegularity hord halpha hdet
      henergyPos hP hK horder hrho
  have hupperFixed' : ∀ᶠ p in nhds
      (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentUpperMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceCurrentLowerMovingNormal lam center alpha pivot p = 0 →
      sixNodeOneFaceUpperRootRecoveryUnit lam center alpha pivot p * upperA p =
        sixNodeOneFaceUpperRootRegularizedPrincipal
          lam center alpha pivot p := by
    filter_upwards [hupperFixed, hunitNe] with p hfixedP hunitP
    intro hupper hlower
    rw [hfixedP hupper hlower]
    unfold sixNodeOneFaceUpperRootRecoveredPrimary
    field_simp [hunitP]
  have hrecovery :=
    eventually_sixNodeOneFaceUpper_endpoint_recovery_full_neighborhood
      (alpha := alpha) (pivot := pivot) hord halpha hap hcenterAlpha
        hdet henergyPos.ne' hdetNext henergyNext hP hK horder
  exact data.exists_oneFaceUpperDeleted_localUniform_actualPrimary_neighborhood
    hord hcenterAlpha hap hcenterSum lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hunitContinuous hlowerRegularizedContinuous hupperRegularizedContinuous
      hlowerFixed hupperFixed' hlowerColon hupperColon hrecovery

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
