module

public import ProofProject.SixNodeOneFaceRootOuterPuncturedJet
public import ProofProject.SixNodeOneFaceEndpointTransverseProductLimit
public import ProofProject.SixNodeSignedSourceRootOuterRegularizedJet

@[expose] public section


/-!
# Regularized one-face root-outer jets

The endpoint gap in the primary root-return coefficient is cancelled against
the missing-weight square by the endpoint recovery unit. The named
functions below are functions of the one-face weight chart, so their
continuity is available for compact gluing.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

set_option maxHeartbeats 10000000

def sixNodeOneFaceLowerRootRecoveryUnit
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeExplicitLowerEndpointRecoveryUnit alpha lam
    (sixNodeOneFaceWeight base alpha pivot p)
    (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
    (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)

def sixNodeOneFaceUpperRootRecoveryUnit
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeExplicitUpperEndpointRecoveryUnit alpha lam
    (sixNodeOneFaceWeight base alpha pivot p)
    (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
    (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)

def sixNodeOneFaceLowerRootRegularizedPrincipal
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeLowerRootRegularizedPrincipalCoefficient lam
    (sixNodeOneFaceWeight base alpha pivot p)
    (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
    (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)

def sixNodeOneFaceUpperRootRegularizedPrincipal
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeUpperRootRegularizedPrincipalCoefficient lam
    (sixNodeOneFaceWeight base alpha pivot p)
    (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
    (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)

def sixNodeOneFaceLowerRootRecoveredPrimary
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot p /
    sixNodeOneFaceLowerRootRecoveryUnit lam base alpha pivot p

def sixNodeOneFaceUpperRootRecoveredPrimary
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot p /
    sixNodeOneFaceUpperRootRecoveryUnit lam base alpha pivot p

def sixNodeOneFaceLowerRootRegularizedRemainder
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
      lam base alpha pivot p -
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p *
      sixNodeOneFaceLowerRootRecoveredPrimary lam base alpha pivot p

def sixNodeOneFaceUpperRootRegularizedRemainder
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
      lam base alpha pivot p -
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p *
      sixNodeOneFaceUpperRootRecoveredPrimary lam base alpha pivot p

/-- Smooth recovered primary on a lower one-face endpoint. -/
theorem contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma))
    (horder : lam alpha < sigma)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    ContDiffAt ℝ ⊤
        (sixNodeOneFaceLowerRootRecoveredPrimary
          lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceLowerRootRecoveryUnit
          lam base alpha pivot p ≠ 0 := by
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigmaF : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let unit : Source → ℝ :=
    sixNodeOneFaceLowerRootRecoveryUnit lam base alpha pivot
  let regularized : Source → ℝ :=
    sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  have hW0 : W origin = base := by simp [W, origin]
  obtain ⟨hrhoA, hsigmaA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  have hrho : ContDiffAt ℝ ⊤ rho origin := by
    simpa only [rho] using hrhoA.contDiffAt
  have hsigmaF : ContDiffAt ℝ ⊤ sigmaF origin := by
    simpa only [sigmaF] using hsigmaA.contDiffAt
  have hroots0 := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hrho0 : rho origin = lam alpha := by
    simpa only [rho] using hroots0.1
  have hsigma0 : sigmaF origin = sigma := by
    simpa only [sigmaF] using hroots0.2
  have hstate : ContDiffAt ℝ ⊤
      (fun p ↦ (W p, (rho p, sigmaF p))) origin :=
    hW.prodMk (hrho.prodMk hsigmaF)
  have hstate0 : (W origin, (rho origin, sigmaF origin)) =
      (base, (lam alpha, sigma)) := by
    rw [hW0, hrho0, hsigma0]
  have hunit : ContDiffAt ℝ ⊤ unit origin := by
    have hout := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord halpha hdet hP (sigma := sigma)
    rw [← hstate0] at hout
    change ContDiffAt ℝ ⊤ (fun p : Source ↦
      sixNodeExplicitLowerEndpointRecoveryUnit alpha lam (W p)
        (rho p) (sigmaF p)) origin
    simpa only [Function.comp_def] using hout.comp origin hstate
  have hregularized : ContDiffAt ℝ ⊤ regularized origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate0] at hout
    change ContDiffAt ℝ ⊤ (fun p : Source ↦
      sixNodeLowerRootRegularizedPrincipalCoefficient lam (W p)
        (rho p) (sigmaF p)) origin
    simpa only [Function.comp_def] using hout.comp origin hstate
  have hunit0 : 0 < unit origin := by
    have hpos := sixNodeExplicitLowerEndpointRecoveryUnit_oneFace_base_pos
      hord halpha henergyPos hP hsigma
    simpa only [unit, sixNodeOneFaceLowerRootRecoveryUnit, W, rho,
      sigmaF, hW0, hrho0, hsigma0] using hpos
  constructor
  · change ContDiffAt ℝ ⊤ (fun p : Source ↦
      regularized p / unit p) origin
    exact hregularized.div hunit hunit0.ne'
  · have hpos : ∀ᶠ p in nhds origin, 0 < unit p :=
      hunit.continuousAt (eventually_gt_nhds hunit0)
    exact hpos.mono fun _ hp ↦ hp.ne'

/-- Smooth recovered primary on an upper one-face endpoint. -/
theorem contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C (lam alpha)))
    (horder : rho < lam alpha)
    (hrho : rho ∈ Ioo (lam 1) (lam 2)) :
    ContDiffAt ℝ ⊤
        (sixNodeOneFaceUpperRootRecoveredPrimary
          lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
        sixNodeOneFaceUpperRootRecoveryUnit
          lam base alpha pivot p ≠ 0 := by
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rhoF : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigmaF : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let unit : Source → ℝ :=
    sixNodeOneFaceUpperRootRecoveryUnit lam base alpha pivot
  let regularized : Source → ℝ :=
    sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  have hW0 : W origin = base := by simp [W, origin]
  obtain ⟨hrhoA, hsigmaA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  have hrhoF : ContDiffAt ℝ ⊤ rhoF origin := by
    simpa only [rhoF] using hrhoA.contDiffAt
  have hsigmaF : ContDiffAt ℝ ⊤ sigmaF origin := by
    simpa only [sigmaF] using hsigmaA.contDiffAt
  have hroots0 := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hrho0 : rhoF origin = rho := by
    simpa only [rhoF] using hroots0.1
  have hsigma0 : sigmaF origin = lam alpha := by
    simpa only [sigmaF] using hroots0.2
  have hstate : ContDiffAt ℝ ⊤
      (fun p ↦ (W p, (rhoF p, sigmaF p))) origin :=
    hW.prodMk (hrhoF.prodMk hsigmaF)
  have hstate0 : (W origin, (rhoF origin, sigmaF origin)) =
      (base, (rho, lam alpha)) := by
    rw [hW0, hrho0, hsigma0]
  have hunit : ContDiffAt ℝ ⊤ unit origin := by
    have hout := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord halpha hdet hP (rho := rho)
    rw [← hstate0] at hout
    change ContDiffAt ℝ ⊤ (fun p : Source ↦
      sixNodeExplicitUpperEndpointRecoveryUnit alpha lam (W p)
        (rhoF p) (sigmaF p)) origin
    simpa only [Function.comp_def] using hout.comp origin hstate
  have hregularized : ContDiffAt ℝ ⊤ regularized origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate0] at hout
    change ContDiffAt ℝ ⊤ (fun p : Source ↦
      sixNodeUpperRootRegularizedPrincipalCoefficient lam (W p)
        (rhoF p) (sigmaF p)) origin
    simpa only [Function.comp_def] using hout.comp origin hstate
  have hunit0 : 0 < unit origin := by
    have hpos := sixNodeExplicitUpperEndpointRecoveryUnit_oneFace_base_pos
      hord halpha henergyPos hP hrho
    simpa only [unit, sixNodeOneFaceUpperRootRecoveryUnit, W, rhoF,
      sigmaF, hW0, hrho0, hsigma0] using hpos
  constructor
  · change ContDiffAt ℝ ⊤ (fun p : Source ↦
      regularized p / unit p) origin
    exact hregularized.div hunit hunit0.ne'
  · have hpos : ∀ᶠ p in nhds origin, 0 < unit p :=
      hunit.continuousAt (eventually_gt_nhds hunit0)
    exact hpos.mono fun _ hp ↦ hp.ne'

/-! ## Endpoint recovery on the punctured common-zero locus -/

/-- On a lower one-face chart, the signed-amplitude square is the
lower recovered-root gap times the smooth recovery unit whenever both moving
normals vanish and the amplitude is nonzero. -/
theorem eventually_sixNodeOneFaceLower_endpoint_recovery
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀) :
    let W := sixNodeOneFaceWeight base alpha pivot
    let rho := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
    let sigma := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
    let z := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        threeStepWeightEnergy lam (W p) ≠ 0 ∧
          rho p ≠ sigma p ∧
          p.2 ^ 2 = sixNodeLowerRootGapWeight lam (rho p) *
            sixNodeOneFaceLowerRootRecoveryUnit
              lam base alpha pivot p := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin, z p = 0 → s p = 0 →
    p.2 ≠ 0 → threeStepWeightEnergy lam (W p) ≠ 0 ∧
      rho p ≠ sigma p ∧
      p.2 ^ 2 = sixNodeLowerRootGapWeight lam (rho p) *
        sixNodeOneFaceLowerRootRecoveryUnit lam base alpha pivot p
  have hregular := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot) hdet henergy hdetNext henergyNext
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  have hrootOrder : ∀ᶠ p in nhds origin, rho p < sigma p := by
    have hroots0 := sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK horder
    have hcont := hsigmaA.continuousAt.sub hrhoA.continuousAt
    have hpos : 0 < sigma origin - rho origin := by
      change 0 <
        sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin -
          sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin
      rw [hroots0.1, hroots0.2]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hretained : ∀ᶠ p in nhds origin,
      ∀ i, i ≠ alpha → 0 < W p i := by
    simpa only [W, origin] using
      eventually_sixNodeOneFaceWeight_retained_positive
        (alpha := alpha) (pivot := pivot) hbaseRetained
  filter_upwards [hregular, hrootOrder, hretained] with p hreg hrs hret
  intro hz hs ha
  let w := W p
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hw : ∀ i, 0 < w i := by
    intro i
    by_cases hi : i = alpha
    · subst i
      rw [show w alpha = p.2 ^ 2 by
        simpa only [w, W] using
          sixNodeOneFaceWeight_alpha hbaseAlpha hap p]
      exact sq_pos_of_ne_zero ha
    · exact hret i hi
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeOneFaceWeight hsum alpha pivot p
  have hUrho : (sixNodeExplicitFactorNormal lam w).eval (rho p) = 0 := by
    simpa [w, W, rho, z,
      sixNodeOneFaceCurrentLowerMovingNormal] using hz
  have hUsigma : (sixNodeExplicitFactorNormal lam w).eval (sigma p) = 0 := by
    simpa [w, W, sigma, s,
      sixNodeOneFaceCurrentUpperMovingNormal] using hs
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hord.injective hreg.1 hreg.2.1
  have hKroots : K =
      (X - C (rho p)) * (X - C (sigma p)) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hrecover := sixNode_endpoint_recovery_pair_of_positive_common_factor_normal
    (gamma := alpha) (beta := (3 : Fin 6))
    hord halpha (Or.inl rfl) hreg hrs hw hmass hUrho hUsigma hKroots
  refine ⟨hreg.2.1, ne_of_lt hrs, ?_⟩
  have hweight : w alpha = p.2 ^ 2 := by
    simpa only [w, W] using
      sixNodeOneFaceWeight_alpha hbaseAlpha hap p
  rw [← hweight]
  simpa only [w, W, rho, sigma,
    sixNodeOneFaceLowerRootRecoveryUnit] using hrecover.1

/-- Reflected endpoint recovery for an upper one-face chart. -/
theorem eventually_sixNodeOneFaceUpper_endpoint_recovery
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha) :
    let W := sixNodeOneFaceWeight base alpha pivot
    let rho := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
    let sigma := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
    let z := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        threeStepWeightEnergy lam (W p) ≠ 0 ∧
          rho p ≠ sigma p ∧
          p.2 ^ 2 = sixNodeUpperRootGapWeight lam (sigma p) *
            sixNodeOneFaceUpperRootRecoveryUnit
              lam base alpha pivot p := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin, z p = 0 → s p = 0 →
    p.2 ≠ 0 → threeStepWeightEnergy lam (W p) ≠ 0 ∧
      rho p ≠ sigma p ∧
      p.2 ^ 2 = sixNodeUpperRootGapWeight lam (sigma p) *
        sixNodeOneFaceUpperRootRecoveryUnit lam base alpha pivot p
  have hregular := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot) hdet henergy hdetNext henergyNext
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  have hrootOrder : ∀ᶠ p in nhds origin, rho p < sigma p := by
    have hroots0 := sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK horder
    have hcont := hsigmaA.continuousAt.sub hrhoA.continuousAt
    have hpos : 0 < sigma origin - rho origin := by
      change 0 <
        sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin -
          sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin
      rw [hroots0.1, hroots0.2]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hretained : ∀ᶠ p in nhds origin,
      ∀ i, i ≠ alpha → 0 < W p i := by
    simpa only [W, origin] using
      eventually_sixNodeOneFaceWeight_retained_positive
        (alpha := alpha) (pivot := pivot) hbaseRetained
  filter_upwards [hregular, hrootOrder, hretained] with p hreg hrs hret
  intro hz hs ha
  let w := W p
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hw : ∀ i, 0 < w i := by
    intro i
    by_cases hi : i = alpha
    · subst i
      rw [show w alpha = p.2 ^ 2 by
        simpa only [w, W] using
          sixNodeOneFaceWeight_alpha hbaseAlpha hap p]
      exact sq_pos_of_ne_zero ha
    · exact hret i hi
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeOneFaceWeight hsum alpha pivot p
  have hUrho : (sixNodeExplicitFactorNormal lam w).eval (rho p) = 0 := by
    simpa [w, W, rho, s,
      sixNodeOneFaceCurrentLowerMovingNormal] using hs
  have hUsigma : (sixNodeExplicitFactorNormal lam w).eval (sigma p) = 0 := by
    simpa [w, W, sigma, z,
      sixNodeOneFaceCurrentUpperMovingNormal] using hz
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hord.injective hreg.1 hreg.2.1
  have hKroots : K =
      (X - C (rho p)) * (X - C (sigma p)) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hrecover := sixNode_endpoint_recovery_pair_of_positive_common_factor_normal
    (gamma := (1 : Fin 6)) (beta := alpha)
    hord (Or.inl rfl) halpha hreg hrs hw hmass hUrho hUsigma hKroots
  refine ⟨hreg.2.1, ne_of_lt hrs, ?_⟩
  have hweight : w alpha = p.2 ^ 2 := by
    simpa only [w, W] using
      sixNodeOneFaceWeight_alpha hbaseAlpha hap p
  rw [← hweight]
  simpa only [w, W, rho, sigma,
    sixNodeOneFaceUpperRootRecoveryUnit] using hrecover.2

/-! ## Punctured jets with recovered coefficients -/

/-- The lower one-face outer quotient has a smooth recovered primary
coefficient on the punctured common-zero locus. -/
theorem
    eventually_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient_regularized_jet
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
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
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4)) :
    let q := sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let principal := sixNodeOneFaceLowerRootRecoveredPrimary
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        q p = 0 ∧
          fderiv ℝ q p = principal p • fderiv ℝ z p := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let q : Source → ℝ :=
    sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let unit : Source → ℝ :=
    sixNodeOneFaceLowerRootRecoveryUnit lam base alpha pivot
  let regularized : Source → ℝ :=
    sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot
  let principal : Source → ℝ :=
    sixNodeOneFaceLowerRootRecoveredPrimary lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin, z p = 0 → s p = 0 →
    p.2 ≠ 0 → q p = 0 ∧
      fderiv ℝ q p = principal p • fderiv ℝ z p
  have hjet :=
    eventually_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient_punctured_jet
      (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha hsum
        hdet henergyPos.ne' hdetNext henergyNext hfixed hK horder
  have hrecover := eventually_sixNodeOneFaceLower_endpoint_recovery
    (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
      hbaseRetained hsum hdet henergyPos.ne' hdetNext henergyNext hK horder
  have hunit :=
    (contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
        henergyPos hP hK horder hsigma).2
  filter_upwards [hjet, hrecover, hunit] with p hj hr hu
  intro hz0 hs0 ha
  obtain ⟨hq0, hqD⟩ := hj hz0 hs0 ha
  obtain ⟨hH, hrs, hrecovery⟩ := hr hz0 hs0 ha
  let jet : ℝ :=
    ((((- (2 : ℝ) / threeStepWeightEnergy lam (W p)) *
        (sixNodeNodalPolynomial lam).eval (rho p)) /
      (sigma p - rho p)) / p.2 ^ 2)
  have hproduct : unit p * jet = regularized p := by
    apply lowerRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
      hH hrs ha hrecovery
    rfl
  have hscalar : jet = principal p := by
    change jet = regularized p / unit p
    exact (eq_div_iff hu).2 (by simpa only [mul_comm] using hproduct)
  refine ⟨hq0, ?_⟩
  rw [hqD]
  change jet • fderiv ℝ z p = principal p • fderiv ℝ z p
  rw [hscalar]

/-- Reflected regularized punctured jet for the upper one-face quotient. -/
theorem
    eventually_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient_regularized_jet
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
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
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2)) :
    let q := sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let principal := sixNodeOneFaceUpperRootRecoveredPrimary
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        q p = 0 ∧
          fderiv ℝ q p = principal p • fderiv ℝ z p := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let q : Source → ℝ :=
    sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let unit : Source → ℝ :=
    sixNodeOneFaceUpperRootRecoveryUnit lam base alpha pivot
  let regularized : Source → ℝ :=
    sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot
  let principal : Source → ℝ :=
    sixNodeOneFaceUpperRootRecoveredPrimary lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin, z p = 0 → s p = 0 →
    p.2 ≠ 0 → q p = 0 ∧
      fderiv ℝ q p = principal p • fderiv ℝ z p
  have hjet :=
    eventually_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient_punctured_jet
      (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha hsum
        hdet henergyPos.ne' hdetNext henergyNext hfixed hK horder
  have hrecover := eventually_sixNodeOneFaceUpper_endpoint_recovery
    (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
      hbaseRetained hsum hdet henergyPos.ne' hdetNext henergyNext hK horder
  have hunit :=
    (contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
        henergyPos hP hK horder hrho).2
  filter_upwards [hjet, hrecover, hunit] with p hj hr hu
  intro hz0 hs0 ha
  obtain ⟨hq0, hqD⟩ := hj hz0 hs0 ha
  obtain ⟨hH, hrs, hrecovery⟩ := hr hz0 hs0 ha
  let jet : ℝ :=
    ((((- (2 : ℝ) / threeStepWeightEnergy lam (W p)) *
        (sixNodeNodalPolynomial lam).eval (sigma p)) /
      (rho p - sigma p)) / p.2 ^ 2)
  have hproduct : unit p * jet = regularized p := by
    apply upperRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
      hH hrs ha hrecovery
    rfl
  have hscalar : jet = principal p := by
    change jet = regularized p / unit p
    exact (eq_div_iff hu).2 (by simpa only [mul_comm] using hproduct)
  refine ⟨hq0, ?_⟩
  rw [hqD]
  change jet • fderiv ℝ z p = principal p • fderiv ℝ z p
  rw [hscalar]

/-! ## Regularized remainders -/

/-- The lower regularized remainder is smooth at the one-face base point. -/
theorem contDiffAt_sixNodeOneFaceLowerRootRegularizedRemainder
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4)) :
    ContDiffAt ℝ ⊤
      (sixNodeOneFaceLowerRootRegularizedRemainder
        lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q : Source → ℝ :=
    sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let principal : Source → ℝ :=
    sixNodeOneFaceLowerRootRecoveredPrimary lam base alpha pivot
  have hq : ContDiffAt ℝ ⊤ q origin := by
    simpa only [q] using
      (analyticAt_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hfixed hK horder).contDiffAt
  have hz : ContDiffAt ℝ ⊤ z origin := by
    simpa only [z] using
      (analyticAt_sixNodeOneFaceCurrentMovingNormals
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hK horder).1.contDiffAt
  have hp : ContDiffAt ℝ ⊤ principal origin := by
    simpa only [principal] using
      (contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
        (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
          henergyPos hP hK horder hsigma).1
  change ContDiffAt ℝ ⊤ (fun p : Source ↦
    q p - z p * principal p) origin
  exact hq.sub (hz.mul hp)

/-- The upper regularized remainder is smooth at the reflected base point. -/
theorem contDiffAt_sixNodeOneFaceUpperRootRegularizedRemainder
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2)) :
    ContDiffAt ℝ ⊤
      (sixNodeOneFaceUpperRootRegularizedRemainder
        lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q : Source → ℝ :=
    sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let principal : Source → ℝ :=
    sixNodeOneFaceUpperRootRecoveredPrimary lam base alpha pivot
  have hq : ContDiffAt ℝ ⊤ q origin := by
    simpa only [q] using
      (analyticAt_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hfixed hK horder).contDiffAt
  have hz : ContDiffAt ℝ ⊤ z origin := by
    simpa only [z] using
      (analyticAt_sixNodeOneFaceCurrentMovingNormals
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hK horder).2.contDiffAt
  have hp : ContDiffAt ℝ ⊤ principal origin := by
    simpa only [principal] using
      (contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
        (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
          henergyPos hP hK horder hrho).1
  change ContDiffAt ℝ ⊤ (fun p : Source ↦
    q p - z p * principal p) origin
  exact hq.sub (hz.mul hp)

/-- Off the zero-amplitude face, the lower regularized remainder has zero
value and zero full first derivative on the common-zero locus. -/
theorem eventually_sixNodeOneFaceLowerRootRegularizedRemainder_punctured_jet
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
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
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4)) :
    let f := sixNodeOneFaceLowerRootRegularizedRemainder
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q : Source → ℝ :=
    sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let principal : Source → ℝ :=
    sixNodeOneFaceLowerRootRecoveredPrimary lam base alpha pivot
  let f : Source → ℝ :=
    sixNodeOneFaceLowerRootRegularizedRemainder lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin, z p = 0 → s p = 0 →
    p.2 ≠ 0 → f p = 0 ∧ fderiv ℝ f p = 0
  have hjet :=
    eventually_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient_regularized_jet
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
        hK horder hsigma
  have hq : ContDiffAt ℝ ⊤ q origin := by
    simpa only [q] using
      (analyticAt_sixNodeOneFaceLowerRootIncrementAnalyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hfixed hK horder).contDiffAt
  have hz : ContDiffAt ℝ ⊤ z origin := by
    simpa only [z] using
      (analyticAt_sixNodeOneFaceCurrentMovingNormals
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hK horder).1.contDiffAt
  have hp : ContDiffAt ℝ ⊤ principal origin := by
    simpa only [principal] using
      (contDiffAt_sixNodeOneFaceLowerRootRecoveredPrimary
        (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
          henergyPos hP hK horder hsigma).1
  have hqLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 q p :=
    (hq.of_le (by norm_num)).eventually (by norm_num)
  have hzLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 z p :=
    (hz.of_le (by norm_num)).eventually (by norm_num)
  have hpLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 principal p :=
    (hp.of_le (by norm_num)).eventually (by norm_num)
  filter_upwards [hjet, hqLocal, hzLocal, hpLocal] with p hj hqp hzp hpp
  intro hz0 hs0 ha
  obtain ⟨hq0, hqD⟩ := hj hz0 hs0 ha
  have hout := value_fderiv_sub_mul_eq_zero_of_primary_jet
    (hqp.differentiableAt (by norm_num))
      (hzp.differentiableAt (by norm_num))
      (hpp.differentiableAt (by norm_num))
      hz0 hq0 hqD
  change q p - z p * principal p = 0 ∧
    fderiv ℝ (fun x : Source ↦ q x - z x * principal x) p = 0
  exact hout

/-- Reflected punctured zero-jet statement for the upper remainder. -/
theorem eventually_sixNodeOneFaceUpperRootRegularizedRemainder_punctured_jet
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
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
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2)) :
    let f := sixNodeOneFaceUpperRootRegularizedRemainder
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let q : Source → ℝ :=
    sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let principal : Source → ℝ :=
    sixNodeOneFaceUpperRootRecoveredPrimary lam base alpha pivot
  let f : Source → ℝ :=
    sixNodeOneFaceUpperRootRegularizedRemainder lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin, z p = 0 → s p = 0 →
    p.2 ≠ 0 → f p = 0 ∧ fderiv ℝ f p = 0
  have hjet :=
    eventually_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient_regularized_jet
      (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
        hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
        hK horder hrho
  have hq : ContDiffAt ℝ ⊤ q origin := by
    simpa only [q] using
      (analyticAt_sixNodeOneFaceUpperRootIncrementAnalyticOuterQuotient
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hfixed hK horder).contDiffAt
  have hz : ContDiffAt ℝ ⊤ z origin := by
    simpa only [z] using
      (analyticAt_sixNodeOneFaceCurrentMovingNormals
        (alpha := alpha) (pivot := pivot) hord.injective hdet
          henergyPos.ne' hdetNext henergyNext hK horder).2.contDiffAt
  have hp : ContDiffAt ℝ ⊤ principal origin := by
    simpa only [principal] using
      (contDiffAt_sixNodeOneFaceUpperRootRecoveredPrimary
        (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos.ne'
          henergyPos hP hK horder hrho).1
  have hqLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 q p :=
    (hq.of_le (by norm_num)).eventually (by norm_num)
  have hzLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 z p :=
    (hz.of_le (by norm_num)).eventually (by norm_num)
  have hpLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 principal p :=
    (hp.of_le (by norm_num)).eventually (by norm_num)
  filter_upwards [hjet, hqLocal, hzLocal, hpLocal] with p hj hqp hzp hpp
  intro hz0 hs0 ha
  obtain ⟨hq0, hqD⟩ := hj hz0 hs0 ha
  have hout := value_fderiv_sub_mul_eq_zero_of_primary_jet
    (hqp.differentiableAt (by norm_num))
      (hzp.differentiableAt (by norm_num))
      (hpp.differentiableAt (by norm_num))
      hz0 hq0 hqD
  change q p - z p * principal p = 0 ∧
    fderiv ℝ (fun x : Source ↦ q x - z x * principal x) p = 0
  exact hout

end

end ProofProject
