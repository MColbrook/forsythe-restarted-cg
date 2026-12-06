module

public import ProofProject.SixNodeEndpointRecoveryUnitAnalytic
public import ProofProject.SixNodeEndpointRegularizedPrincipalAnalytic
public import ProofProject.SixNodeSignedSourceRootOuterRegularizedJet

@[expose] public section


/-!
# Analytic regularized root remainders

The endpoint recovery units are nonzero analytic germs. Consequently the
regularized principal coefficients, and hence the root remainders
used at a self-dual two-face collision, are analytic rather than merely
smooth.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 6000000

/-- The lower raw recovered-primary coefficient is analytic at a two-face
base. -/
theorem analyticAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot) 0 := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let unit : Raw → ℝ := fun p ↦
    sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
      (W p) (rho p) (sigma p)
  let regularized : Raw → ℝ := fun p ↦
    sixNodeLowerRootRegularizedPrincipalCoefficient lam
      (W p) (rho p) (sigma p)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p : Raw ↦ (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hW : AnalyticAt ℝ W 0 := by
    have hout := analyticAt_sixNodeSignedEndpointWeight
      base gamma beta pivot (pack 0)
    exact hout.comp hpack
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : AnalyticAt ℝ rho 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  have hsigma : AnalyticAt ℝ sigma 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeLowerRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeUpperRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hstate : AnalyticAt ℝ
      (fun p ↦ (W p, (rho p, sigma p))) 0 :=
    hW.prod (hrho.prod hsigma)
  have hstate0 : (W 0, (rho 0, sigma 0)) =
      (base, (lam gamma, lam beta)) := by
    rw [hW0, hrho0, hsigma0]
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hunit : AnalyticAt ℝ unit 0 := by
    have hout := analyticAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord hgamma hdet hP (sigma := lam beta)
    rw [← hstate0] at hout
    exact AnalyticAt.comp
      (f := fun p ↦ (W p, (rho p, sigma p))) hout hstate
  have hregularized : AnalyticAt ℝ regularized 0 := by
    have hout := analyticAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate0] at hout
    exact AnalyticAt.comp
      (f := fun p ↦ (W p, (rho p, sigma p))) hout hstate
  have hunit0 : 0 < unit 0 := by
    have hpos := sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    simpa only [unit, hW0, hrho0, hsigma0] using hpos
  change AnalyticAt ℝ (fun p : Raw ↦ regularized p / unit p) 0
  exact hregularized.div hunit hunit0.ne'

/-- The upper raw recovered-primary coefficient is analytic at a two-face
base. -/
theorem analyticAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot) 0 := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointUpperRawColonPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let unit : Raw → ℝ := fun p ↦
    sixNodeExplicitUpperEndpointRecoveryUnit beta lam
      (W p) (rho p) (sigma p)
  let regularized : Raw → ℝ := fun p ↦
    sixNodeUpperRootRegularizedPrincipalCoefficient lam
      (W p) (rho p) (sigma p)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p : Raw ↦ (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hW : AnalyticAt ℝ W 0 := by
    have hout := analyticAt_sixNodeSignedEndpointWeight
      base gamma beta pivot (pack 0)
    exact hout.comp hpack
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : AnalyticAt ℝ rho 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  have hsigma : AnalyticAt ℝ sigma 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeLowerRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeUpperRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hstate : AnalyticAt ℝ
      (fun p ↦ (W p, (rho p, sigma p))) 0 :=
    hW.prod (hrho.prod hsigma)
  have hstate0 : (W 0, (rho 0, sigma 0)) =
      (base, (lam gamma, lam beta)) := by
    rw [hW0, hrho0, hsigma0]
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hunit : AnalyticAt ℝ unit 0 := by
    have hout := analyticAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord hbeta hdet hP (rho := lam gamma)
    rw [← hstate0] at hout
    exact AnalyticAt.comp
      (f := fun p ↦ (W p, (rho p, sigma p))) hout hstate
  have hregularized : AnalyticAt ℝ regularized 0 := by
    have hout := analyticAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate0] at hout
    exact AnalyticAt.comp
      (f := fun p ↦ (W p, (rho p, sigma p))) hout hstate
  have hunit0 : 0 < unit 0 := by
    have hpos := sixNodeExplicitUpperEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    simpa only [unit, hW0, hrho0, hsigma0] using hpos
  change AnalyticAt ℝ (fun p : Raw ↦ regularized p / unit p) 0
  exact hregularized.div hunit hunit0.ne'

/-- The lower raw regularized remainder is analytic. -/
theorem analyticAt_sixNodeSignedEndpointLowerRawRegularizedRemainder
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawRegularizedRemainder
        lam base gamma beta pivot) 0 := by
  exact
    (analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).sub
      ((analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
        (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
          hgb hbaseGamma hbaseBeta).mul
        (analyticAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
          (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
            hbaseRetained hdet henergy hfixed))

/-- The upper raw regularized remainder is analytic. -/
theorem analyticAt_sixNodeSignedEndpointUpperRawRegularizedRemainder
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawRegularizedRemainder
        lam base gamma beta pivot) 0 := by
  exact
    (analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).sub
      ((analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
        (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
          hgb hbaseGamma hbaseBeta).mul
        (analyticAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
          (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
            hbaseRetained hdet henergy hfixed))

end

end ProofProject
