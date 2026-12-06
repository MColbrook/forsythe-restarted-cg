module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnConstructor

@[expose] public section


/-!
# Analyticity and positivity of the transverse products
-/

namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000

/-! ## Actual analytic regularity in raw collision order -/

/-- The lower returned normal is analytic after putting the upper
signed amplitude last. -/
theorem analyticAt_sixNodeSignedEndpointLowerRawReturnedNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot) 0 := by
  have houter :=
    analyticAt_sixNodeSignedEndpointReturnedLowerMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  have hpack : AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawColonPack
        (gamma := gamma) (beta := beta)) 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : sixNodeSignedEndpointLowerRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have houterAt : AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedLowerMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawColonPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact houter
  exact houterAt.comp hpack

/-- Reflected analytic regularity of the upper returned normal. -/
theorem analyticAt_sixNodeSignedEndpointUpperRawReturnedNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot) 0 := by
  have houter :=
    analyticAt_sixNodeSignedEndpointReturnedUpperMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  have hpack : AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta)) 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : sixNodeSignedEndpointUpperRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have houterAt : AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedUpperMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact houter
  exact houterAt.comp hpack

/-- Both actual returned-minus-current raw germs are analytic. -/
theorem
    analyticAt_sixNodeSignedEndpointRawReturnedNormalIncrements
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
        (fun p ↦
          sixNodeSignedEndpointLowerRawReturnedNormal
                lam base gamma beta pivot p -
            sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p) 0 ∧
      AnalyticAt ℝ
        (fun p ↦
          sixNodeSignedEndpointUpperRawReturnedNormal
                lam base gamma beta pivot p -
            sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p) 0 := by
  constructor
  · exact
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta).sub
        (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta)
  · exact
      (analyticAt_sixNodeSignedEndpointUpperRawReturnedNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta).sub
        (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta)

/-! ## Exact values close all transverse sign obligations -/

/-- For any concrete core witnesses, the two exact identities imply
strict positivity of both actual colon derivatives. -/
theorem
    SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData.transverseDerivatives_pos_of_transverseProduct
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {rho sigma : ℝ}
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 ≤ base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hlower : fderiv ℝ d.lowerColonAmp 0 (0, 1) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma)
    (hupper : fderiv ℝ d.upperColonAmp 0 (0, 1) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma) :
    0 < fderiv ℝ d.lowerColonAmp 0 (0, 1) ∧
      0 < fderiv ℝ d.upperColonAmp 0 (0, 1) := by
  have hcoeff :=
    sixNodeCanonicalBoundaryFixedSheet_returnedNormalRegularizedTransverseCoefficients_pos
      hord hbase hdet henergy hdetNext henergyNext hfixed hrho hsigma
  exact ⟨hlower.symm ▸ hcoeff.1, hupper.symm ▸ hcoeff.2⟩

/-- The constructor has no hidden field after the analytic core and the two
displayed identities: they directly produce the full paired datum. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairData_of_core_transverseProduct
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {rho sigma : ℝ}
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
    (hlower : fderiv ℝ d.lowerColonAmp 0 (0, 1) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma)
    (hupper : fderiv ℝ d.upperColonAmp 0 (0, 1) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairData
      lam base gamma beta pivot rho sigma) := by
  exact ⟨d.toPairData hlower hupper⟩

end

end ProofProject
