module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnAlgebraicInputs

@[expose] public section


/-!
# Root evaluation identity in the actual signed endpoint source

The two moving-root normal germs generate the same analytic ideal as the
two coefficients of the current affine factor normal. This statement uses
only separation of the two recovered roots and remains valid when the
differential of the coefficient map has rank one at a factor collision.

Consequently the ordinary-square assertion may
be stated equivalently in coefficient generators or in the two endpoint
normal generators. No coprimality or rank-two hypothesis occurs here.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

abbrev SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw
    (gamma beta : Fin 6) :=
  (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ

/-! ## Lower collision ordering -/

def sixNodeSignedEndpointLowerRawCurrentRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (upper : Bool)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  if upper then
    sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack p)
  else
    sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack p)

def sixNodeSignedEndpointLowerRawFactorNormalCoefficient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack p))).coeff (j : ℕ)

theorem analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (upper : Bool) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawCurrentRoot
        lam base gamma beta pivot upper) 0 := by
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
  cases upper
  · have hroot := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hrootAt : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawColonPack
          (gamma := gamma) (beta := beta) 0) := by
      rw [hpack0]
      exact hroot
    exact hrootAt.comp hpack
  · have hroot := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hrootAt : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawColonPack
          (gamma := gamma) (beta := beta) 0) := by
      rw [hpack0]
      exact hroot
    exact hrootAt.comp hpack

theorem analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (j : Fin 2) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        lam base gamma beta pivot j) 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let pack := sixNodeSignedEndpointLowerRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 = origin := rfl
  have hweight := analyticAt_sixNodeSignedEndpointWeight
    base gamma beta pivot origin
  have hweightAt : AnalyticAt ℝ
      (sixNodeSignedEndpointWeight base gamma beta pivot) (pack 0) := by
    rw [hpack0]
    exact hweight
  have hinner : AnalyticAt ℝ
      (fun p ↦ sixNodeSignedEndpointWeight base gamma beta pivot (pack p)) 0 :=
    hweightAt.comp hpack
  have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
    hlam hdet henergy hdetNext j
  have hinner0 :
      sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base := by
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have houterAt : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ))
      (sixNodeSignedEndpointWeight base gamma beta pivot (pack 0)) := by
    rw [hinner0]
    exact houter
  have hcomp := AnalyticAt.comp
    (g := fun v : Fin 6 → ℝ ↦
      (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ))
    (f := fun p ↦
      sixNodeSignedEndpointWeight base gamma beta pivot (pack p))
    houterAt hinner
  change AnalyticAt ℝ
    (fun p ↦
      (sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (pack p))).coeff (j : ℕ)) 0
  simpa only [Function.comp_def] using hcomp

def sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot j)
    (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      hlam hdet henergy hdetNext j)

def sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0) :
    Ideal (RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta)) :=
  Ideal.span ({
    sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext 0,
    sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext 1} :
      Set (RealAnalyticGermAt
        (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta)))

theorem eventually_sixNodeSignedEndpointLowerRawNormals_eq_affineCoefficients
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ∀ᶠ p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot 0 p +
          sixNodeSignedEndpointLowerRawFactorNormalCoefficient
              lam base gamma beta pivot 1 p *
            sixNodeSignedEndpointLowerRawCurrentRoot
              lam base gamma beta pivot false p ∧
      sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot 0 p +
          sixNodeSignedEndpointLowerRawFactorNormalCoefficient
              lam base gamma beta pivot 1 p *
            sixNodeSignedEndpointLowerRawCurrentRoot
              lam base gamma beta pivot true p := by
  let pack := sixNodeSignedEndpointLowerRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : ContinuousAt pack 0 := by
    have hpackA : AnalyticAt ℝ pack 0 := by
      change AnalyticAt ℝ (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          (p.1.1, (p.1.2, p.2))) 0
      exact (analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    exact hpackA.continuousAt
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hpack0] using hpack.tendsto
  have hregular := hpackT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext)
  filter_upwards [hregular] with p hp
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  have hdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  constructor
  · unfold sixNodeSignedEndpointLowerRawPrimaryNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp [sixNodeSignedEndpointLowerRawFactorNormalCoefficient,
      sixNodeSignedEndpointLowerRawCurrentRoot, pack, w]
    ring
  · unfold sixNodeSignedEndpointLowerRawOppositeNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp [sixNodeSignedEndpointLowerRawFactorNormalCoefficient,
      sixNodeSignedEndpointLowerRawCurrentRoot, pack, w]
    ring

/-- Actual root evaluation identity in the lower collision ordering. -/
theorem sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta =
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
        (pivot := pivot) hlam hdet henergy hdetNext := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let u0 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 0
  let u1 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 1
  let rho : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot false
  let sigma : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot true
  have hu0 := analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
    (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext 0
  have hu1 := analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
    (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext 1
  have hrho := analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false
  have hsigma := analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true
  let u0G : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 u0 hu0
  let u1G : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 u1 hu1
  let rhoG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 rho hrho
  let sigmaG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 sigma hsigma
  have hrho0 : rho 0 = lam gamma := by
    exact sixNodeSignedEndpointCurrentLowerRoot_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hsigma0 : sigma 0 = lam beta := by
    exact sixNodeSignedEndpointCurrentUpperRoot_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hgapA : AnalyticAt ℝ (fun p ↦ sigma p - rho p) 0 :=
    hsigma.sub hrho
  have hgap0 : sigma 0 - rho 0 ≠ 0 := by
    rw [hsigma0, hrho0]
    exact sub_ne_zero.mpr horder.ne'
  obtain ⟨gapInv, hgapInv⟩ :=
    exists_analytic_germ_inverse hgapA hgap0
  have hgapGerm : analyticGermOfFun 0
        (fun p ↦ sigma p - rho p) hgapA = sigmaG - rhoG := by
    apply Subtype.ext
    rfl
  have hgap : gapInv * (sigmaG - rhoG) = 1 := by
    rw [← hgapGerm]
    exact hgapInv
  have hnormal :=
    eventually_sixNodeSignedEndpointLowerRawNormals_eq_affineCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext
  have hzG : analyticGermOfFun 0
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot)
        (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta) =
      u0G + u1G * rhoG := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hnormal] with p hp
    simpa [u0G, u1G, rhoG, u0, u1, rho] using hp.1
  have hsG : analyticGermOfFun 0
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot)
        (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta) =
      u0G + u1G * sigmaG := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hnormal] with p hp
    simpa [u0G, u1G, sigmaG, u0, u1, sigma] using hp.2
  rw [sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal,
    sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal, hzG, hsG]
  change Ideal.span ({u0G + u1G * rhoG, u0G + u1G * sigmaG} :
      Set (RealAnalyticGermAt (0 : Raw))) =
    Ideal.span ({u0G, u1G} : Set (RealAnalyticGermAt (0 : Raw)))
  exact (span_affine_coefficients_eq_span_root_evaluations
    u0G u1G rhoG sigmaG gapInv hgap).symm

/-- The lower ordinary-square assertion in endpoint normals is exactly the
coefficient-ideal square assertion supplied by the ideal-membership criterion. -/
theorem sixNodeSignedEndpointLowerRawIncrementGerm_mem_intrinsic_sq_iff_coefficient_sq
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
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerRawIncrementGerm
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
            hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta) ^ 2 ↔
      sixNodeSignedEndpointLowerRawIncrementGerm
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
            hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (pivot := pivot) hlam hdet henergy hdetNext) ^ 2 := by
  rw [sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
    hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta horder]

/-! ## Reflected upper collision ordering -/

def sixNodeSignedEndpointUpperRawCurrentRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (upper : Bool)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  if upper then
    sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack p)
  else
    sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack p)

def sixNodeSignedEndpointUpperRawFactorNormalCoefficient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack p))).coeff (j : ℕ)

theorem analyticAt_sixNodeSignedEndpointUpperRawCurrentRoot
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (upper : Bool) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawCurrentRoot
        lam base gamma beta pivot upper) 0 := by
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
  cases upper
  · have hroot := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hrootAt : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawColonPack
          (gamma := gamma) (beta := beta) 0) := by
      rw [hpack0]
      exact hroot
    exact hrootAt.comp hpack
  · have hroot := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hrootAt : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawColonPack
          (gamma := gamma) (beta := beta) 0) := by
      rw [hpack0]
      exact hroot
    exact hrootAt.comp hpack

theorem analyticAt_sixNodeSignedEndpointUpperRawFactorNormalCoefficient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (j : Fin 2) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawFactorNormalCoefficient
        lam base gamma beta pivot j) 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let pack := sixNodeSignedEndpointUpperRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : pack 0 = origin := rfl
  have hweight := analyticAt_sixNodeSignedEndpointWeight
    base gamma beta pivot origin
  have hweightAt : AnalyticAt ℝ
      (sixNodeSignedEndpointWeight base gamma beta pivot) (pack 0) := by
    rw [hpack0]
    exact hweight
  have hinner : AnalyticAt ℝ
      (fun p ↦ sixNodeSignedEndpointWeight base gamma beta pivot (pack p)) 0 :=
    hweightAt.comp hpack
  have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
    hlam hdet henergy hdetNext j
  have hinner0 :
      sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base := by
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have houterAt : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ))
      (sixNodeSignedEndpointWeight base gamma beta pivot (pack 0)) := by
    rw [hinner0]
    exact houter
  have hcomp := AnalyticAt.comp
    (g := fun v : Fin 6 → ℝ ↦
      (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ))
    (f := fun p ↦
      sixNodeSignedEndpointWeight base gamma beta pivot (pack p))
    houterAt hinner
  change AnalyticAt ℝ
    (fun p ↦
      (sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (pack p))).coeff (j : ℕ)) 0
  simpa only [Function.comp_def] using hcomp

def sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointUpperRawFactorNormalCoefficient
      lam base gamma beta pivot j)
    (analyticAt_sixNodeSignedEndpointUpperRawFactorNormalCoefficient
      hlam hdet henergy hdetNext j)

def sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0) :
    Ideal (RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta)) :=
  Ideal.span ({
    sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext 0,
    sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext 1} :
      Set (RealAnalyticGermAt
        (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta)))

theorem eventually_sixNodeSignedEndpointUpperRawNormals_eq_affineCoefficients
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ∀ᶠ p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawFactorNormalCoefficient
            lam base gamma beta pivot 0 p +
          sixNodeSignedEndpointUpperRawFactorNormalCoefficient
              lam base gamma beta pivot 1 p *
            sixNodeSignedEndpointUpperRawCurrentRoot
              lam base gamma beta pivot true p ∧
      sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawFactorNormalCoefficient
            lam base gamma beta pivot 0 p +
          sixNodeSignedEndpointUpperRawFactorNormalCoefficient
              lam base gamma beta pivot 1 p *
            sixNodeSignedEndpointUpperRawCurrentRoot
              lam base gamma beta pivot false p := by
  let pack := sixNodeSignedEndpointUpperRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : ContinuousAt pack 0 := by
    have hpackA : AnalyticAt ℝ pack 0 := by
      change AnalyticAt ℝ (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          (p.1.1, (p.2, p.1.2))) 0
      exact (analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
    exact hpackA.continuousAt
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hpack0] using hpack.tendsto
  have hregular := hpackT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext)
  filter_upwards [hregular] with p hp
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  have hdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  constructor
  · unfold sixNodeSignedEndpointUpperRawPrimaryNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp [sixNodeSignedEndpointUpperRawFactorNormalCoefficient,
      sixNodeSignedEndpointUpperRawCurrentRoot, pack, w]
    ring
  · unfold sixNodeSignedEndpointUpperRawOppositeNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp [sixNodeSignedEndpointUpperRawFactorNormalCoefficient,
      sixNodeSignedEndpointUpperRawCurrentRoot, pack, w]
    ring

/-- Actual root evaluation identity in the reflected upper collision ordering. -/
theorem sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta =
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
        (pivot := pivot) hlam hdet henergy hdetNext := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let u0 : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawFactorNormalCoefficient
      lam base gamma beta pivot 0
  let u1 : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawFactorNormalCoefficient
      lam base gamma beta pivot 1
  let rho : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawCurrentRoot
      lam base gamma beta pivot false
  let sigma : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawCurrentRoot
      lam base gamma beta pivot true
  have hu0 := analyticAt_sixNodeSignedEndpointUpperRawFactorNormalCoefficient
    (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext 0
  have hu1 := analyticAt_sixNodeSignedEndpointUpperRawFactorNormalCoefficient
    (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext 1
  have hrho := analyticAt_sixNodeSignedEndpointUpperRawCurrentRoot
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false
  have hsigma := analyticAt_sixNodeSignedEndpointUpperRawCurrentRoot
    (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true
  let u0G : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 u0 hu0
  let u1G : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 u1 hu1
  let rhoG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 rho hrho
  let sigmaG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 sigma hsigma
  have hrho0 : rho 0 = lam gamma := by
    exact sixNodeSignedEndpointCurrentLowerRoot_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hsigma0 : sigma 0 = lam beta := by
    exact sixNodeSignedEndpointCurrentUpperRoot_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hgapA : AnalyticAt ℝ (fun p ↦ sigma p - rho p) 0 :=
    hsigma.sub hrho
  have hgap0 : sigma 0 - rho 0 ≠ 0 := by
    rw [hsigma0, hrho0]
    exact sub_ne_zero.mpr horder.ne'
  obtain ⟨gapInv, hgapInv⟩ :=
    exists_analytic_germ_inverse hgapA hgap0
  have hgapGerm : analyticGermOfFun 0
        (fun p ↦ sigma p - rho p) hgapA = sigmaG - rhoG := by
    apply Subtype.ext
    rfl
  have hgap : gapInv * (sigmaG - rhoG) = 1 := by
    rw [← hgapGerm]
    exact hgapInv
  have hgapRev : (-gapInv) * (rhoG - sigmaG) = 1 := by
    linear_combination hgap
  have hnormal :=
    eventually_sixNodeSignedEndpointUpperRawNormals_eq_affineCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext
  have hzG : analyticGermOfFun 0
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot)
        (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta) =
      u0G + u1G * sigmaG := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hnormal] with p hp
    simpa [u0G, u1G, sigmaG, u0, u1, sigma] using hp.1
  have hsG : analyticGermOfFun 0
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot)
        (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta) =
      u0G + u1G * rhoG := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hnormal] with p hp
    simpa [u0G, u1G, rhoG, u0, u1, rho] using hp.2
  rw [sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal,
    sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal, hzG, hsG]
  change Ideal.span ({u0G + u1G * sigmaG, u0G + u1G * rhoG} :
      Set (RealAnalyticGermAt (0 : Raw))) =
    Ideal.span ({u0G, u1G} : Set (RealAnalyticGermAt (0 : Raw)))
  exact (span_affine_coefficients_eq_span_root_evaluations
    u0G u1G sigmaG rhoG (-gapInv) hgapRev).symm

/-- Reflected upper form of the coefficient-ideal square boundary. -/
theorem sixNodeSignedEndpointUpperRawIncrementGerm_mem_intrinsic_sq_iff_coefficient_sq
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
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointUpperRawIncrementGerm
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
            hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta) ^ 2 ↔
      sixNodeSignedEndpointUpperRawIncrementGerm
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
            hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (pivot := pivot) hlam hdet henergy hdetNext) ^ 2 := by
  rw [sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
    hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta horder]

end

end ProofProject
