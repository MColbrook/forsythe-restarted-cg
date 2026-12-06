module

public import ProofProject.AnalyticNormalizedReturnSquare
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnCoefficientReflection

@[expose] public section


/-!
# Exact-return normalization in the signed two-face charts

The physical `q` coordinate divides a moving endpoint normal by the gap
between the two recovered roots. Both the numerator and denominator must be
evaluated after the same exact two-block return. This module gives that
normalization in each raw signed chart and reduces its square-ideal
property to the returned-normal square and first-order root
motion.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Elementary closure properties -/

theorem AnalyticPairIdealMembershipAt.swap_generators
    {f z s : E → ℝ} {x : E}
    (h : AnalyticPairIdealMembershipAt f z s x) :
    AnalyticPairIdealMembershipAt f s z x := by
  rcases h with ⟨a, b, ha, hb, hab⟩
  refine ⟨b, a, hb, ha, ?_⟩
  filter_upwards [hab] with y hy
  rw [hy]
  change z y * a y + s y * b y = s y * b y + z y * a y
  ring

theorem AnalyticPairIdealMembershipAt.sub
    {f g z s : E → ℝ} {x : E}
    (hf : AnalyticPairIdealMembershipAt f z s x)
    (hg : AnalyticPairIdealMembershipAt g z s x) :
    AnalyticPairIdealMembershipAt (fun y ↦ f y - g y) z s x := by
  rcases hf with ⟨af, bf, haf, hbf, hfEq⟩
  rcases hg with ⟨ag, bg, hag, hbg, hgEq⟩
  refine ⟨fun y ↦ af y - ag y, fun y ↦ bf y - bg y,
    haf.sub hag, hbf.sub hbg, ?_⟩
  filter_upwards [hfEq, hgEq] with y hfy hgy
  rw [hfy, hgy]
  change (z y * af y + s y * bf y) - (z y * ag y + s y * bg y) =
    z y * (af y - ag y) + s y * (bf y - bg y)
  ring

/-! ## current and returned gaps -/

def sixNodeSignedEndpointLowerRawCurrentGap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot true p -
    sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot false p

def sixNodeSignedEndpointLowerRawReturnedGap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointUpperRawReturnedRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) -
    sixNodeSignedEndpointLowerRawReturnedRoot
      lam base gamma beta pivot p

def sixNodeSignedEndpointUpperRawCurrentGap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointUpperRawCurrentRoot
      lam base gamma beta pivot true p -
    sixNodeSignedEndpointUpperRawCurrentRoot
      lam base gamma beta pivot false p

def sixNodeSignedEndpointUpperRawReturnedGap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointUpperRawReturnedRoot
      lam base gamma beta pivot p -
    sixNodeSignedEndpointLowerRawReturnedRoot
      lam base gamma beta pivot
        (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p)

theorem analyticAt_sixNodeSignedEndpointLowerRawCurrentGap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawCurrentGap
        lam base gamma beta pivot) 0 := by
  exact
    (analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true).sub
    (analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false)

theorem analyticAt_sixNodeSignedEndpointLowerRawReturnedGap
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
      (sixNodeSignedEndpointLowerRawReturnedGap
        lam base gamma beta pivot) 0 := by
  have hupperAt : AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawReturnedRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
        (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta)) := by
    simpa using
      (analyticAt_sixNodeSignedEndpointUpperRawReturnedRoot
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta)
  exact
    (hupperAt.comp
      analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap).sub
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta)

theorem analyticAt_sixNodeSignedEndpointUpperRawCurrentGap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawCurrentGap
        lam base gamma beta pivot) 0 := by
  exact
    (analyticAt_sixNodeSignedEndpointUpperRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true).sub
    (analyticAt_sixNodeSignedEndpointUpperRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false)

theorem analyticAt_sixNodeSignedEndpointUpperRawReturnedGap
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
      (sixNodeSignedEndpointUpperRawReturnedGap
        lam base gamma beta pivot) 0 := by
  have hlowerAt : AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawReturnedRoot
        lam base gamma beta pivot)
      (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
        (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta)) := by
    simpa using
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedRoot
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta)
  exact
    (analyticAt_sixNodeSignedEndpointUpperRawReturnedRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).sub
    (hlowerAt.comp
      analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap)

theorem sixNodeSignedEndpointLowerRawCurrentGap_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerRawCurrentGap
        lam base gamma beta pivot 0 = lam beta - lam gamma := by
  change
    sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack 0) -
        sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack 0) =
      lam beta - lam gamma
  have hpack0 : sixNodeSignedEndpointLowerRawColonPack
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  rw [hpack0]
  rw [sixNodeSignedEndpointCurrentUpperRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder,
    sixNodeSignedEndpointCurrentLowerRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder]

theorem sixNodeSignedEndpointLowerRawReturnedGap_origin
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
    sixNodeSignedEndpointLowerRawReturnedGap
        lam base gamma beta pivot 0 = lam beta - lam gamma := by
  change
    sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack 0) -
        sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack 0) =
      lam beta - lam gamma
  have hupperPack0 : sixNodeSignedEndpointUpperRawColonPack
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hlowerPack0 : sixNodeSignedEndpointLowerRawColonPack
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  rw [hupperPack0, hlowerPack0]
  rw [sixNodeSignedEndpointReturnedUpperRoot_origin
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder,
    sixNodeSignedEndpointReturnedLowerRoot_origin
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder]

theorem sixNodeSignedEndpointUpperRawCurrentGap_origin
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointUpperRawCurrentGap
        lam base gamma beta pivot 0 = lam beta - lam gamma := by
  change
    sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack 0) -
        sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack 0) =
      lam beta - lam gamma
  have hpack0 : sixNodeSignedEndpointUpperRawColonPack
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  rw [hpack0]
  rw [sixNodeSignedEndpointCurrentUpperRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder,
    sixNodeSignedEndpointCurrentLowerRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder]

theorem sixNodeSignedEndpointUpperRawReturnedGap_origin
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
    sixNodeSignedEndpointUpperRawReturnedGap
        lam base gamma beta pivot 0 = lam beta - lam gamma := by
  change
    sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack 0) -
        sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack 0) =
      lam beta - lam gamma
  have hupperPack0 : sixNodeSignedEndpointUpperRawColonPack
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hlowerPack0 : sixNodeSignedEndpointLowerRawColonPack
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  rw [hupperPack0, hlowerPack0]
  rw [sixNodeSignedEndpointReturnedUpperRoot_origin
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder,
    sixNodeSignedEndpointReturnedLowerRoot_origin
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder]

/-! ## First-order motion of the exact returned gap -/

theorem
    analyticPairIdealMembershipAt_sixNodeSignedEndpointLowerRawRootIncrement_of_quadraticCoefficients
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
    (horder : lam gamma < lam beta)
    (hK : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    AnalyticPairIdealMembershipAt
      (fun p ↦
        sixNodeSignedEndpointLowerRawReturnedRoot
              lam base gamma beta pivot p -
          sixNodeSignedEndpointLowerRawCurrentRoot
              lam base gamma beta pivot false p)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  have hroot :=
    sixNodeSignedEndpointLowerRawRootIncrementGerm_mem_factorNormalIdeal_of_quadraticCoefficients
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hK
  rw [←
    sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
      hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta
        horder] at hroot
  let hfunA :=
    ((analyticAt_sixNodeSignedEndpointLowerRawReturnedRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).sub
      (analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false))
  apply (analyticPairIdealMembershipAt_iff_mem_span hfunA
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)).mpr
  have heq : analyticGermOfFun 0
      (sixNodeSignedEndpointLowerRawReturnedRoot
          lam base gamma beta pivot -
        sixNodeSignedEndpointLowerRawCurrentRoot
          lam base gamma beta pivot false) hfunA =
      sixNodeSignedEndpointLowerRawRootIncrementGerm
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta := by
    apply Subtype.ext
    rfl
  rw [heq]
  simpa [sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal] using hroot

theorem
    analyticPairIdealMembershipAt_sixNodeSignedEndpointUpperRawRootIncrement_of_quadraticCoefficients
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
    (horder : lam gamma < lam beta)
    (hK : ∀ j : Fin 2,
      sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    AnalyticPairIdealMembershipAt
      (fun p ↦
        sixNodeSignedEndpointUpperRawReturnedRoot
              lam base gamma beta pivot p -
          sixNodeSignedEndpointUpperRawCurrentRoot
              lam base gamma beta pivot true p)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  have hroot :=
    sixNodeSignedEndpointUpperRawRootIncrementGerm_mem_factorNormalIdeal_of_quadraticCoefficients
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hK
  rw [←
    sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
      hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta
        horder] at hroot
  let hfunA :=
    ((analyticAt_sixNodeSignedEndpointUpperRawReturnedRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).sub
      (analyticAt_sixNodeSignedEndpointUpperRawCurrentRoot
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true))
  apply (analyticPairIdealMembershipAt_iff_mem_span hfunA
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)).mpr
  have heq : analyticGermOfFun 0
      (sixNodeSignedEndpointUpperRawReturnedRoot
          lam base gamma beta pivot -
        sixNodeSignedEndpointUpperRawCurrentRoot
          lam base gamma beta pivot true) hfunA =
      sixNodeSignedEndpointUpperRawRootIncrementGerm
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta := by
    apply Subtype.ext
    rfl
  rw [heq]
  simpa [sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal] using hroot

/-- The exact returned-gap displacement is first order in the two moving
normals, simultaneously in both raw signed coordinate orders. -/
theorem
    analyticPairIdealMembershipAt_sixNodeSignedEndpointRaw_gapIncrement_pair_of_lowerClearedIdealMembership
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
    (horder : lam gamma < lam beta)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) :
    AnalyticPairIdealMembershipAt
        (fun p ↦
          sixNodeSignedEndpointLowerRawReturnedGap
                lam base gamma beta pivot p -
            sixNodeSignedEndpointLowerRawCurrentGap
                lam base gamma beta pivot p)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot) 0 ∧
      AnalyticPairIdealMembershipAt
        (fun p ↦
          sixNodeSignedEndpointUpperRawReturnedGap
                lam base gamma beta pivot p -
            sixNodeSignedEndpointUpperRawCurrentGap
                lam base gamma beta pivot p)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot) 0 := by
  have hKLower :=
    sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm_mem_of_clearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hKcleared
  have hKUpper : ∀ j : Fin 2,
      sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext := fun j ↦
    sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm_mem_of_lower
      hlam hdet henergy hdetNext henergyNext hfixed j (hKLower j)
  have hLower :=
    analyticPairIdealMembershipAt_sixNodeSignedEndpointLowerRawRootIncrement_of_quadraticCoefficients
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hKLower
  have hUpper :=
    analyticPairIdealMembershipAt_sixNodeSignedEndpointUpperRawRootIncrement_of_quadraticCoefficients
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hKUpper
  have hUpperOnLower := hUpper.comp_analyticAt
    (analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
      (gamma := gamma) (beta := beta))
    (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero
      (gamma := gamma) (beta := beta))
  have hLowerOnUpper := hLower.comp_analyticAt
    (analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
      (gamma := gamma) (beta := beta))
    (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero
      (gamma := gamma) (beta := beta))
  change AnalyticPairIdealMembershipAt
      (fun p ↦
        sixNodeSignedEndpointUpperRawReturnedRoot
              lam base gamma beta pivot
                (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) -
          sixNodeSignedEndpointLowerRawCurrentRoot
              lam base gamma beta pivot true p)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 at hUpperOnLower
  change AnalyticPairIdealMembershipAt
      (fun p ↦
        sixNodeSignedEndpointLowerRawReturnedRoot
              lam base gamma beta pivot
                (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) -
          sixNodeSignedEndpointUpperRawCurrentRoot
              lam base gamma beta pivot false p)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 at hLowerOnUpper
  have hUpperOnLower' : AnalyticPairIdealMembershipAt
      (fun p ↦
        sixNodeSignedEndpointUpperRawReturnedRoot
              lam base gamma beta pivot
                (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) -
          sixNodeSignedEndpointLowerRawCurrentRoot
              lam base gamma beta pivot true p)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
    exact hUpperOnLower
  have hLowerOnUpper' : AnalyticPairIdealMembershipAt
      (fun p ↦
        sixNodeSignedEndpointLowerRawReturnedRoot
              lam base gamma beta pivot
                (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) -
          sixNodeSignedEndpointUpperRawCurrentRoot
              lam base gamma beta pivot false p)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
    exact hLowerOnUpper
  constructor
  · have hdiff := hUpperOnLower'.swap_generators.sub hLower
    convert hdiff using 1
    funext p
    unfold sixNodeSignedEndpointLowerRawReturnedGap
      sixNodeSignedEndpointLowerRawCurrentGap
    ring
  · have hdiff := hUpper.sub hLowerOnUpper'.swap_generators
    convert hdiff using 1
    funext p
    unfold sixNodeSignedEndpointUpperRawReturnedGap
      sixNodeSignedEndpointUpperRawCurrentGap
    ring

/-! ## Exact normalized sources -/

def sixNodeSignedEndpointLowerRawExactReturnNormalizedSource
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  -sixNodeSignedEndpointLowerRawReturnedNormal
      lam base gamma beta pivot p /
      sixNodeSignedEndpointLowerRawReturnedGap
        lam base gamma beta pivot p +
    sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot p /
      sixNodeSignedEndpointLowerRawCurrentGap
        lam base gamma beta pivot p

def sixNodeSignedEndpointUpperRawExactReturnNormalizedSource
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  -sixNodeSignedEndpointUpperRawReturnedNormal
      lam base gamma beta pivot p /
      sixNodeSignedEndpointUpperRawReturnedGap
        lam base gamma beta pivot p +
    sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot p /
      sixNodeSignedEndpointUpperRawCurrentGap
        lam base gamma beta pivot p

/-- One lower calculation proves that both exact-return normalized physical sources lie in the corresponding square
of the two moving-normal ideals. -/
theorem
    analyticPairSquareMembershipAt_sixNodeSignedEndpointRaw_exactReturnNormalized_pair_of_lowerClearedIdealMembership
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
    (horder : lam gamma < lam beta)
    (hU : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) :
    AnalyticPairSquareMembershipAt
        (sixNodeSignedEndpointLowerRawExactReturnNormalizedSource
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot) 0 ∧
      AnalyticPairSquareMembershipAt
        (sixNodeSignedEndpointUpperRawExactReturnNormalizedSource
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot) 0 := by
  obtain ⟨hsquareLower, hsquareUpper⟩ :=
    analyticPairSquareMembershipAt_sixNodeSignedEndpointRaw_pair_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared
  obtain ⟨hgapLower, hgapUpper⟩ :=
    analyticPairIdealMembershipAt_sixNodeSignedEndpointRaw_gapIncrement_pair_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hKcleared
  have hgapNe : lam beta - lam gamma ≠ 0 :=
    sub_ne_zero.mpr horder.ne'
  have hcurrentLowerNe :
      sixNodeSignedEndpointLowerRawCurrentGap
        lam base gamma beta pivot 0 ≠ 0 := by
    rw [sixNodeSignedEndpointLowerRawCurrentGap_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder]
    exact hgapNe
  have hreturnedLowerNe :
      sixNodeSignedEndpointLowerRawReturnedGap
        lam base gamma beta pivot 0 ≠ 0 := by
    rw [sixNodeSignedEndpointLowerRawReturnedGap_origin
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder]
    exact hgapNe
  have hcurrentUpperNe :
      sixNodeSignedEndpointUpperRawCurrentGap
        lam base gamma beta pivot 0 ≠ 0 := by
    rw [sixNodeSignedEndpointUpperRawCurrentGap_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder]
    exact hgapNe
  have hreturnedUpperNe :
      sixNodeSignedEndpointUpperRawReturnedGap
        lam base gamma beta pivot 0 ≠ 0 := by
    rw [sixNodeSignedEndpointUpperRawReturnedGap_origin
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder]
    exact hgapNe
  constructor
  · exact analyticPairSquareMembershipAt_normalizedReturn_of_gapIncrement
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta)
      (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta)
      (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta)
      (analyticAt_sixNodeSignedEndpointLowerRawCurrentGap
        hlam hdet henergy hgb hbaseGamma hbaseBeta)
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedGap
        hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
          hbaseBeta)
      hcurrentLowerNe hreturnedLowerNe hsquareLower hgapLower
  · exact analyticPairSquareMembershipAt_normalizedReturn_of_gapIncrement
      (analyticAt_sixNodeSignedEndpointUpperRawReturnedNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta)
      (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta)
      (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta)
      (analyticAt_sixNodeSignedEndpointUpperRawCurrentGap
        hlam hdet henergy hgb hbaseGamma hbaseBeta)
      (analyticAt_sixNodeSignedEndpointUpperRawReturnedGap
        hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
          hbaseBeta)
      hcurrentUpperNe hreturnedUpperNe hsquareUpper hgapUpper

end

end ProofProject
