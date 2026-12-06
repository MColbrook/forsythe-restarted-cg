module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnClosure

@[expose] public section


/-!
# Algebraic form of the actual germ inputs

The actual returned normals and both current root normals are already
analytic. This file fixes canonical analytic-germ representatives and
shows that the three lower constructor inputs reduce to local
ring assertions:

* the returned-minus-current germ belongs to the square of the intrinsic
 normal ideal;
* the returned germ belongs to the horizontal face ideal;
* the horizontal face ideal is radical and the opposite normal avoids its
 minimal primes.

No analytic regularity hypothesis remains in these interfaces. The upper
statements are the reflected copies below.
-/

namespace ProofProject

noncomputable section

open Filter

abbrev SixNodeSignedEndpointTwoFaceReturnRaw (gamma beta : Fin 6) :=
  (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ

theorem analyticAt_sixNodeSignedEndpointTwoFaceReturnLastAmplitude
    {gamma beta : Fin 6} :
    AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2) 0 := by
  exact analyticAt_snd

/-! ## Canonical lower germs and ideals -/

def sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    Ideal (RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta)) :=
  Ideal.span ({
    analyticGermOfFun 0
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta),
    analyticGermOfFun 0
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta)} :
      Set (RealAnalyticGermAt
        (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta)))

def sixNodeSignedEndpointLowerRawHorizontalFaceIdeal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    Ideal (RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta)) :=
  Ideal.span ({
    analyticGermOfFun 0
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      analyticAt_sixNodeSignedEndpointTwoFaceReturnLastAmplitude,
    analyticGermOfFun 0
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta)} :
      Set (RealAnalyticGermAt
        (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta)))

def sixNodeSignedEndpointLowerRawIncrementGerm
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
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta) :=
  analyticGermOfFun 0
    (fun p ↦
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p -
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p)
    (analyticAt_sixNodeSignedEndpointRawReturnedNormalIncrements
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).1

def sixNodeSignedEndpointLowerRawReturnedGerm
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
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointLowerRawReturnedNormal
      lam base gamma beta pivot)
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta)

def sixNodeSignedEndpointLowerRawOppositeNormalGerm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot)
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)

/-! ## Lower constructor inputs from ring statements -/

theorem
    analyticPairSquareMembershipAt_sixNodeSignedEndpointLowerRaw_of_germ_mem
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
    (hmem : sixNodeSignedEndpointLowerRawIncrementGerm
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta ∈
      (sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta) ^ 2) :
    AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointLowerRawReturnedNormal
              lam base gamma beta pivot p -
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  refine ⟨
    (analyticAt_sixNodeSignedEndpointRawReturnedNormalIncrements
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).1,
    analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta,
    analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta, ?_⟩
  simpa [sixNodeSignedEndpointLowerRawIncrementGerm,
    sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal] using hmem

theorem
    analyticPairIdealMembershipAt_sixNodeSignedEndpointLowerRawReturned_of_germ_mem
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
    (hmem : sixNodeSignedEndpointLowerRawReturnedGerm
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta ∈
      sixNodeSignedEndpointLowerRawHorizontalFaceIdeal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta) :
    AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
  apply (analyticPairIdealMembershipAt_iff_mem_span
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta)
    analyticAt_sixNodeSignedEndpointTwoFaceReturnLastAmplitude
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)).mpr
  simpa [sixNodeSignedEndpointLowerRawReturnedGerm,
    sixNodeSignedEndpointLowerRawHorizontalFaceIdeal] using hmem

theorem
    analyticPairColonCancellationAt_sixNodeSignedEndpointLowerRaw_of_radical_avoidance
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
    (hradical : (sixNodeSignedEndpointLowerRawHorizontalFaceIdeal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).IsRadical)
    (havoid : ∀ p ∈
        (sixNodeSignedEndpointLowerRawHorizontalFaceIdeal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta).minimalPrimes,
      sixNodeSignedEndpointLowerRawOppositeNormalGerm
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta ∉ p) :
    AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
  apply analyticPairColonCancellationAt_of_isRadical_of_not_mem_minimalPrimes
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)
    analyticAt_sixNodeSignedEndpointTwoFaceReturnLastAmplitude
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)
  · simpa [sixNodeSignedEndpointLowerRawHorizontalFaceIdeal] using hradical
  · simpa [sixNodeSignedEndpointLowerRawHorizontalFaceIdeal,
      sixNodeSignedEndpointLowerRawOppositeNormalGerm] using havoid

/-! ## Canonical upper germs and ideals -/

def sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    Ideal (RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta)) :=
  Ideal.span ({
    analyticGermOfFun 0
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta),
    analyticGermOfFun 0
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta)} :
      Set (RealAnalyticGermAt
        (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta)))

def sixNodeSignedEndpointUpperRawHorizontalFaceIdeal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    Ideal (RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta)) :=
  Ideal.span ({
    analyticGermOfFun 0
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      analyticAt_sixNodeSignedEndpointTwoFaceReturnLastAmplitude,
    analyticGermOfFun 0
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta)} :
      Set (RealAnalyticGermAt
        (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta)))

def sixNodeSignedEndpointUpperRawIncrementGerm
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
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta) :=
  analyticGermOfFun 0
    (fun p ↦
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p -
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p)
    (analyticAt_sixNodeSignedEndpointRawReturnedNormalIncrements
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).2

def sixNodeSignedEndpointUpperRawReturnedGerm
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
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointUpperRawReturnedNormal
      lam base gamma beta pivot)
    (analyticAt_sixNodeSignedEndpointUpperRawReturnedNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta)

def sixNodeSignedEndpointUpperRawOppositeNormalGerm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot)
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)

/-! ## Upper constructor inputs from ring statements -/

theorem
    analyticPairSquareMembershipAt_sixNodeSignedEndpointUpperRaw_of_germ_mem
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
    (hmem : sixNodeSignedEndpointUpperRawIncrementGerm
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta ∈
      (sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta) ^ 2) :
    AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p -
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  refine ⟨
    (analyticAt_sixNodeSignedEndpointRawReturnedNormalIncrements
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta).2,
    analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta,
    analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta, ?_⟩
  simpa [sixNodeSignedEndpointUpperRawIncrementGerm,
    sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal] using hmem

theorem
    analyticPairIdealMembershipAt_sixNodeSignedEndpointUpperRawReturned_of_germ_mem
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
    (hmem : sixNodeSignedEndpointUpperRawReturnedGerm
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta ∈
      sixNodeSignedEndpointUpperRawHorizontalFaceIdeal
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta) :
    AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
  apply (analyticPairIdealMembershipAt_iff_mem_span
    (analyticAt_sixNodeSignedEndpointUpperRawReturnedNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta)
    analyticAt_sixNodeSignedEndpointTwoFaceReturnLastAmplitude
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)).mpr
  simpa [sixNodeSignedEndpointUpperRawReturnedGerm,
    sixNodeSignedEndpointUpperRawHorizontalFaceIdeal] using hmem

theorem
    analyticPairColonCancellationAt_sixNodeSignedEndpointUpperRaw_of_radical_avoidance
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
    (hradical : (sixNodeSignedEndpointUpperRawHorizontalFaceIdeal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).IsRadical)
    (havoid : ∀ p ∈
        (sixNodeSignedEndpointUpperRawHorizontalFaceIdeal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
            hbaseGamma hbaseBeta).minimalPrimes,
      sixNodeSignedEndpointUpperRawOppositeNormalGerm
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
          hbaseGamma hbaseBeta ∉ p) :
    AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
  apply analyticPairColonCancellationAt_of_isRadical_of_not_mem_minimalPrimes
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)
    analyticAt_sixNodeSignedEndpointTwoFaceReturnLastAmplitude
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta)
  · simpa [sixNodeSignedEndpointUpperRawHorizontalFaceIdeal] using hradical
  · simpa [sixNodeSignedEndpointUpperRawHorizontalFaceIdeal,
      sixNodeSignedEndpointUpperRawOppositeNormalGerm] using havoid

end

end ProofProject
