module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnIntrinsicIdeal

@[expose] public section


/-!
# Coefficient-to-moving-evaluation square adapter

The assertion is naturally stated for the two coefficients of the
returned affine-normal increment. The constructor instead asks for
the increment evaluated at the moving returned root. This module treats
the elementary local-ring passage between them.

No symbolic-to-ordinary promotion is asserted here. the hypotheses
are exactly coefficient-increment membership in the ordinary square and
first-order membership of the labelled root increment.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

private theorem analyticAt_pi_apply_twoFaceReturn (i : Fin n) (w : Fin n → ℝ) :
    AnalyticAt ℝ (fun v : Fin n → ℝ ↦ v i) w :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w

/-- Evaluating a second-order affine-coefficient increment at a moving
root stays second order.  The correction from moving the root is the
product of the old slope and the first-order root displacement. -/
theorem affineMovingEvaluationIncrement_mem_ideal_sq
    {R : Type*} [CommRing R] {I : Ideal R}
    {g0 g1 u1 rPlus dr : R}
    (hg0 : g0 ∈ I ^ 2) (hg1 : g1 ∈ I ^ 2)
    (hu1 : u1 ∈ I) (hdr : dr ∈ I) :
    g1 * rPlus + g0 + u1 * dr ∈ I ^ 2 := by
  have hroot : u1 * dr ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hu1 hdr
  exact (I ^ 2).add_mem
    ((I ^ 2).add_mem ((I ^ 2).mul_mem_right rPlus hg1) hg0) hroot

/-- A labelled root displacement is in an ideal as soon as both monic
quadratic coefficient displacements are in that ideal.  Separation enters
only through the supplied inverse of the usual divided-root denominator. -/
theorem rootIncrement_mem_ideal_of_quadraticCoefficientIncrements
    {R : Type*} [CommRing R] {I : Ideal R}
    {r rPlus k0 k1 k0Plus k1Plus denominatorInv : R}
    (hr : r ^ 2 + k1 * r + k0 = 0)
    (hrPlus : rPlus ^ 2 + k1Plus * rPlus + k0Plus = 0)
    (hinv : denominatorInv * (rPlus + r + k1) = 1)
    (hk0 : k0Plus - k0 ∈ I) (hk1 : k1Plus - k1 ∈ I) :
    rPlus - r ∈ I := by
  have hcoeff : (k1Plus - k1) * rPlus + (k0Plus - k0) ∈ I :=
    I.add_mem (I.mul_mem_right rPlus hk1) hk0
  have hproduct : (rPlus - r) * (rPlus + r + k1) ∈ I := by
    have heq :
        (rPlus - r) * (rPlus + r + k1) =
          -((k1Plus - k1) * rPlus + (k0Plus - k0)) := by
      linear_combination hrPlus - hr
    rw [heq]
    exact I.neg_mem hcoeff
  have hscaled := I.mul_mem_left denominatorInv hproduct
  have heq :
      denominatorInv * ((rPlus - r) * (rPlus + r + k1)) =
        rPlus - r := by
    calc
      denominatorInv * ((rPlus - r) * (rPlus + r + k1)) =
        (rPlus - r) * (denominatorInv * (rPlus + r + k1)) := by ring
      _ = rPlus - r := by rw [hinv, mul_one]
  rwa [heq] at hscaled

/-! ## Lower raw ordering -/

def sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointCurrentQuadraticCoefficients
    lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p) j

def sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointReturnedQuadraticCoefficients
    lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p) j

theorem analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (j : Fin 2) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j) 0 := by
  let pack := sixNodeSignedEndpointLowerRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hcoeff :=
    analyticAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet henergy
  have hcoeffAt : AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot) (pack 0) := by
    rw [hpack0]
    exact hcoeff
  have hvec := hcoeffAt.comp hpack
  have hproj := AnalyticAt.comp
    (g := fun v : Fin 2 → ℝ ↦ v j)
    (f := fun p ↦ sixNodeSignedEndpointCurrentQuadraticCoefficients
      lam base gamma beta pivot (pack p))
    (analyticAt_pi_apply_twoFaceReturn j
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot (pack 0))) hvec
  change AnalyticAt ℝ (fun p ↦
    sixNodeSignedEndpointCurrentQuadraticCoefficients
      lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p) j) 0
  simpa [pack, Function.comp_def] using hproj

theorem analyticAt_sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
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
    (j : Fin 2) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
        lam base gamma beta pivot j) 0 := by
  let pack := sixNodeSignedEndpointLowerRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hcoeff :=
    analyticAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext hfixed
  have hcoeffAt : AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot) (pack 0) := by
    rw [hpack0]
    exact hcoeff
  have hvec := hcoeffAt.comp hpack
  have hproj := AnalyticAt.comp
    (g := fun v : Fin 2 → ℝ ↦ v j)
    (f := fun p ↦ sixNodeSignedEndpointReturnedQuadraticCoefficients
      lam base gamma beta pivot (pack p))
    (analyticAt_pi_apply_twoFaceReturn j
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot (pack 0))) hvec
  change AnalyticAt ℝ (fun p ↦
    sixNodeSignedEndpointReturnedQuadraticCoefficients
      lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p) j) 0
  simpa [pack, Function.comp_def] using hproj

def sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficientGerm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      lam base gamma beta pivot j)
    (analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      hlam hdet henergy j)

def sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficientGerm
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
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
      lam base gamma beta pivot j)
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
      hlam hdet henergy hdetNext henergyNext hfixed j)

def sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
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
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j -
    sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficientGerm
      (pivot := pivot) hlam hdet henergy j

def sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p)))).coeff (j : ℕ)

def sixNodeSignedEndpointLowerRawReturnedRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
    (sixNodeSignedEndpointLowerRawColonPack p)

theorem analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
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
    (j : Fin 2) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
        lam base gamma beta pivot j) 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let pack := sixNodeSignedEndpointLowerRawColonPack
    (gamma := gamma) (beta := beta)
  let returnedWeight := fun p ↦ threeStepWeightReturn lam
    (sixNodeSignedEndpointWeight base gamma beta pivot p)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 = origin := rfl
  have hreturned : AnalyticAt ℝ returnedWeight origin :=
    analyticAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hreturnedAt : AnalyticAt ℝ returnedWeight (pack 0) := by
    rw [hpack0]
    exact hreturned
  have hinner : AnalyticAt ℝ (fun p ↦ returnedWeight (pack p)) 0 :=
    hreturnedAt.comp hpack
  have hreturn0 : returnedWeight origin = base := by
    simpa [returnedWeight, origin] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
    hlam hdet henergy hdetNext j
  have houterAt : AnalyticAt ℝ
      (fun w : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
      (returnedWeight (pack 0)) := by
    rw [hpack0, hreturn0]
    exact houter
  have hcomp := AnalyticAt.comp
    (g := fun w : Fin 6 → ℝ ↦
      (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
    (f := fun p ↦ returnedWeight (pack p)) houterAt hinner
  change AnalyticAt ℝ (fun p ↦
    (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p)))).coeff (j : ℕ)) 0
  simpa [returnedWeight, pack, Function.comp_def] using hcomp

theorem analyticAt_sixNodeSignedEndpointLowerRawReturnedRoot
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
      (sixNodeSignedEndpointLowerRawReturnedRoot
        lam base gamma beta pivot) 0 := by
  let pack := sixNodeSignedEndpointLowerRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hroot := analyticAt_sixNodeSignedEndpointReturnedLowerRoot
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta
  have hrootAt : AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedLowerRoot
        lam base gamma beta pivot) (pack 0) := by
    rw [hpack0]
    exact hroot
  change AnalyticAt ℝ (fun p ↦
    sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack p)) 0
  simpa [pack, Function.comp_def] using hrootAt.comp hpack

def sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficientGerm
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
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
      lam base gamma beta pivot j)
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
      hlam hdet henergy hdetNext henergyNext hfixed j)

def sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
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
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j -
    sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext j

def sixNodeSignedEndpointLowerRawReturnedRootGerm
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
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointLowerRawReturnedRoot
      lam base gamma beta pivot)
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedRoot
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta)

def sixNodeSignedEndpointLowerRawCurrentRootGerm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (upper : Bool) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot upper)
    (analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta upper)

def sixNodeSignedEndpointLowerRawRootIncrementGerm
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
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  sixNodeSignedEndpointLowerRawReturnedRootGerm
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta -
    sixNodeSignedEndpointLowerRawCurrentRootGerm
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false

/-- Exact moving-evaluation expansion in the lower raw ordering. -/
theorem eventually_sixNodeSignedEndpointLowerRawIncrement_eq_coefficientRootExpansion
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ∀ᶠ p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta in nhds 0,
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p -
          sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p =
        (sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot 1 p -
            sixNodeSignedEndpointLowerRawFactorNormalCoefficient
              lam base gamma beta pivot 1 p) *
            sixNodeSignedEndpointLowerRawReturnedRoot
              lam base gamma beta pivot p +
          (sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot 0 p -
            sixNodeSignedEndpointLowerRawFactorNormalCoefficient
              lam base gamma beta pivot 0 p) +
          sixNodeSignedEndpointLowerRawFactorNormalCoefficient
              lam base gamma beta pivot 1 p *
            (sixNodeSignedEndpointLowerRawReturnedRoot
                lam base gamma beta pivot p -
              sixNodeSignedEndpointLowerRawCurrentRoot
                lam base gamma beta pivot false p) := by
  have hnormal :=
    eventually_sixNodeSignedEndpointLowerRawNormals_eq_affineCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext
  filter_upwards [hnormal] with p hp
  rw [hp.1]
  unfold sixNodeSignedEndpointLowerRawReturnedNormal
    sixNodeSignedEndpointReturnedLowerMovingNormal
    sixNodeActualWeightMovingLowerRootNormalReturn
    sixNodeSignedEndpointLowerRawReturnedRoot
    sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
    sixNodeSignedEndpointReturnedLowerRoot
    sixNodeSignedEndpointReturnedQuadraticCoefficients
    sixNodeExplicitFactorCoordinates
    sixNodeExplicitFactorNormalCoefficients
  simp only [sixNodeAffineCoefficientEval_apply]
  ring

theorem sixNodeSignedEndpointLowerRawIncrementGerm_eq_coefficientRootExpansion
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
    sixNodeSignedEndpointLowerRawIncrementGerm
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
            hbaseGamma hbaseBeta =
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
            (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed 1 *
          sixNodeSignedEndpointLowerRawReturnedRootGerm
            (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta +
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed 0 +
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
            (pivot := pivot) hlam hdet henergy hdetNext 1 *
          sixNodeSignedEndpointLowerRawRootIncrementGerm
            (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  have h :=
    eventually_sixNodeSignedEndpointLowerRawIncrement_eq_coefficientRootExpansion
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext
  filter_upwards [h] with p hp
  simpa [sixNodeSignedEndpointLowerRawIncrementGerm,
    sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm,
    sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficientGerm,
    sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm,
    sixNodeSignedEndpointLowerRawReturnedRootGerm,
    sixNodeSignedEndpointLowerRawRootIncrementGerm] using hp

/-- Lower coefficient membership plus first-order root motion is
exactly enough for the moving returned normal required by the two-face return. -/
theorem sixNodeSignedEndpointLowerRawIncrementGerm_mem_coefficient_sq_of_coefficients_root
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
    (hcoeff : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hroot : sixNodeSignedEndpointLowerRawRootIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    sixNodeSignedEndpointLowerRawIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2 := by
  rw [sixNodeSignedEndpointLowerRawIncrementGerm_eq_coefficientRootExpansion
    hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta]
  apply affineMovingEvaluationIncrement_mem_ideal_sq
  · exact hcoeff 0
  · exact hcoeff 1
  · exact Ideal.subset_span (by simp)
  · exact hroot

/-- Separation makes the labelled lower root an analytic function of the
two recovered-quadratic coefficients.  Hence coefficient displacement in
the factor-normal ideal already implies first-order root displacement in
that ideal. -/
theorem sixNodeSignedEndpointLowerRawRootIncrementGerm_mem_factorNormalIdeal_of_quadraticCoefficients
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
    (hcoeff : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    sixNodeSignedEndpointLowerRawRootIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let I := sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
    (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext
  let r : Raw → ℝ := sixNodeSignedEndpointLowerRawCurrentRoot
    lam base gamma beta pivot false
  let rPlus : Raw → ℝ := sixNodeSignedEndpointLowerRawReturnedRoot
    lam base gamma beta pivot
  let k0 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      lam base gamma beta pivot 0
  let k1 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      lam base gamma beta pivot 1
  let k0Plus : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
      lam base gamma beta pivot 0
  let k1Plus : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
      lam base gamma beta pivot 1
  have hrA : AnalyticAt ℝ r 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false
  have hrPlusA : AnalyticAt ℝ rPlus 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawReturnedRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  have hk0A : AnalyticAt ℝ k0 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy 0
  have hk1A : AnalyticAt ℝ k1 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy 1
  have hk0PlusA : AnalyticAt ℝ k0Plus 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed 0
  have hk1PlusA : AnalyticAt ℝ k1Plus 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed 1
  let rG : RealAnalyticGermAt (0 : Raw) := analyticGermOfFun 0 r hrA
  let rPlusG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 rPlus hrPlusA
  let k0G : RealAnalyticGermAt (0 : Raw) := analyticGermOfFun 0 k0 hk0A
  let k1G : RealAnalyticGermAt (0 : Raw) := analyticGermOfFun 0 k1 hk1A
  let k0PlusG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 k0Plus hk0PlusA
  let k1PlusG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 k1Plus hk1PlusA
  let pack := sixNodeSignedEndpointLowerRawColonPack
    (gamma := gamma) (beta := beta)
  have hpackA : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p : Raw ↦ (p.1.1, (p.1.2, p.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hdiscChart :=
    eventually_sixNodeSignedEndpoint_discriminants_positive_and_opposite_separated
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hpack0] using hpackA.continuousAt.tendsto
  have hdisc := hpackT.eventually hdiscChart
  have hrEq : rG ^ 2 + k1G * rG + k0G = 0 := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hdisc] with p hp
    have heq := sixNodeLowerRootOfCoefficients_equation hp.1.le
    simpa [rG, k0G, k1G, r, k0, k1,
      sixNodeSignedEndpointLowerRawCurrentRoot,
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient,
      sixNodeSignedEndpointCurrentLowerRoot] using heq
  have hrPlusEq : rPlusG ^ 2 + k1PlusG * rPlusG + k0PlusG = 0 := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hdisc] with p hp
    have heq := sixNodeLowerRootOfCoefficients_equation hp.2.1.le
    simpa [rPlusG, k0PlusG, k1PlusG, rPlus, k0Plus, k1Plus,
      sixNodeSignedEndpointLowerRawReturnedRoot,
      sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient,
      sixNodeSignedEndpointReturnedLowerRoot] using heq
  let denominator : Raw → ℝ := fun p ↦ rPlus p + r p + k1 p
  have hdenA : AnalyticAt ℝ denominator 0 :=
    (hrPlusA.add hrA).add hk1A
  have hr0 : r 0 = lam gamma := by
    simpa [r, sixNodeSignedEndpointLowerRawCurrentRoot, pack, hpack0] using
      sixNodeSignedEndpointCurrentLowerRoot_origin
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hrPlus0 : rPlus 0 = lam gamma := by
    simpa [rPlus, sixNodeSignedEndpointLowerRawReturnedRoot, pack, hpack0] using
      sixNodeSignedEndpointReturnedLowerRoot_origin
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder
  obtain ⟨_, hk1Origin⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hk10 : k1 0 = -(lam gamma + lam beta) := by
    simpa [k1, sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient,
      pack, hpack0] using hk1Origin
  have hden0 : denominator 0 ≠ 0 := by
    rw [show denominator 0 = lam gamma - lam beta by
      simp only [denominator, hrPlus0, hr0, hk10]
      ring]
    exact sub_ne_zero.mpr horder.ne
  obtain ⟨denominatorInv, hdenInv⟩ :=
    exists_analytic_germ_inverse hdenA hden0
  have hdenG : analyticGermOfFun 0 denominator hdenA =
      rPlusG + rG + k1G := by
    apply Subtype.ext
    rfl
  have hinv : denominatorInv * (rPlusG + rG + k1G) = 1 := by
    rw [← hdenG]
    exact hdenInv
  have hk0Mem : k0PlusG - k0G ∈ I := by
    simpa [I, k0PlusG, k0G,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm,
      sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficientGerm,
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficientGerm,
      k0Plus, k0] using hcoeff 0
  have hk1Mem : k1PlusG - k1G ∈ I := by
    simpa [I, k1PlusG, k1G,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm,
      sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficientGerm,
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficientGerm,
      k1Plus, k1] using hcoeff 1
  have hroot : rPlusG - rG ∈ I :=
    rootIncrement_mem_ideal_of_quadraticCoefficientIncrements
      hrEq hrPlusEq hinv hk0Mem hk1Mem
  simpa [I, rPlusG, rG,
    sixNodeSignedEndpointLowerRawRootIncrementGerm,
    sixNodeSignedEndpointLowerRawReturnedRootGerm,
    sixNodeSignedEndpointLowerRawCurrentRootGerm,
    rPlus, r] using hroot

/-! ## Reflected upper raw ordering -/

def sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointCurrentQuadraticCoefficients
    lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p) j

def sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointReturnedQuadraticCoefficients
    lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p) j

theorem analyticAt_sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (j : Fin 2) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j) 0 := by
  let pack := sixNodeSignedEndpointUpperRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hcoeff :=
    analyticAt_sixNodeSignedEndpointCurrentQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet henergy
  have hcoeffAt : AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot) (pack 0) := by
    rw [hpack0]
    exact hcoeff
  have hvec := hcoeffAt.comp hpack
  have hproj := AnalyticAt.comp
    (g := fun v : Fin 2 → ℝ ↦ v j)
    (f := fun p ↦ sixNodeSignedEndpointCurrentQuadraticCoefficients
      lam base gamma beta pivot (pack p))
    (analyticAt_pi_apply_twoFaceReturn j
      (sixNodeSignedEndpointCurrentQuadraticCoefficients
        lam base gamma beta pivot (pack 0))) hvec
  change AnalyticAt ℝ (fun p ↦
    sixNodeSignedEndpointCurrentQuadraticCoefficients
      lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p) j) 0
  simpa [pack, Function.comp_def] using hproj

theorem analyticAt_sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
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
    (j : Fin 2) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
        lam base gamma beta pivot j) 0 := by
  let pack := sixNodeSignedEndpointUpperRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hcoeff :=
    analyticAt_sixNodeSignedEndpointReturnedQuadraticCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext hfixed
  have hcoeffAt : AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot) (pack 0) := by
    rw [hpack0]
    exact hcoeff
  have hvec := hcoeffAt.comp hpack
  have hproj := AnalyticAt.comp
    (g := fun v : Fin 2 → ℝ ↦ v j)
    (f := fun p ↦ sixNodeSignedEndpointReturnedQuadraticCoefficients
      lam base gamma beta pivot (pack p))
    (analyticAt_pi_apply_twoFaceReturn j
      (sixNodeSignedEndpointReturnedQuadraticCoefficients
        lam base gamma beta pivot (pack 0))) hvec
  change AnalyticAt ℝ (fun p ↦
    sixNodeSignedEndpointReturnedQuadraticCoefficients
      lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p) j) 0
  simpa [pack, Function.comp_def] using hproj

def sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficientGerm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
      lam base gamma beta pivot j)
    (analyticAt_sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
      hlam hdet henergy j)

def sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficientGerm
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
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
      lam base gamma beta pivot j)
    (analyticAt_sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
      hlam hdet henergy hdetNext henergyNext hfixed j)

def sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm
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
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j -
    sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficientGerm
      (pivot := pivot) hlam hdet henergy j

def sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p)))).coeff (j : ℕ)

def sixNodeSignedEndpointUpperRawReturnedRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) : ℝ :=
  sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
    (sixNodeSignedEndpointUpperRawColonPack p)

theorem analyticAt_sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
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
    (j : Fin 2) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
        lam base gamma beta pivot j) 0 := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let pack := sixNodeSignedEndpointUpperRawColonPack
    (gamma := gamma) (beta := beta)
  let returnedWeight := fun p ↦ threeStepWeightReturn lam
    (sixNodeSignedEndpointWeight base gamma beta pivot p)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : pack 0 = origin := rfl
  have hreturned : AnalyticAt ℝ returnedWeight origin :=
    analyticAt_threeStepWeightReturn_sixNodeSignedEndpointWeight
      lam base gamma beta pivot hdet henergy hdetNext henergyNext
  have hreturnedAt : AnalyticAt ℝ returnedWeight (pack 0) := by
    rw [hpack0]
    exact hreturned
  have hinner : AnalyticAt ℝ (fun p ↦ returnedWeight (pack p)) 0 :=
    hreturnedAt.comp hpack
  have hreturn0 : returnedWeight origin = base := by
    simpa [returnedWeight, origin] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
    hlam hdet henergy hdetNext j
  have houterAt : AnalyticAt ℝ
      (fun w : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
      (returnedWeight (pack 0)) := by
    rw [hpack0, hreturn0]
    exact houter
  have hcomp := AnalyticAt.comp
    (g := fun w : Fin 6 → ℝ ↦
      (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
    (f := fun p ↦ returnedWeight (pack p)) houterAt hinner
  change AnalyticAt ℝ (fun p ↦
    (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p)))).coeff (j : ℕ)) 0
  simpa [returnedWeight, pack, Function.comp_def] using hcomp

theorem analyticAt_sixNodeSignedEndpointUpperRawReturnedRoot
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
      (sixNodeSignedEndpointUpperRawReturnedRoot
        lam base gamma beta pivot) 0 := by
  let pack := sixNodeSignedEndpointUpperRawColonPack
    (gamma := gamma) (beta := beta)
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hroot := analyticAt_sixNodeSignedEndpointReturnedUpperRoot
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta
  have hrootAt : AnalyticAt ℝ
      (sixNodeSignedEndpointReturnedUpperRoot
        lam base gamma beta pivot) (pack 0) := by
    rw [hpack0]
    exact hroot
  change AnalyticAt ℝ (fun p ↦
    sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack p)) 0
  simpa [pack, Function.comp_def] using hrootAt.comp hpack

def sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficientGerm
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
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
      lam base gamma beta pivot j)
    (analyticAt_sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
      hlam hdet henergy hdetNext henergyNext hfixed j)

def sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm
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
    (j : Fin 2) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j -
    sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
      (pivot := pivot) hlam hdet henergy hdetNext j

def sixNodeSignedEndpointUpperRawReturnedRootGerm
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
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointUpperRawReturnedRoot
      lam base gamma beta pivot)
    (analyticAt_sixNodeSignedEndpointUpperRawReturnedRoot
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta)

def sixNodeSignedEndpointUpperRawCurrentRootGerm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (upper : Bool) :
    RealAnalyticGermAt
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  analyticGermOfFun 0
    (sixNodeSignedEndpointUpperRawCurrentRoot
      lam base gamma beta pivot upper)
    (analyticAt_sixNodeSignedEndpointUpperRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta upper)

def sixNodeSignedEndpointUpperRawRootIncrementGerm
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
      (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :=
  sixNodeSignedEndpointUpperRawReturnedRootGerm
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta -
    sixNodeSignedEndpointUpperRawCurrentRootGerm
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true

/-- Exact moving-evaluation expansion in the reflected upper raw ordering. -/
theorem eventually_sixNodeSignedEndpointUpperRawIncrement_eq_coefficientRootExpansion
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    ∀ᶠ p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta in nhds 0,
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p -
          sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p =
        (sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot 1 p -
            sixNodeSignedEndpointUpperRawFactorNormalCoefficient
              lam base gamma beta pivot 1 p) *
            sixNodeSignedEndpointUpperRawReturnedRoot
              lam base gamma beta pivot p +
          (sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot 0 p -
            sixNodeSignedEndpointUpperRawFactorNormalCoefficient
              lam base gamma beta pivot 0 p) +
          sixNodeSignedEndpointUpperRawFactorNormalCoefficient
              lam base gamma beta pivot 1 p *
            (sixNodeSignedEndpointUpperRawReturnedRoot
                lam base gamma beta pivot p -
              sixNodeSignedEndpointUpperRawCurrentRoot
                lam base gamma beta pivot true p) := by
  have hnormal :=
    eventually_sixNodeSignedEndpointUpperRawNormals_eq_affineCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext
  filter_upwards [hnormal] with p hp
  rw [hp.1]
  unfold sixNodeSignedEndpointUpperRawReturnedNormal
    sixNodeSignedEndpointReturnedUpperMovingNormal
    sixNodeActualWeightMovingUpperRootNormalReturn
    sixNodeSignedEndpointUpperRawReturnedRoot
    sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
    sixNodeSignedEndpointReturnedUpperRoot
    sixNodeSignedEndpointReturnedQuadraticCoefficients
    sixNodeExplicitFactorCoordinates
    sixNodeExplicitFactorNormalCoefficients
  simp only [sixNodeAffineCoefficientEval_apply]
  ring

theorem sixNodeSignedEndpointUpperRawIncrementGerm_eq_coefficientRootExpansion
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
    sixNodeSignedEndpointUpperRawIncrementGerm
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
            hbaseGamma hbaseBeta =
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm
            (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed 1 *
          sixNodeSignedEndpointUpperRawReturnedRootGerm
            (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta +
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed 0 +
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
            (pivot := pivot) hlam hdet henergy hdetNext 1 *
          sixNodeSignedEndpointUpperRawRootIncrementGerm
            (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  have h :=
    eventually_sixNodeSignedEndpointUpperRawIncrement_eq_coefficientRootExpansion
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext
  filter_upwards [h] with p hp
  simpa [sixNodeSignedEndpointUpperRawIncrementGerm,
    sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm,
    sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficientGerm,
    sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm,
    sixNodeSignedEndpointUpperRawReturnedRootGerm,
    sixNodeSignedEndpointUpperRawRootIncrementGerm] using hp

/-- Reflected upper coefficient membership plus first-order root
motion is enough for the moving returned normal required by the two-face return. -/
theorem sixNodeSignedEndpointUpperRawIncrementGerm_mem_coefficient_sq_of_coefficients_root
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
    (hcoeff : ∀ j : Fin 2,
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hroot : sixNodeSignedEndpointUpperRawRootIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    sixNodeSignedEndpointUpperRawIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2 := by
  rw [sixNodeSignedEndpointUpperRawIncrementGerm_eq_coefficientRootExpansion
    hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta]
  apply affineMovingEvaluationIncrement_mem_ideal_sq
  · exact hcoeff 0
  · exact hcoeff 1
  · exact Ideal.subset_span (by simp)
  · exact hroot

/-- Reflected separated-root version of the recovered-quadratic coefficient
adapter. -/
theorem sixNodeSignedEndpointUpperRawRootIncrementGerm_mem_factorNormalIdeal_of_quadraticCoefficients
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
    (hcoeff : ∀ j : Fin 2,
      sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    sixNodeSignedEndpointUpperRawRootIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let I := sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
    (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext
  let r : Raw → ℝ := sixNodeSignedEndpointUpperRawCurrentRoot
    lam base gamma beta pivot true
  let rPlus : Raw → ℝ := sixNodeSignedEndpointUpperRawReturnedRoot
    lam base gamma beta pivot
  let k0 : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
      lam base gamma beta pivot 0
  let k1 : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
      lam base gamma beta pivot 1
  let k0Plus : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
      lam base gamma beta pivot 0
  let k1Plus : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
      lam base gamma beta pivot 1
  have hrA : AnalyticAt ℝ r 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true
  have hrPlusA : AnalyticAt ℝ rPlus 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawReturnedRoot
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  have hk0A : AnalyticAt ℝ k0 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy 0
  have hk1A : AnalyticAt ℝ k1 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy 1
  have hk0PlusA : AnalyticAt ℝ k0Plus 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed 0
  have hk1PlusA : AnalyticAt ℝ k1Plus 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed 1
  let rG : RealAnalyticGermAt (0 : Raw) := analyticGermOfFun 0 r hrA
  let rPlusG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 rPlus hrPlusA
  let k0G : RealAnalyticGermAt (0 : Raw) := analyticGermOfFun 0 k0 hk0A
  let k1G : RealAnalyticGermAt (0 : Raw) := analyticGermOfFun 0 k1 hk1A
  let k0PlusG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 k0Plus hk0PlusA
  let k1PlusG : RealAnalyticGermAt (0 : Raw) :=
    analyticGermOfFun 0 k1Plus hk1PlusA
  let pack := sixNodeSignedEndpointUpperRawColonPack
    (gamma := gamma) (beta := beta)
  have hpackA : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun p : Raw ↦ (p.1.1, (p.2, p.1.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst))
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hdiscChart :=
    eventually_sixNodeSignedEndpoint_discriminants_positive_and_opposite_separated
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hpack0] using hpackA.continuousAt.tendsto
  have hdisc := hpackT.eventually hdiscChart
  have hrEq : rG ^ 2 + k1G * rG + k0G = 0 := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hdisc] with p hp
    have heq := sixNodeUpperRootOfCoefficients_equation hp.1.le
    simpa [rG, k0G, k1G, r, k0, k1,
      sixNodeSignedEndpointUpperRawCurrentRoot,
      sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient,
      sixNodeSignedEndpointCurrentUpperRoot] using heq
  have hrPlusEq : rPlusG ^ 2 + k1PlusG * rPlusG + k0PlusG = 0 := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hdisc] with p hp
    have heq := sixNodeUpperRootOfCoefficients_equation hp.2.1.le
    simpa [rPlusG, k0PlusG, k1PlusG, rPlus, k0Plus, k1Plus,
      sixNodeSignedEndpointUpperRawReturnedRoot,
      sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient,
      sixNodeSignedEndpointReturnedUpperRoot] using heq
  let denominator : Raw → ℝ := fun p ↦ rPlus p + r p + k1 p
  have hdenA : AnalyticAt ℝ denominator 0 :=
    (hrPlusA.add hrA).add hk1A
  have hr0 : r 0 = lam beta := by
    simpa [r, sixNodeSignedEndpointUpperRawCurrentRoot, pack, hpack0] using
      sixNodeSignedEndpointCurrentUpperRoot_origin
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hrPlus0 : rPlus 0 = lam beta := by
    simpa [rPlus, sixNodeSignedEndpointUpperRawReturnedRoot, pack, hpack0] using
      sixNodeSignedEndpointReturnedUpperRoot_origin
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder
  obtain ⟨_, hk1Origin⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hk10 : k1 0 = -(lam gamma + lam beta) := by
    simpa [k1, sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient,
      pack, hpack0] using hk1Origin
  have hden0 : denominator 0 ≠ 0 := by
    rw [show denominator 0 = lam beta - lam gamma by
      simp only [denominator, hrPlus0, hr0, hk10]
      ring]
    exact sub_ne_zero.mpr horder.ne'
  obtain ⟨denominatorInv, hdenInv⟩ :=
    exists_analytic_germ_inverse hdenA hden0
  have hdenG : analyticGermOfFun 0 denominator hdenA =
      rPlusG + rG + k1G := by
    apply Subtype.ext
    rfl
  have hinv : denominatorInv * (rPlusG + rG + k1G) = 1 := by
    rw [← hdenG]
    exact hdenInv
  have hk0Mem : k0PlusG - k0G ∈ I := by
    simpa [I, k0PlusG, k0G,
      sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm,
      sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficientGerm,
      sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficientGerm,
      k0Plus, k0] using hcoeff 0
  have hk1Mem : k1PlusG - k1G ∈ I := by
    simpa [I, k1PlusG, k1G,
      sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm,
      sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficientGerm,
      sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficientGerm,
      k1Plus, k1] using hcoeff 1
  have hroot : rPlusG - rG ∈ I :=
    rootIncrement_mem_ideal_of_quadraticCoefficientIncrements
      hrEq hrPlusEq hinv hk0Mem hk1Mem
  simpa [I, rPlusG, rG,
    sixNodeSignedEndpointUpperRawRootIncrementGerm,
    sixNodeSignedEndpointUpperRawReturnedRootGerm,
    sixNodeSignedEndpointUpperRawCurrentRootGerm,
    rPlus, r] using hroot

/-! ## Exact coefficient ordinary-square interface -/

/-- The lower intrinsic square follows from the coefficient statements
which ideal-membership criterion supplies: affine-normal return increments are second order and
recovered-quadratic increments are first order in the fixed ideal. -/
theorem sixNodeSignedEndpointLowerRawIncrementGerm_mem_intrinsic_sq_of_coefficientIncrements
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
    (hK : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    sixNodeSignedEndpointLowerRawIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hgb
              hbaseGamma hbaseBeta) ^ 2 := by
  rw [sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
    hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta horder]
  exact
    sixNodeSignedEndpointLowerRawIncrementGerm_mem_coefficient_sq_of_coefficients_root
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma hbaseBeta
        hU
        (sixNodeSignedEndpointLowerRawRootIncrementGerm_mem_factorNormalIdeal_of_quadraticCoefficients
          hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
            hbaseBeta horder hK)

/-- Reflected upper coefficient square interface. -/
theorem sixNodeSignedEndpointUpperRawIncrementGerm_mem_intrinsic_sq_of_coefficientIncrements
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
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hK : ∀ j : Fin 2,
      sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    sixNodeSignedEndpointUpperRawIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hgb
              hbaseGamma hbaseBeta) ^ 2 := by
  rw [sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
    hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta horder]
  exact
    sixNodeSignedEndpointUpperRawIncrementGerm_mem_coefficient_sq_of_coefficients_root
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma hbaseBeta
        hU
        (sixNodeSignedEndpointUpperRawRootIncrementGerm_mem_factorNormalIdeal_of_quadraticCoefficients
          hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
            hbaseBeta horder hK)

end

end ProofProject
