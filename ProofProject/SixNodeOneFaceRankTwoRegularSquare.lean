module

public import ProofProject.SixNodeOneFaceNormalRank
public import ProofProject.SixNodeOneFaceRegularSquare
public import ProofProject.SixNodeSignedSourceRootOuterPositiveJet

@[expose] public section


/-!
# Rank-two one-face moving normals

This file connects the algebraic normal-rank calculation to the analytic
pair-submersion hypothesis used by the one-face square-division theorem.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

/-- On the zero section of the one-face chart, the derivatives of the two
current moving normals are evaluation of the affine-normal derivative at the
two recovered roots. -/
theorem fderiv_sixNodeOneFaceCurrentMovingNormals_apply
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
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
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (v : sixNodeOneFaceRetainedTangent alpha) :
    (fderiv ℝ
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha)) (v, 0) =
          sixNodeOneFaceFactorNormalEvaluationTangentMap
            lam base alpha rho sigma v 0 ∧
      (fderiv ℝ
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha)) (v, 0) =
          sixNodeOneFaceFactorNormalEvaluationTangentMap
            lam base alpha rho sigma v 1 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  let lower := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let upper := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  have hreg0 : (finiteMomentGram 3 lam base).det ≠ 0 ∧
      threeStepWeightEnergy lam base ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0 :=
    ⟨hdet, henergy, hdetNext, henergyNext⟩
  have hreg := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hW : ContDiffAt ℝ 1 W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt.of_le
      (by norm_num)
  have hW0 : W origin = base := by simp [W, origin]
  obtain ⟨hlower, hupper⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  have hlower0 : lower origin = rho := by
    simpa only [lower, origin] using
      (sixNodeOneFace_currentRoots_origin_eq
        (alpha := alpha) (pivot := pivot) hK hrs).1
  have hupper0 : upper origin = sigma := by
    simpa only [upper, origin] using
      (sixNodeOneFace_currentRoots_origin_eq
        (alpha := alpha) (pivot := pivot) hK hrs).2
  have hUzero : sixNodeExplicitFactorNormal lam base = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed).2.2
  have hWderiv : (fderiv ℝ W origin) (v, 0) = v.1 := by
    have h := congrArg (fun L ↦ L (v, 0))
      (hasFDerivAt_sixNodeOneFaceWeight_origin base alpha pivot).fderiv
    simpa only [W, origin, sixNodeOneFaceWeightFDeriv_apply] using h
  have hlowerC1 : ContDiffAt ℝ 1 lower origin :=
    hlower.contDiffAt
  have hupperC1 : ContDiffAt ℝ 1 upper origin :=
    hupper.contDiffAt
  have hlowerMove :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (w := base) (W := W) (r := lower) (p := origin) (v := (v, 0))
      (rho := rho) hlam hW hlowerC1
        hW0 hlower0 hUzero hreg0 hreg
  have hupperMove :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (w := base) (W := W) (r := upper) (p := origin) (v := (v, 0))
      (rho := sigma) hlam hW hupperC1
        hW0 hupper0 hUzero hreg0 hreg
  constructor
  · change (fderiv ℝ
        (fun p ↦ (sixNodeExplicitFactorNormal lam (W p)).eval (lower p))
        origin) (v, 0) = _
    rw [hlowerMove, hWderiv]
    simp [sixNodeAffinePolynomialDirectionalVariation,
      sixNodeOneFaceFactorNormalEvaluationTangentMap,
      sixNodeOneFaceFactorNormalCoefficientTangentMap]
  · change (fderiv ℝ
        (fun p ↦ (sixNodeExplicitFactorNormal lam (W p)).eval (upper p))
        origin) (v, 0) = _
    rw [hupperMove, hWderiv]
    simp [sixNodeAffinePolynomialDirectionalVariation,
      sixNodeOneFaceFactorNormalEvaluationTangentMap,
      sixNodeOneFaceFactorNormalCoefficientTangentMap]

/-- Surjectivity of the affine-normal evaluation map supplies normalized
horizontal vectors for the pair-submersion package. -/
theorem nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_surjective
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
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
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hsurj : Function.Surjective
      (sixNodeOneFaceFactorNormalEvaluationTangentMap
        lam base alpha rho sigma)) :
    Nonempty (SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) := by
  obtain ⟨lowerVector, hlower⟩ := hsurj ![1, 0]
  obtain ⟨upperVector, hupper⟩ := hsurj ![0, 1]
  have hlowerDeriv := fderiv_sixNodeOneFaceCurrentMovingNormals_apply
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs lowerVector
  have hupperDeriv := fderiv_sixNodeOneFaceCurrentMovingNormals_apply
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs upperVector
  refine ⟨{
    upperVector := upperVector
    lowerVector := lowerVector
    upper_upper := ?_
    upper_lower := ?_
    lower_upper := ?_
    lower_lower := ?_ }⟩
  · rw [hupperDeriv.2, hupper]
    rfl
  · rw [hlowerDeriv.2, hlower]
    rfl
  · rw [hupperDeriv.1, hupper]
    rfl
  · rw [hlowerDeriv.1, hlower]
    rfl

/-- A rank-two affine-normal coefficient map gives the complete one-face
pair-square expansion. -/
theorem nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_surjective
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hsurj : Function.Surjective
      (sixNodeOneFaceFactorNormalCoefficientTangentMap
        lam base alpha)) :
    Nonempty (SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot) := by
  have hEvalSurj : Function.Surjective
      (sixNodeOneFaceFactorNormalEvaluationTangentMap
        lam base alpha rho sigma) :=
    sixNodeOneFaceFactorNormalEvaluationTangentMap_surjective
      hrs.ne hsurj
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_surjective
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK hrs hEvalSurj
  exact nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_pairSubmersion
    hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs rankTwo

/-- Coprime fixed-sheet specialization of the one-face pair square. -/
theorem nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_coprime
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    Nonempty (SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot) := by
  apply nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_surjective
    hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs
  exact sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_coprime
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed hcoprime

/-- Simple-common-factor specialization of the one-face pair square. -/
theorem nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_linearGcd
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ} {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hG : Polynomial.IsMonicOfDegree G 1)
    (hA : Polynomial.IsMonicOfDegree A 2)
    (hB : Polynomial.IsMonicOfDegree B 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Nonempty (SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot) := by
  apply nonempty_sixNodeOneFaceReturnedNormalPairSquareData_of_surjective
    hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs
  exact sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_linearGcd
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
      hG hA hB hPA hQB hcoprime

end

end ProofProject
