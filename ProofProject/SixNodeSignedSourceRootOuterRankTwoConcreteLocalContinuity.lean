module

public import ProofProject.SixNodeSignedSourceRootOuterRankTwoLocalContinuity
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankTwoRegularSquare

@[expose] public section


/-!
# Concrete locally continuous root-outer colons on the rank-two stratum

This module composes the intrinsic-square and horizontal-face inputs with
the neighbourhood-continuous rank-two colon construction. The resulting
four coefficients are the lower and upper root-increment
coefficients, not an abstract quotient package.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 12000000

/-- A rank-two returned-normal square datum supplies both raw root
increment colons with coefficients continuous throughout a neighbourhood
of the collision source. -/
theorem
    exists_sixNodeSignedEndpointRootIncrement_raw_colons_locallyContinuous_of_rankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (rankTwo : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot) :
    ∃ lowerA lowerB upperA upperB :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt lowerA p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt lowerB p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt upperA p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt upperB p) ∧
      lowerA 0 = sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot 0 ∧
      upperA 0 = sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot 0 ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          lowerA p = sixNodeSignedEndpointLowerRawRecoveredPrimary
            lam base gamma beta pivot p) ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          upperA p = sixNodeSignedEndpointUpperRawRecoveredPrimary
            lam base gamma beta pivot p) ∧
      ∀ᶠ p in nhds 0,
        (sixNodeSignedEndpointLowerRootIncrement
              lam base gamma beta pivot
                (sixNodeSignedEndpointLowerRawColonPack p) =
            p.1.2 ^ 2 *
              (sixNodeSignedEndpointLowerRawPrimaryNormal
                    lam base gamma beta pivot p * lowerA p +
                p.2 ^ 2 *
                  sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * lowerB p)) ∧
          (sixNodeSignedEndpointUpperRootIncrement
              lam base gamma beta pivot
                (sixNodeSignedEndpointUpperRawColonPack p) =
            p.1.2 ^ 2 *
              (sixNodeSignedEndpointUpperRawPrimaryNormal
                    lam base gamma beta pivot p * upperA p +
                p.2 ^ 2 *
                  sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * upperB p)) := by
  have hlowerSquare :=
    exists_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_intrinsicSquare_of_rankTwo
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
          henergyNext hbaseSum hfixed rankTwo
  have hupperSquare :=
    exists_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_intrinsicSquare_of_rankTwo
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
          henergyNext hbaseSum hfixed rankTwo
  have hlowerFace :=
    eventually_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_eq_zero_on_primary_face_of_rankTwo
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hgp hbp hbaseGamma hbaseBeta hbaseSum horder rankTwo
  have hupperFace :=
    eventually_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_eq_zero_on_primary_face_of_rankTwo
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hgp hbp hbaseGamma hbaseBeta hbaseSum horder rankTwo
  have hlowerRecovered : ContDiffAt ℝ 4
      (sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot) 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.of_le (by norm_num)
  have hupperRecovered : ContDiffAt ℝ 4
      (sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot) 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.of_le (by norm_num)
  let oppositeSquare :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ :=
    fun p ↦ p.2 ^ 2
  let one :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ :=
    fun _ ↦ 1
  have hone : ContDiffAt ℝ 1 one 0 := by
    exact contDiffAt_const
  have hrecovery : ∀ᶠ p in nhds 0,
      p.2 ^ 2 = one p * oppositeSquare p := by
    filter_upwards [] with p
    simp [one, oppositeSquare]
  have hlowerEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointLowerRawRecoveredPrimary
          lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
      sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot := by
    filter_upwards [] with p
    simp only [sixNodeSignedEndpointLowerRawRecoveredPrimary,
      sixNodeSignedEndpointLowerRawRegularizedPrincipal,
      sixNodeSignedEndpointLowerRawRecoveryUnit,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [sixNodeSignedEndpointWeight_neg_upper]
  have hupperEven : (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointUpperRawRecoveredPrimary
          lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
      sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot := by
    filter_upwards [] with p
    simp only [sixNodeSignedEndpointUpperRawRecoveredPrimary,
      sixNodeSignedEndpointUpperRawRegularizedPrincipal,
      sixNodeSignedEndpointUpperRawRecoveryUnit,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [sixNodeSignedEndpointWeight_neg_lower]
  obtain ⟨lowerA, lowerB, hlowerA, hlowerB, hlowerAZero,
      hlowerFixed, hlowerLocal⟩ :=
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_locallyContinuous_of_rankTwo_intrinsicSquare
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hgp hbaseGamma hbaseBeta horder rankTwo
          hlowerRecovered hlowerEven hlowerSquare hlowerFace hone hrecovery
  obtain ⟨upperA, upperB, hupperA, hupperB, hupperAZero,
      hupperFixed, hupperLocal⟩ :=
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_locallyContinuous_of_rankTwo_intrinsicSquare
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbp hbaseGamma hbaseBeta horder rankTwo
          hupperRecovered hupperEven hupperSquare hupperFace hone hrecovery
  refine ⟨lowerA, lowerB, upperA, upperB, hlowerA, hlowerB,
    hupperA, hupperB, hlowerAZero, hupperAZero, hlowerFixed,
      hupperFixed, ?_⟩
  filter_upwards [hlowerLocal, hupperLocal] with p hlowerP hupperP
  simpa only [oppositeSquare] using And.intro hlowerP hupperP

/-- The same paired local colon conclusion follows directly from rank two
of the cubic-factorization normal map.  This is the common concrete input
for the coprime and linear-gcd two-face strata. -/
theorem
    exists_sixNodeSignedEndpointRootIncrement_raw_colons_locallyContinuous_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam base)))) = 2) :
    ∃ lowerA lowerB upperA upperB :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      (∀ᶠ p in nhds 0, ContinuousAt lowerA p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt lowerB p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt upperA p) ∧
      (∀ᶠ p in nhds 0, ContinuousAt upperB p) ∧
      lowerA 0 = sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot 0 ∧
      upperA 0 = sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot 0 ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          lowerA p = sixNodeSignedEndpointLowerRawRecoveredPrimary
            lam base gamma beta pivot p) ∧
      (∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          upperA p = sixNodeSignedEndpointUpperRawRecoveredPrimary
            lam base gamma beta pivot p) ∧
      ∀ᶠ p in nhds 0,
        (sixNodeSignedEndpointLowerRootIncrement
              lam base gamma beta pivot
                (sixNodeSignedEndpointLowerRawColonPack p) =
            p.1.2 ^ 2 *
              (sixNodeSignedEndpointLowerRawPrimaryNormal
                    lam base gamma beta pivot p * lowerA p +
                p.2 ^ 2 *
                  sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * lowerB p)) ∧
          (sixNodeSignedEndpointUpperRootIncrement
              lam base gamma beta pivot
                (sixNodeSignedEndpointUpperRawColonPack p) =
            p.1.2 ^ 2 *
              (sixNodeSignedEndpointUpperRawPrimaryNormal
                    lam base gamma beta pivot p * upperA p +
                p.2 ^ 2 *
                  sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * upperB p)) := by
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData_of_factorizationNormalRankTwo
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed horder hNrank
  exact
    exists_sixNodeSignedEndpointRootIncrement_raw_colons_locallyContinuous_of_rankTwo
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hbaseSum hfixed
          rankTwo

end

end ProofProject
