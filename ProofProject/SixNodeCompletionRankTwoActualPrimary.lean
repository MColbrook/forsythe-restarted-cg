module

public import ProofProject.SixNodeCompletionRawRootColonNormalForm
public import ProofProject.SixNodeSignedSourceRootOuterRankTwoSquare
public import ProofProject.SixNodeSignedSourceRootOuterRankTwoDirectColon
public import ProofProject.SixNodeSignedSourceRootOuterFaceVanishing
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankTwoRegularSquare

@[expose] public section


/-!
# Actual-primary sampling on the rank-two two-face strata

The collision-safe rank-two square theorem already supplies the intrinsic
square for each root outer quotient. The horizontal-face theorem
and the direct colon promotion then give the root
increment equations. This module gives the missing sequence
composition, valid uniformly for both the coprime and linear-gcd strata.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

set_option maxHeartbeats 12000000

/-- Every two-face fixed pair whose cubic-factorization normal map has rank
two gives the shifted actual-primary normal form.  In particular, this
covers both coprime cubics and cubics with a simple common factor. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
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
              (threeStepWeightMap lam base)))) = 2)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      Tendsto (fun n ↦ uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) := by
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData_of_factorizationNormalRankTwo
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hbaseSum hfixed horder hNrank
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
  have hone : ContinuousAt one 0 := by
    exact continuousAt_const
  have hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = one p * oppositeSquare p := by
    filter_upwards [] with p
    simp [one, oppositeSquare]
  obtain ⟨lowerA, lowerB, hlowerACont, hlowerBCont, hlowerAZero,
      hlowerLocal⟩ :=
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_normalForm_of_rankTwo_intrinsicSquare
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hgp hbaseGamma hbaseBeta horder rankTwo
          hlowerRecovered hlowerSquare hlowerFace hone hrecovery
  obtain ⟨upperA, upperB, hupperACont, hupperBCont, hupperAZero,
      hupperLocal⟩ :=
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_normalForm_of_rankTwo_intrinsicSquare
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbp hbaseGamma hbaseBeta horder rankTwo
          hupperRecovered hupperSquare hupperFace hone hrecovery
  obtain ⟨lowerPrimary, upperPrimary, lowerTransverse, upperTransverse,
      hlowerTracking, hupperTracking,
      ⟨crossBound, hcrossBound, hcross⟩, hcolon⟩ :=
    data.exists_eventually_scalarColonEquations_with_actualPrimaryTendsto_of_rawColonNormalForms
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hbaseSum hfixed
          lowerA lowerB upperA upperB hlowerACont hlowerBCont
            (by simpa using hlowerAZero) hlowerLocal hupperACont
              hupperBCont (by simpa using hupperAZero) hupperLocal
                hwSum hwNonneg hw
  exact
    data.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_eventuallyScalarColonEquations
      hord lowerPrimary upperPrimary lowerTransverse upperTransverse
        hlowerTracking hupperTracking crossBound hcrossBound hcross hcolon

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
