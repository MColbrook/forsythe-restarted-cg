module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNormalCrossing
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankOneDirectFace
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnActual

@[expose] public section


/-!
# Actual square/face data from the tied normal-crossing charts

This is the final analytic adapter for the proper quadratic-gcd branch.
The two chart arguments contain only the concrete ideal-membership criterion(b) geometry. All
smooth square division, horizontal-face cancellation, actual corner jets,
and direct colon division are performed here.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

variable {Pₗ Pᵤ : Type}
  [NormedAddCommGroup Pₗ] [NormedSpace ℝ Pₗ] [FiniteDimensional ℝ Pₗ]
  [NormedAddCommGroup Pᵤ] [NormedSpace ℝ Pᵤ] [FiniteDimensional ℝ Pᵤ]

/-- The lower and upper normal-crossing charts construct the exact
ordinary-square coefficients and their horizontal-face vanishings required
by `SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRankOneSquareFaceData`.

No coprimality or local-ring hypothesis occurs in this theorem. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRankOneSquareFaceData_of_normalCrossingCharts
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
    (lowerChart : HorizontalNormalCrossingChartData
      (P := Pₗ)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2) 0)
    (upperChart : HorizontalNormalCrossingChartData
      (P := Pᵤ)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2) 0) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRankOneSquareFaceData
      lam base gamma beta pivot) := by
  let Raw := (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let Face := sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
  let lowerZ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let lowerS := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let lowerF : Raw → ℝ := fun p ↦
    sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot p - lowerZ p
  let upperZ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let upperS := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  let upperF : Raw → ℝ := fun p ↦
    sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot p - upperZ p
  obtain ⟨hlowerF, hupperF⟩ :=
    analyticAt_sixNodeSignedEndpointRawReturnedNormalIncrements
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  obtain ⟨hlowerCorner, hupperCorner⟩ :=
    eventually_sixNodeSignedEndpointRawReturnedNormalIncrement_cornerJets
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext
  have hlowerCorner' : ∀ᶠ p : Raw in nhds 0,
      lowerZ p = 0 → lowerS p = 0 →
        lowerF p = 0 ∧ fderiv ℝ lowerF p = 0 := by
    filter_upwards [hlowerCorner] with p hp
    intro hz hs
    exact hp hs hz
  have hupperCorner' : ∀ᶠ p : Raw in nhds 0,
      upperZ p = 0 → upperS p = 0 →
        upperF p = 0 ∧ fderiv ℝ upperF p = 0 := by
    filter_upwards [hupperCorner] with p hp
    intro hz hs
    exact hp hs hz
  have hlowerReturnedFace :=
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_eq_zero_on_reducedFace
      (pivot := pivot) hlam hgb hbp horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hsum hfixed
  have hupperReturnedFace :=
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_eq_zero_on_reducedFace
      (pivot := pivot) hlam hgb hgp horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hsum hfixed
  have hfstT : Tendsto (fun p : Raw ↦ p.1) (nhds 0) (nhds 0) := by
    change Tendsto
      (fun p : ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) ↦
        p.1) (nhds 0) (nhds 0)
    have hc : ContinuousAt
        (fun p : ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) ↦
          p.1) 0 := by
      fun_prop
    change Tendsto
      (fun p : ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) ↦
        p.1) (nhds 0)
          (nhds ((0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ).1))
      at hc
    rw [show
      ((0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ).1) =
        (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) by rfl] at hc
    exact hc
  have hlowerFace : ∀ᶠ p : Raw in nhds 0,
      p.2 = 0 → lowerZ p = 0 → lowerF p = 0 := by
    have hpull := hfstT.eventually hlowerReturnedFace
    filter_upwards [hpull] with p hp
    intro hy hz
    have heq : p = (p.1, 0) := by
      apply Prod.ext
      · rfl
      · exact hy
    rw [heq] at hz ⊢
    have hr := hp hz
    dsimp only [lowerF]
    rw [hr, hz]
    ring
  have hupperFace : ∀ᶠ p : Raw in nhds 0,
      p.2 = 0 → upperZ p = 0 → upperF p = 0 := by
    have hpull := hfstT.eventually hupperReturnedFace
    filter_upwards [hpull] with p hp
    intro hx hz
    have heq : p = (p.1, 0) := by
      apply Prod.ext
      · rfl
      · exact hx
    rw [heq] at hz ⊢
    have hr := hp hz
    dsimp only [upperF]
    rw [hr, hz]
    ring
  obtain ⟨lowerQuad, lowerCross, lowerB,
      hlowerQuad, hlowerCross, hlowerB, hlowerSquare, hlowerBFace⟩ :=
    lowerChart.exists_pair_sq_decomposition_and_face
      (f := lowerF) hlowerF.contDiffAt
        (by simpa only [lowerZ, lowerS, lowerF] using hlowerCorner')
        (by simpa only [lowerZ, lowerF] using hlowerFace)
  obtain ⟨upperQuad, upperCross, upperB,
      hupperQuad, hupperCross, hupperB, hupperSquare, hupperBFace⟩ :=
    upperChart.exists_pair_sq_decomposition_and_face
      (f := upperF) hupperF.contDiffAt
        (by simpa only [upperZ, upperS, upperF] using hupperCorner')
        (by simpa only [upperZ, upperF] using hupperFace)
  let insert : Face → Raw := fun p ↦ (p, 0)
  have hinsert₀ : insert 0 = (0 : Raw) := by
    rfl
  have hinsertT : Tendsto insert (nhds 0) (nhds 0) := by
    have hc : ContinuousAt insert 0 := by
      dsimp only [insert]
      fun_prop
    rw [← hinsert₀]
    exact hc.tendsto
  have hlowerBFace' : ∀ᶠ p : Face in nhds 0,
      lowerZ (p, 0) = 0 → lowerB (p, 0) = 0 := by
    have hpull := hinsertT.eventually hlowerBFace
    filter_upwards [hpull] with p hp
    intro hz
    exact hp rfl hz
  have hupperBFace' : ∀ᶠ p : Face in nhds 0,
      upperZ (p, 0) = 0 → upperB (p, 0) = 0 := by
    have hpull := hinsertT.eventually hupperBFace
    filter_upwards [hpull] with p hp
    intro hz
    exact hp rfl hz
  refine ⟨{
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerB := lowerB
    lowerQuad_continuousAt := hlowerQuad.continuousAt
    lowerCross_continuousAt := hlowerCross.continuousAt
    lowerB_contDiffAt := hlowerB
    lower_intrinsicSquare := by
      simpa only [lowerF, lowerZ, lowerS] using hlowerSquare
    lowerB_zero_on_primaryFace := by
      simpa only [lowerZ] using hlowerBFace'
    upperQuad := upperQuad
    upperCross := upperCross
    upperB := upperB
    upperQuad_continuousAt := hupperQuad.continuousAt
    upperCross_continuousAt := hupperCross.continuousAt
    upperB_contDiffAt := hupperB
    upper_intrinsicSquare := by
      simpa only [upperF, upperZ, upperS] using hupperSquare
    upperB_zero_on_primaryFace := by
      simpa only [upperZ] using hupperBFace' }⟩

/-- Proper quadratic-gcd core data from the two concrete ideal-membership criterion(b)
normal-crossing charts. All remaining hypotheses are fixed-pair geometry
or the displayed charts; there is no commutative-algebra premise. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_quadraticGcd_normalCrossingCharts
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
    (hG : Polynomial.IsMonicOfDegree G 2)
    (hA : Polynomial.IsMonicOfDegree A 1)
    (hB : Polynomial.IsMonicOfDegree B 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (lowerChart : HorizontalNormalCrossingChartData
      (P := Pₗ)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2) 0)
    (upperChart : HorizontalNormalCrossingChartData
      (P := Pᵤ)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2) 0) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  obtain ⟨squareFace⟩ :=
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRankOneSquareFaceData_of_normalCrossingCharts
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed lowerChart upperChart
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_quadratic_gcd_squareFaceData
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed hG hA hB hPA hQB
          hcoprime squareFace

end

end ProofProject
