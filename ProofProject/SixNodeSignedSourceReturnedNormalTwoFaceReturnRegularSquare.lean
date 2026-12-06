module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnDirectColon
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnCornerJet
public import ProofProject.SmoothPairSubmersionSquareDivision
public import ProofProject.PairSubmersionSquareCancellation

@[expose] public section


/-!
# Regular-stratum square and colon adapter

On a stratum where the two intrinsic moving normals are a rank-two
submersion already on the horizontal raw face, the smooth pair-square
division theorem constructs `C⁴` quadratic coefficients. The direct
scalar-submersion colon theorem then constructs the reduced colon.

The actual collision-safe corner first jet supplies the square-division
vanishing premise. Returned-face incidence and pair-submersion square
cancellation then force the particular opposite-square coefficient to
vanish on the horizontal primary-zero face. Thus the only extra datum
stored below is the rank-two differential pair. No claim is made here at
a rank-deficient collision stratum.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

abbrev SixNodeSignedEndpointTwoFaceReturnFaceSource (gamma beta : Fin 6) :=
  sixNodeSignedEndpointRetainedTangent gamma beta × ℝ

abbrev SixNodeSignedEndpointTwoFaceReturnRawSource (gamma beta : Fin 6) :=
  SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta × ℝ

/-- Rank-two normal data for both reflected raw orderings.  All transverse vectors lie in the
horizontal face; `(v,0)` denotes their inclusion into the full raw source.
-/
structure SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) where
  lowerSVector : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta
  lowerZVector : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta
  lower_SS :
    fderiv ℝ
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 (lowerSVector, 0) = 1
  lower_SZ :
    fderiv ℝ
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 (lowerZVector, 0) = 0
  lower_ZS :
    fderiv ℝ
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 (lowerSVector, 0) = 0
  lower_ZZ :
    fderiv ℝ
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 (lowerZVector, 0) = 1
  upperSVector : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta
  upperZVector : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta
  upper_SS :
    fderiv ℝ
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 (upperSVector, 0) = 1
  upper_SZ :
    fderiv ℝ
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 (upperZVector, 0) = 0
  upper_ZS :
    fderiv ℝ
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 (upperSVector, 0) = 0
  upper_ZZ :
    fderiv ℝ
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 (upperZVector, 0) = 1

/-- Restricting a differentiable scalar germ to the horizontal face does
not change its derivative on a horizontal vector. -/
theorem fderiv_horizontalFace_apply
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {x₀ v : E}
    (hf : DifferentiableAt ℝ f (x₀, 0)) :
    fderiv ℝ (fun x : E ↦ f (x, 0)) x₀ v =
      fderiv ℝ f (x₀, 0) (v, 0) := by
  let insert : E →L[ℝ] E × ℝ :=
    (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)
  have hinsert : HasFDerivAt (fun x : E ↦ (x, (0 : ℝ))) insert x₀ := by
    change HasFDerivAt (insert : E → E × ℝ) insert x₀
    exact insert.hasFDerivAt
  have hcomp := hf.hasFDerivAt.comp x₀ hinsert
  have hderiv :
      fderiv ℝ (fun x : E ↦ f (x, 0)) x₀ =
        (fderiv ℝ f (x₀, 0)).comp insert := by
    simpa only [Function.comp_def] using hcomp.fderiv
  rw [hderiv]
  rfl

/-- On a rank-two regular stratum, smooth ordinary-square division plus
the explicit face cancellation constructs every paired field except
the two transverse derivative values. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_regularSquareData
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
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairRegularSquareData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  let lowerF : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta → ℝ :=
    fun p ↦ sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot p -
      sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot p
  let lowerZ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let lowerS := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let upperF : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta → ℝ :=
    fun p ↦ sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot p -
      sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot p
  let upperZ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let upperS := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hlowerZ := analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hlowerS := analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hupperZ := analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hupperS := analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  obtain ⟨hlowerF, hupperF⟩ :=
    analyticAt_sixNodeSignedEndpointRawReturnedNormalIncrements
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  obtain ⟨hlowerCornerJet, hupperCornerJet⟩ :=
    eventually_sixNodeSignedEndpointRawReturnedNormalIncrement_cornerJets
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext
  obtain ⟨lowerQuad, lowerCross, lowerB,
      hlowerQuad, hlowerCross, hlowerB, hlowerSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 4) (normalS := lowerS) (normalZ := lowerZ) (f := lowerF)
      hlowerS.contDiffAt hlowerZ.contDiffAt
      (by simpa only [lowerS] using hnorm₀.2.1)
      (by simpa only [lowerZ] using hnorm₀.1)
      (by simpa only [lowerS] using d.lower_SS)
      (by simpa only [lowerS] using d.lower_SZ)
      (by simpa only [lowerZ] using d.lower_ZS)
      (by simpa only [lowerZ] using d.lower_ZZ)
      hlowerF.contDiffAt
      (by simpa only [lowerS, lowerZ, lowerF] using hlowerCornerJet)
  obtain ⟨upperQuad, upperCross, upperB,
      hupperQuad, hupperCross, hupperB, hupperSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
      (n := 4) (normalS := upperS) (normalZ := upperZ) (f := upperF)
      hupperS.contDiffAt hupperZ.contDiffAt
      (by simpa only [upperS] using hnorm₀.2.2.2)
      (by simpa only [upperZ] using hnorm₀.2.2.1)
      (by simpa only [upperS] using d.upper_SS)
      (by simpa only [upperS] using d.upper_SZ)
      (by simpa only [upperZ] using d.upper_ZS)
      (by simpa only [upperZ] using d.upper_ZZ)
      hupperF.contDiffAt
      (by simpa only [upperS, upperZ, upperF] using hupperCornerJet)
  have hrawZero :
      (((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) :
          SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) = 0 := by
    simp
  let face : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta →
      SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta := fun p ↦ (p, 0)
  have hfaceAnalytic : AnalyticAt ℝ face 0 := by
    dsimp only [face]
    exact analyticAt_id.prod analyticAt_const
  have hfaceT : Tendsto face (nhds 0) (nhds 0) := by
    have ht := hfaceAnalytic.continuousAt.tendsto
    simpa only [face, hrawZero] using ht
  have hlowerSFace : AnalyticAt ℝ (fun p ↦ lowerS (p, 0)) 0 := by
    have hout : AnalyticAt ℝ lowerS
        ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) := by
      rw [hrawZero]
      exact hlowerS
    have hcomp := AnalyticAt.comp (g := lowerS) (f := face)
      hout hfaceAnalytic
    simpa only [Function.comp_def, face] using hcomp
  have hlowerZFace : AnalyticAt ℝ (fun p ↦ lowerZ (p, 0)) 0 := by
    have hout : AnalyticAt ℝ lowerZ
        ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) := by
      rw [hrawZero]
      exact hlowerZ
    have hcomp := AnalyticAt.comp (g := lowerZ) (f := face)
      hout hfaceAnalytic
    simpa only [Function.comp_def, face] using hcomp
  have hupperSFace : AnalyticAt ℝ (fun p ↦ upperS (p, 0)) 0 := by
    have hout : AnalyticAt ℝ upperS
        ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) := by
      rw [hrawZero]
      exact hupperS
    have hcomp := AnalyticAt.comp (g := upperS) (f := face)
      hout hfaceAnalytic
    simpa only [Function.comp_def, face] using hcomp
  have hupperZFace : AnalyticAt ℝ (fun p ↦ upperZ (p, 0)) 0 := by
    have hout : AnalyticAt ℝ upperZ
        ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) := by
      rw [hrawZero]
      exact hupperZ
    have hcomp := AnalyticAt.comp (g := upperZ) (f := face)
      hout hfaceAnalytic
    simpa only [Function.comp_def, face] using hcomp
  have hlowerBFace : ContDiffAt ℝ 0 (fun p ↦ lowerB (p, 0)) 0 := by
    have hout : ContDiffAt ℝ 0 lowerB
        ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) := by
      rw [hrawZero]
      exact hlowerB.of_le (by norm_num)
    have hcomp := ContDiffAt.comp (g := lowerB) (f := face) 0
      hout hfaceAnalytic.contDiffAt
    simpa only [Function.comp_def, face] using hcomp
  have hupperBFace : ContDiffAt ℝ 0 (fun p ↦ upperB (p, 0)) 0 := by
    have hout : ContDiffAt ℝ 0 upperB
        ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) := by
      rw [hrawZero]
      exact hupperB.of_le (by norm_num)
    have hcomp := ContDiffAt.comp (g := upperB) (f := face) 0
      hout hfaceAnalytic.contDiffAt
    simpa only [Function.comp_def, face] using hcomp
  have hlowerSSFace :
      fderiv ℝ (fun p ↦ lowerS (p, 0)) 0 d.lowerSVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [lowerS] using d.lower_SS
    · rw [hrawZero]
      exact hlowerS.differentiableAt
  have hlowerSZFace :
      fderiv ℝ (fun p ↦ lowerS (p, 0)) 0 d.lowerZVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [lowerS] using d.lower_SZ
    · rw [hrawZero]
      exact hlowerS.differentiableAt
  have hlowerZSFace :
      fderiv ℝ (fun p ↦ lowerZ (p, 0)) 0 d.lowerSVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [lowerZ] using d.lower_ZS
    · rw [hrawZero]
      exact hlowerZ.differentiableAt
  have hlowerFaceDeriv :
      fderiv ℝ
        (fun p : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta ↦
          lowerZ (p, 0)) 0 d.lowerZVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [lowerZ] using d.lower_ZZ
    · rw [hrawZero]
      exact hlowerZ.differentiableAt
  have hupperSSFace :
      fderiv ℝ (fun p ↦ upperS (p, 0)) 0 d.upperSVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [upperS] using d.upper_SS
    · rw [hrawZero]
      exact hupperS.differentiableAt
  have hupperSZFace :
      fderiv ℝ (fun p ↦ upperS (p, 0)) 0 d.upperZVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [upperS] using d.upper_SZ
    · rw [hrawZero]
      exact hupperS.differentiableAt
  have hupperZSFace :
      fderiv ℝ (fun p ↦ upperZ (p, 0)) 0 d.upperSVector = 0 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [upperZ] using d.upper_ZS
    · rw [hrawZero]
      exact hupperZ.differentiableAt
  have hupperFaceDeriv :
      fderiv ℝ
        (fun p : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta ↦
          upperZ (p, 0)) 0 d.upperZVector = 1 := by
    rw [fderiv_horizontalFace_apply]
    · rw [hrawZero]
      simpa only [upperZ] using d.upper_ZZ
    · rw [hrawZero]
      exact hupperZ.differentiableAt
  have hlowerReturnedFace :=
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_eq_zero_on_reducedFace
      (pivot := pivot) hlam hgb hbp horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hsum hfixed
  have hupperReturnedFace :=
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_eq_zero_on_reducedFace
      (pivot := pivot) hlam hgb hgp horder hbaseGamma hbaseBeta hdet
        henergy hdetNext henergyNext hsum hfixed
  have hlowerSquareFace := hfaceT.eventually hlowerSquare
  have hupperSquareFace := hfaceT.eventually hupperSquare
  have hlowerProductZero : ∀ᶠ p in nhds 0,
      lowerZ (p, 0) = 0 → lowerS (p, 0) ^ 2 * lowerB (p, 0) = 0 := by
    filter_upwards [hlowerSquareFace, hlowerReturnedFace] with p hsq hret
    intro hz
    have hr := hret (by simpa only [lowerZ] using hz)
    have hsq' := hsq.symm
    simpa [face, lowerF, lowerZ, lowerS, hz, hr] using hsq'
  have hupperProductZero : ∀ᶠ p in nhds 0,
      upperZ (p, 0) = 0 → upperS (p, 0) ^ 2 * upperB (p, 0) = 0 := by
    filter_upwards [hupperSquareFace, hupperReturnedFace] with p hsq hret
    intro hz
    have hr := hret (by simpa only [upperZ] using hz)
    have hsq' := hsq.symm
    simpa [face, upperF, upperZ, upperS, hz, hr] using hsq'
  have hlowerBzero :=
    eventually_eq_zero_on_normalZ_face_of_normalS_sq_mul_eq_zero
      hlowerSFace.contDiffAt hlowerZFace.contDiffAt
      (by rw [show ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) =
          (0 : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) by simp]
          simpa only [lowerS] using hnorm₀.2.1)
      (by rw [show ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) =
          (0 : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) by simp]
          simpa only [lowerZ] using hnorm₀.1)
      hlowerSSFace hlowerSZFace hlowerZSFace hlowerFaceDeriv
      hlowerBFace hlowerProductZero
  have hupperBzero :=
    eventually_eq_zero_on_normalZ_face_of_normalS_sq_mul_eq_zero
      hupperSFace.contDiffAt hupperZFace.contDiffAt
      (by rw [show ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) =
          (0 : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) by simp]
          simpa only [upperS] using hnorm₀.2.2.2)
      (by rw [show ((0 : SixNodeSignedEndpointTwoFaceReturnFaceSource gamma beta), 0) =
          (0 : SixNodeSignedEndpointTwoFaceReturnRawSource gamma beta) by simp]
          simpa only [upperZ] using hnorm₀.2.2.1)
      hupperSSFace hupperSZFace hupperZSFace hupperFaceDeriv
      hupperBFace hupperProductZero
  apply
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_directFaceData
      hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
  exact {
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerB := lowerB
    lowerQuad_continuousAt := hlowerQuad.continuousAt
    lowerCross_continuousAt := hlowerCross.continuousAt
    lowerB_contDiffAt := hlowerB
    lower_intrinsicSquare := by
      simpa only [lowerF, lowerZ, lowerS] using hlowerSquare
    lowerPrimaryFace_fderiv_ne := by
      intro hzero
      have hz := congrArg (fun L ↦ L d.lowerZVector) hzero
      rw [hlowerFaceDeriv] at hz
      simpa using hz
    lowerB_zero_on_primaryFace := by
      simpa only [lowerZ] using hlowerBzero
    upperQuad := upperQuad
    upperCross := upperCross
    upperB := upperB
    upperQuad_continuousAt := hupperQuad.continuousAt
    upperCross_continuousAt := hupperCross.continuousAt
    upperB_contDiffAt := hupperB
    upper_intrinsicSquare := by
      simpa only [upperF, upperZ, upperS] using hupperSquare
    upperPrimaryFace_fderiv_ne := by
      intro hzero
      have hz := congrArg (fun L ↦ L d.upperZVector) hzero
      rw [hupperFaceDeriv] at hz
      simpa using hz
    upperB_zero_on_primaryFace := by
      simpa only [upperZ] using hupperBzero }

end

end ProofProject
