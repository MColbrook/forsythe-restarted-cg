module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnActual

@[expose] public section


/-!
# Constructor for the actual returned-normal pair

This module converts the three analytic-germ conclusions used in
the two-face return into all coefficient witnesses occurring in
`SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairData`, apart from the two exact
derivative identifications.

For each reflected endpoint the inputs are:

* `F - z` belongs to the ordinary analytic-germ square `(z,s)^2`;
* the returned normal `F` belongs to the horizontal face ideal
 `(y,z)`;
* multiplication by `s^2` cancels modulo `(y,z)`.

The first item produces the intrinsic-square coefficients. Subtracting
the terms containing `z` from the second item shows that `s^2 b` belongs
to `(y,z)`; the third item then produces the reduced-colon division
`b = y a + z c`. Thus the exact transverse derivative of `a` is the only
datum left to the final constructor.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 5000000

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## A proof-independent analytic square-germ interface -/

/-- Membership of the germ of `f` in the ordinary square `(z,s)^2` in the
real-analytic local ring.  Analyticity witnesses are bundled so that the
proposition does not depend on a caller's particular proof terms. -/
def AnalyticPairSquareMembershipAt
    (f z s : E → ℝ) (x : E) : Prop :=
  ∃ hf : AnalyticAt ℝ f x,
    ∃ hz : AnalyticAt ℝ z x,
      ∃ hs : AnalyticAt ℝ s x,
        analyticGermOfFun x f hf ∈
          Ideal.span ({analyticGermOfFun x z hz,
            analyticGermOfFun x s hs} :
              Set (RealAnalyticGermAt x)) ^ 2

/-- Analytic square-germ membership has the concrete three-coefficient
form used by the structure. -/
theorem AnalyticPairSquareMembershipAt.toAnalyticData
    {f z s : E → ℝ} {x : E}
    (hmem : AnalyticPairSquareMembershipAt f z s x) :
    ∃ quad cross b : E → ℝ,
      AnalyticAt ℝ quad x ∧ AnalyticAt ℝ cross x ∧
        AnalyticAt ℝ b x ∧
        ∀ᶠ p in nhds x,
          f p = z p ^ 2 * quad p + z p * s p * cross p +
            s p ^ 2 * b p := by
  rcases hmem with ⟨hf, hz, hs, hmem⟩
  obtain ⟨quadGerm, crossGerm, bGerm, hdecomp⟩ :=
    mem_span_pair_sq_iff.mp hmem
  rcases quadGerm.property with ⟨quad, hquadGerm, hquad⟩
  rcases crossGerm.property with ⟨cross, hcrossGerm, hcross⟩
  rcases bGerm.property with ⟨b, hbGerm, hb⟩
  refine ⟨quad, cross, b, hquad, hcross, hb, ?_⟩
  apply Filter.Germ.coe_eq.mp
  calc
    (f : Filter.Germ (nhds x) ℝ) =
        (analyticGermOfFun x f hf : RealAnalyticGermAt x) := rfl
    _ = (((analyticGermOfFun x z hz) ^ 2 * quadGerm +
          analyticGermOfFun x z hz * analyticGermOfFun x s hs *
            crossGerm +
          (analyticGermOfFun x s hs) ^ 2 * bGerm :
            RealAnalyticGermAt x) : Filter.Germ (nhds x) ℝ) :=
      congrArg Subtype.val hdecomp
    _ = (z : Filter.Germ (nhds x) ℝ) ^ 2 * quad +
          (z : Filter.Germ (nhds x) ℝ) * s * cross +
          (s : Filter.Germ (nhds x) ℝ) ^ 2 * b := by
      change (z : Filter.Germ (nhds x) ℝ) ^ 2 *
            (quadGerm : Filter.Germ (nhds x) ℝ) +
          (z : Filter.Germ (nhds x) ℝ) *
              (s : Filter.Germ (nhds x) ℝ) *
            (crossGerm : Filter.Germ (nhds x) ℝ) +
          (s : Filter.Germ (nhds x) ℝ) ^ 2 *
            (bGerm : Filter.Germ (nhds x) ℝ) = _
      rw [← hquadGerm, ← hcrossGerm, ← hbGerm]
    _ = (fun p ↦ z p ^ 2 * quad p + z p * s p * cross p +
          s p ^ 2 * b p : E → ℝ) := by
      rfl

/-! ## Every field except the exact transverse values -/

/-- The paired data with only the two exact derivative fields
omitted. All displayed coefficient identities and all regularity fields
are retained literally. -/
structure SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) where
  lowerQuad :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerCross :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerB :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerColonAmp :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerColonPrimary :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerQuad_continuousAt : ContinuousAt lowerQuad 0
  lowerCross_continuousAt : ContinuousAt lowerCross 0
  lowerColonAmp_contDiffAt : ContDiffAt ℝ 2 lowerColonAmp 0
  lowerColonPrimary_continuousAt : ContinuousAt lowerColonPrimary 0
  lower_intrinsicSquare : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot p -
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ^ 2 * lowerQuad p +
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p *
          sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p * lowerCross p +
        sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * lowerB p
  lower_reducedColon : ∀ᶠ p in nhds 0,
    lowerB p = p.2 * lowerColonAmp p +
      sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot p * lowerColonPrimary p
  upperQuad :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperCross :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperB :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperColonAmp :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperColonPrimary :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperQuad_continuousAt : ContinuousAt upperQuad 0
  upperCross_continuousAt : ContinuousAt upperCross 0
  upperColonAmp_contDiffAt : ContDiffAt ℝ 2 upperColonAmp 0
  upperColonPrimary_continuousAt : ContinuousAt upperColonPrimary 0
  upper_intrinsicSquare : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot p -
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ^ 2 * upperQuad p +
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p *
          sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p * upperCross p +
        sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * upperB p
  upper_reducedColon : ∀ᶠ p in nhds 0,
    upperB p = p.2 * upperColonAmp p +
      sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot p * upperColonPrimary p

/-- Add the two exact derivative identifications to the core data.
No other field of `SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairData` remains
to be supplied. -/
def SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData.toPairData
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
    SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairData
      lam base gamma beta pivot rho sigma where
  lowerQuad := d.lowerQuad
  lowerCross := d.lowerCross
  lowerB := d.lowerB
  lowerColonAmp := d.lowerColonAmp
  lowerColonPrimary := d.lowerColonPrimary
  lowerQuad_continuousAt := d.lowerQuad_continuousAt
  lowerCross_continuousAt := d.lowerCross_continuousAt
  lowerColonAmp_contDiffAt := d.lowerColonAmp_contDiffAt
  lowerColonPrimary_continuousAt := d.lowerColonPrimary_continuousAt
  lower_intrinsicSquare := d.lower_intrinsicSquare
  lower_reducedColon := d.lower_reducedColon
  lower_transverseBase := hlower
  upperQuad := d.upperQuad
  upperCross := d.upperCross
  upperB := d.upperB
  upperColonAmp := d.upperColonAmp
  upperColonPrimary := d.upperColonPrimary
  upperQuad_continuousAt := d.upperQuad_continuousAt
  upperCross_continuousAt := d.upperCross_continuousAt
  upperColonAmp_contDiffAt := d.upperColonAmp_contDiffAt
  upperColonPrimary_continuousAt := d.upperColonPrimary_continuousAt
  upper_intrinsicSquare := d.upper_intrinsicSquare
  upper_reducedColon := d.upper_reducedColon
  upper_transverseBase := hupper

/-! ## Construction from the actual-source germs -/

/-- The ordinary square, horizontal face, and reduced-colon conclusions
construct every coefficient witness for both actual returned normals.

This theorem is intentionally named `_of_analyticGerms`: it does not claim
that the three still-geometric germ hypotheses follow merely from
regularity of the fixed pair. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_analyticGerms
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
    (hlowerSquare : AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointLowerRawReturnedNormal
              lam base gamma beta pivot p -
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0)
    (hlowerFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot)
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hlowerColon : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hupperSquare : AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p -
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0)
    (hupperFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot)
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hupperColon : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let lowerF : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawReturnedNormal
      lam base gamma beta pivot
  let lowerZ : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
  let lowerS : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
  let upperF : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawReturnedNormal
      lam base gamma beta pivot
  let upperZ : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot
  let upperS : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot
  have hlowerZ : AnalyticAt ℝ lowerZ 0 := by
    exact analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hlowerS : AnalyticAt ℝ lowerS 0 := by
    exact analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hupperZ : AnalyticAt ℝ upperZ 0 := by
    exact analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hupperS : AnalyticAt ℝ upperS 0 := by
    exact analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  obtain ⟨lowerQuad, lowerCross, lowerB,
      hlowerQuad, hlowerCross, hlowerB, hlowerSquareData⟩ :=
    hlowerSquare.toAnalyticData
  obtain ⟨upperQuad, upperCross, upperB,
      hupperQuad, hupperCross, hupperB, hupperSquareData⟩ :=
    hupperSquare.toAnalyticData
  have hlowerFaceB : AnalyticPairIdealMembershipAt
      (lowerS ^ 2 * lowerB) (fun p : Raw ↦ p.2) lowerZ 0 := by
    rcases hlowerFace with
      ⟨faceAmp, facePrimary, hfaceAmp, hfacePrimary, hface⟩
    let correctedPrimary : Raw → ℝ := fun p ↦
      facePrimary p - 1 - lowerZ p * lowerQuad p -
        lowerS p * lowerCross p
    have hcorrected : AnalyticAt ℝ correctedPrimary 0 := by
      dsimp only [correctedPrimary]
      exact ((hfacePrimary.sub analyticAt_const).sub
        (hlowerZ.mul hlowerQuad)).sub (hlowerS.mul hlowerCross)
    refine ⟨faceAmp, correctedPrimary, hfaceAmp, hcorrected, ?_⟩
    filter_upwards [hface, hlowerSquareData] with p hpFace hpSquare
    change lowerF p = p.2 * faceAmp p + lowerZ p * facePrimary p
      at hpFace
    change lowerF p - lowerZ p =
      lowerZ p ^ 2 * lowerQuad p +
        lowerZ p * lowerS p * lowerCross p +
          lowerS p ^ 2 * lowerB p at hpSquare
    change lowerS p ^ 2 * lowerB p =
      p.2 * faceAmp p + lowerZ p * correctedPrimary p
    dsimp only [correctedPrimary]
    rw [hpFace] at hpSquare
    linarith
  have hupperFaceB : AnalyticPairIdealMembershipAt
      (upperS ^ 2 * upperB) (fun p : Raw ↦ p.2) upperZ 0 := by
    rcases hupperFace with
      ⟨faceAmp, facePrimary, hfaceAmp, hfacePrimary, hface⟩
    let correctedPrimary : Raw → ℝ := fun p ↦
      facePrimary p - 1 - upperZ p * upperQuad p -
        upperS p * upperCross p
    have hcorrected : AnalyticAt ℝ correctedPrimary 0 := by
      dsimp only [correctedPrimary]
      exact ((hfacePrimary.sub analyticAt_const).sub
        (hupperZ.mul hupperQuad)).sub (hupperS.mul hupperCross)
    refine ⟨faceAmp, correctedPrimary, hfaceAmp, hcorrected, ?_⟩
    filter_upwards [hface, hupperSquareData] with p hpFace hpSquare
    change upperF p = p.2 * faceAmp p + upperZ p * facePrimary p
      at hpFace
    change upperF p - upperZ p =
      upperZ p ^ 2 * upperQuad p +
        upperZ p * upperS p * upperCross p +
          upperS p ^ 2 * upperB p at hpSquare
    change upperS p ^ 2 * upperB p =
      p.2 * faceAmp p + upperZ p * correctedPrimary p
    dsimp only [correctedPrimary]
    rw [hpFace] at hpSquare
    linarith
  have hlowerBMem : AnalyticPairIdealMembershipAt
      lowerB (fun p : Raw ↦ p.2) lowerZ 0 :=
    hlowerColon lowerB hlowerB hlowerFaceB
  have hupperBMem : AnalyticPairIdealMembershipAt
      upperB (fun p : Raw ↦ p.2) upperZ 0 :=
    hupperColon upperB hupperB hupperFaceB
  rcases hlowerBMem with
    ⟨lowerColonAmp, lowerColonPrimary,
      hlowerColonAmp, hlowerColonPrimary, hlowerReduced⟩
  rcases hupperBMem with
    ⟨upperColonAmp, upperColonPrimary,
      hupperColonAmp, hupperColonPrimary, hupperReduced⟩
  refine ⟨{
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerB := lowerB
    lowerColonAmp := lowerColonAmp
    lowerColonPrimary := lowerColonPrimary
    lowerQuad_continuousAt := hlowerQuad.continuousAt
    lowerCross_continuousAt := hlowerCross.continuousAt
    lowerColonAmp_contDiffAt := hlowerColonAmp.contDiffAt
    lowerColonPrimary_continuousAt := hlowerColonPrimary.continuousAt
    lower_intrinsicSquare := by
      simpa only [lowerF, lowerZ, lowerS] using hlowerSquareData
    lower_reducedColon := by
      filter_upwards [hlowerReduced] with p hp
      simpa only [lowerZ, Pi.mul_apply, Pi.add_apply] using hp
    upperQuad := upperQuad
    upperCross := upperCross
    upperB := upperB
    upperColonAmp := upperColonAmp
    upperColonPrimary := upperColonPrimary
    upperQuad_continuousAt := hupperQuad.continuousAt
    upperCross_continuousAt := hupperCross.continuousAt
    upperColonAmp_contDiffAt := hupperColonAmp.contDiffAt
    upperColonPrimary_continuousAt := hupperColonPrimary.continuousAt
    upper_intrinsicSquare := by
      simpa only [upperF, upperZ, upperS] using hupperSquareData
    upper_reducedColon := by
      filter_upwards [hupperReduced] with p hp
      simpa only [upperZ, Pi.mul_apply, Pi.add_apply] using hp }⟩

end

end ProofProject
