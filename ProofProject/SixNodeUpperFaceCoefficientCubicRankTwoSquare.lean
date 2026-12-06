module

public import ProofProject.SixNodeUpperFaceCoefficientCubicFaceJets
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankTwoRegularSquare
public import ProofProject.AnalyticFourNormalChart

@[expose] public section


/-!
# Rank-two construction of the upper cubic fixed-union square

On the rank-two factorisation stratum, the retained endpoint-normal map is
onto. Together with the two signed amplitude coordinates this makes the
four physical germs `(q,p,a,y)` independent. The analytic four-normal
chart can therefore be fed directly to the concrete four-face cubic jets.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 8000000

/-! ## The two normalized retained physical derivatives -/

theorem fderiv_sixNodeUpperFaceCoefficientPhysicalA_apply_retained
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
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    fderiv ℝ
        (sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot) 0
        (((v, 0), 0) : SixNodeUpperFaceCoefficientConcreteChart gamma beta) =
      -sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta v 0 := by
  have hraw := fderiv_sixNodeSignedEndpointRawNormals_apply_retained
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder v
  have heq : sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot =
      fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦
        -sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot x := by
    rfl
  rw [heq, fderiv_fun_neg]
  simp only [ContinuousLinearMap.neg_apply]
  exact congrArg Neg.neg hraw.1

theorem fderiv_sixNodeUpperFaceCoefficientPhysicalQ_apply_retained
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
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    fderiv ℝ
        (sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot) 0
        (((v, 0), 0) : SixNodeUpperFaceCoefficientConcreteChart gamma beta) =
      -sixNodeBoundaryRetainedNormalEvaluationMap
          lam base gamma beta v 1 / (lam beta - lam gamma) := by
  let E := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let opposite : E → ℝ :=
    sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
  let gap : E → ℝ := fun x ↦
    sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot x -
      sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot x
  let d : E := ((v, 0), 0)
  have hraw := fderiv_sixNodeSignedEndpointRawNormals_apply_retained
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta horder v
  have hopposite : DifferentiableAt ℝ opposite 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt
  have hgap : DifferentiableAt ℝ gap 0 := by
    let pack : E → SixNodeSignedEndpointWeightChartSpace gamma beta :=
      fun x ↦ (x.1.1, (x.1.2, x.2))
    have hpack : DifferentiableAt ℝ pack 0 := by
      dsimp only [pack]
      fun_prop
    have hpack0 : pack 0 =
        sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
    have hlowerAt : DifferentiableAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact (contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta)
          |>.differentiableAt (by simp)
    have hupperAt : DifferentiableAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact (contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta)
          |>.differentiableAt (by simp)
    have hcomp := (hupperAt.comp 0 hpack).sub (hlowerAt.comp 0 hpack)
    change DifferentiableAt ℝ (fun x : E ↦
      sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot (pack x) -
        sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot (pack x)) 0 at hcomp
    simpa only [gap, pack,
      sixNodeUpperFaceCoefficientCurrentUpperRoot,
      sixNodeUpperFaceCoefficientCurrentLowerRoot,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using hcomp
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hopposite0 : opposite 0 = 0 := by
    simpa only [opposite] using hnorm₀.2.1
  have hgap0 : gap 0 = lam beta - lam gamma := by
    dsimp only [gap]
    rw [sixNodeUpperFaceCoefficientCurrentUpperRoot,
      sixNodeUpperFaceCoefficientCurrentLowerRoot]
    change sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta) -
      sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta) = _
    rw [sixNodeSignedEndpointCurrentUpperRoot_origin
        hlam hdet henergy hgb hbaseGamma hbaseBeta horder,
      sixNodeSignedEndpointCurrentLowerRoot_origin
        hlam hdet henergy hgb hbaseGamma hbaseBeta horder]
  have hgapNe : gap 0 ≠ 0 := by
    rw [hgap0]
    exact sub_ne_zero.mpr horder.ne'
  have heq : sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot =
      fun x : E ↦ -opposite x / gap x := by
    funext x
    simp [opposite, gap, sixNodeUpperFaceCoefficientPhysicalQ,
      sixNodeUpperFaceCoefficientCurrentUpperRoot,
      sixNodeUpperFaceCoefficientCurrentLowerRoot,
      sixNodeUpperFaceCoefficientUpperRawPoint,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointLowerRawColonPack]
  rw [heq]
  have hquot := fderiv_fun_div_apply_of_eq_zero
    (f := fun x : E ↦ -opposite x) (g := gap) d
      hopposite.neg hgap (by simp [hopposite0]) hgapNe
  rw [hquot, fderiv_fun_neg]
  have hrawOpposite : fderiv ℝ opposite 0 d =
      sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta v 1 := by
    simpa only [opposite, d] using hraw.2.1
  simp only [ContinuousLinearMap.neg_apply]
  rw [hrawOpposite, hgap0]

/-! ## Onto physical four-normal derivative -/

theorem surjective_analyticFourNormalDerivative_sixNodeUpperFaceCoefficient_of_normalEvaluation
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
    (hsurj : Function.Surjective
      (sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta)) :
    Function.Surjective
      (analyticFourNormalDerivative
        (sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot)
        (fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦ x.1.2)
        (sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot)
        (fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦ x.2) 0) := by
  let q := sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot
  let a := sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot
  have hgapNe : lam beta - lam gamma ≠ 0 := sub_ne_zero.mpr horder.ne'
  apply analyticFourNormalDerivative_surjective_of_retained_pair
  intro qv av
  obtain ⟨v, hv⟩ := hsurj
    ![-av, -qv * (lam beta - lam gamma)]
  refine ⟨v, ?_, ?_⟩
  · rw [fderiv_sixNodeUpperFaceCoefficientPhysicalQ_apply_retained
        hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder v]
    have hv1 : sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta v 1 =
          -qv * (lam beta - lam gamma) := by
      simpa using congrFun hv 1
    rw [hv1]
    field_simp
  · rw [fderiv_sixNodeUpperFaceCoefficientPhysicalA_apply_retained
        hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder v]
    have hv0 : sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta v 0 = -av := by
      simpa using congrFun hv 0
    rw [hv0]
    ring

/-! ## The physical four-normal chart and the cubic square -/

/-- The two moving physical normals used by the upper chart are
analytic at a regular two-face fixed point. Keeping this fact outside the
four-face division theorem avoids rebuilding the same quotient argument at
each rank stratum. -/
theorem analyticAt_sixNodeUpperFaceCoefficientPhysicalNormals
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
    AnalyticAt ℝ
        (sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot) 0 ∧
      AnalyticAt ℝ
        (sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot) 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let rawPoint : Raw →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    sixNodeUpperFaceCoefficientUpperRawPoint
  let primary : Raw → ℝ := fun x ↦
    sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot (rawPoint x)
  let opposite : Raw → ℝ := fun x ↦
    sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot (rawPoint x)
  let gap : Raw → ℝ := fun x ↦
    sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot (rawPoint x)
  have hprimary : AnalyticAt ℝ primary 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) (rawPoint 0) := by
      rw [show rawPoint 0 = 0 by rfl]
      exact hout
    exact houtAt.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
  have hopposite : AnalyticAt ℝ opposite 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot) (rawPoint 0) := by
      rw [show rawPoint 0 = 0 by rfl]
      exact hout
    exact houtAt.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
  have hgap : AnalyticAt ℝ gap 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawCurrentGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawCurrentGap
          lam base gamma beta pivot) (rawPoint 0) := by
      rw [show rawPoint 0 = 0 by rfl]
      exact hout
    have hcomp := houtAt.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
    change AnalyticAt ℝ (fun x : Raw ↦
      sixNodeSignedEndpointUpperRawCurrentGap
        lam base gamma beta pivot (rawPoint x)) 0 at hcomp
    simpa only [gap] using hcomp
  have hgap0 : gap 0 ≠ 0 := by
    have hne : lam beta - lam gamma ≠ 0 :=
      sub_ne_zero.mpr horder.ne'
    change sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot (rawPoint 0) ≠ 0
    rw [show rawPoint 0 = 0 by rfl,
      sixNodeSignedEndpointUpperRawCurrentGap_origin
        hlam hdet henergy hgb hbaseGamma hbaseBeta horder]
    exact hne
  have hphysicalQ : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot) 0 := by
    have heq : sixNodeUpperFaceCoefficientPhysicalQ
        lam base gamma beta pivot = fun x : Raw ↦ -primary x / gap x := by
      funext x
      simp [primary, gap, rawPoint, sixNodeUpperFaceCoefficientPhysicalQ,
        sixNodeUpperFaceCoefficientCurrentUpperRoot,
        sixNodeUpperFaceCoefficientCurrentLowerRoot,
        sixNodeSignedEndpointUpperRawCurrentGap,
        sixNodeSignedEndpointUpperRawCurrentRoot,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]
    rw [heq]
    exact hprimary.neg.div hgap hgap0
  have hphysicalA : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot) 0 := by
    have heq : sixNodeUpperFaceCoefficientPhysicalA
        lam base gamma beta pivot = fun x : Raw ↦ -opposite x := by
      funext x
      simp [opposite, rawPoint, sixNodeUpperFaceCoefficientPhysicalA,
        sixNodeSignedEndpointUpperRawOppositeNormal,
        sixNodeSignedEndpointLowerRawPrimaryNormal,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]
    rw [heq]
    exact hopposite.neg
  exact ⟨hphysicalQ, hphysicalA⟩

/-- Surjectivity of the retained endpoint-normal evaluation produces an
analytic `(q,p,a,y)` chart. The four exact face jets of the returned
incoming cubic therefore put every cubic coefficient drift in the square
of the fixed-union ideal `(p*a,y*q)`. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientCubicCoefficientDrift_fixedUnion_of_normalEvaluationSurjective
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hsurj : Function.Surjective
      (sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta))
    (j : Fin 3) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ))
      (sixNodeUpperFaceCoefficientFixedLowerGenerator
        lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator
        lam base gamma beta pivot) 0 := by
  let E := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let q : E → ℝ :=
    sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot
  let p : E → ℝ := fun x ↦ x.1.2
  let a : E → ℝ :=
    sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot
  let yy : E → ℝ := fun x ↦ x.2
  have hqa := analyticAt_sixNodeUpperFaceCoefficientPhysicalNormals
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta horder
  have hq : AnalyticAt ℝ q 0 := by simpa only [q] using hqa.1
  have hp : AnalyticAt ℝ p 0 := by
    dsimp only [p]
    exact analyticAt_snd.comp analyticAt_fst
  have ha : AnalyticAt ℝ a 0 := by simpa only [a] using hqa.2
  have hyy : AnalyticAt ℝ yy 0 := by
    dsimp only [yy]
    exact analyticAt_snd
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hq₀ : q 0 = 0 := by
    change -sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot
          (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) /
        (sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot 0 -
          sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot 0) = 0
    rw [hnorm₀.2.2.1]
    simp
  have hp₀ : p 0 = 0 := by rfl
  have ha₀ : a 0 = 0 := by
    simp only [a, sixNodeUpperFaceCoefficientPhysicalA,
      sixNodeUpperFaceCoefficientLowerRawPoint]
    rw [hnorm₀.1]
    simp
  have hyy₀ : yy 0 = 0 := by rfl
  have hfour : Function.Surjective
      (analyticFourNormalDerivative q p a yy 0) := by
    simpa only [q, p, a, yy] using
      (surjective_analyticFourNormalDerivative_sixNodeUpperFaceCoefficient_of_normalEvaluation
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
          hbaseGamma hbaseBeta horder hsurj)
  obtain ⟨phi, psi, hphi, hphi0, hpsi, hpsi0, hright,
      hqcoord, hpcoord, hacoord, hycoord⟩ :=
    exists_analyticFourNormalChart hq hp ha hyy hq₀ hp₀ ha₀ hyy₀ hfour
  exact
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientCubicCoefficientDrift_fixedUnion_of_chart
      hlam hsum hdet henergy hdetNext henergyNext hfixed hgb hgp hbp
        hbaseGamma hbaseBeta horder hphi hphi0 hpsi hpsi0 hright
          (by simpa only [p] using hpcoord)
          (by simpa only [yy] using hycoord)
          (by simpa only [a] using hacoord)
          (by simpa only [q] using hqcoord) j

/-- Algebraic rank two of the factorisation normal is the rank-two hypothesis needed by the preceding cubic fixed-union square. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientCubicCoefficientDrift_fixedUnion_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hNrank : Module.finrank ℝ
      (LinearMap.range
        (sixNodeCubicFactorizationNormalMap
          (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam base)))) = 2)
    (j : Fin 3) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ))
      (sixNodeUpperFaceCoefficientFixedLowerGenerator
        lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator
        lam base gamma beta pivot) 0 := by
  have hcoeff : Function.Surjective
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta) :=
    sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_factorizationNormalRankTwo
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hNrank
  have heval : Function.Surjective
      (sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta) :=
    sixNodeBoundaryRetainedNormalEvaluationMap_surjective hlam hgb hcoeff
  exact
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientCubicCoefficientDrift_fixedUnion_of_normalEvaluationSurjective
      hlam hsum hdet henergy hdetNext henergyNext hfixed hgb hgp hbp
        hbaseGamma hbaseBeta horder heval j

end

end ProofProject
