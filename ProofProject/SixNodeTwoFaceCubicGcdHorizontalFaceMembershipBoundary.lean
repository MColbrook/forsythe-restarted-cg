module

public import ProofProject.AnalyticPairIdealChartTransport
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnActual
public import ProofProject.SixNodeTwoFaceCubicGcdColonActual

@[expose] public section


/-!
# Exact boundary for the cubic-gcd horizontal-face memberships

The elementary analytic Hadamard lemma divides by the horizontal
coordinate. At a two-face cubic-gcd point, however, the remaining current
normal has zero first derivative: in the four-line chart it is an analytic
linear combination of `(b-c-d)*b` and `c*d`. Consequently it cannot be
straightened to a coordinate by the inverse-function theorem.

This module treats the one singular-hypersurface division statement still
needed after horizontal Hadamard division. Under that statement, the actual
deleted-face incidences and the existing analytic four-line charts construct
both raw `AnalyticPairIdealMembershipAt` conclusions.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 9000000

/-- The precise singular real-analytic division input left on a standardized
four-line horizontal face.

The nonzero row condition is what the actual current-normal coefficient
determinant supplies.  Proving this law requires the reduced-hypersurface
argument at the singular origin; coordinate Hadamard division alone does not
prove it because the displayed generator has zero first derivative there. -/
def AnalyticFourLineHorizontalReducedFaceDivisionLaw : Prop :=
  ∀ (f z a b : AnalyticFourLineHorizontalSource (P := ℝ) → ℝ),
    AnalyticAt ℝ f 0 →
    AnalyticAt ℝ z 0 →
    AnalyticAt ℝ a 0 →
    AnalyticAt ℝ b 0 →
    (∀ᶠ x in nhds 0,
      z x = a x * analyticFourLinePrimaryGenerator x +
        b x * analyticFourLineOppositeGenerator x) →
    (a 0 ≠ 0 ∨ b 0 ≠ 0) →
    (∀ᶠ x in nhds 0,
      analyticFourLineHorizontalCoordinate x = 0 → z x = 0 → f x = 0) →
    AnalyticPairIdealMembershipAt
      f analyticFourLineHorizontalCoordinate z 0

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- Once the singular four-line face-division law is supplied, the two
actual deleted-face incidences transport to exactly the lower and upper raw
face memberships consumed by the square/colon assembly. -/
theorem
    analyticPairIdealMembershipAt_rawReturnedNormals_of_fourLineReducedFaceDivision
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (horder : lam gamma < lam beta) :
    AnalyticPairIdealMembershipAt
        (sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot)
        (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) 0 ∧
      AnalyticPairIdealMembershipAt
        (sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot)
        (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) 0 := by
  obtain ⟨coeff, hcoeff⟩ :=
    d.nonempty_analyticTwoFaceFourLineCurrentNormalCoefficientData_determinant_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  constructor
  · let e := sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv
    let chart := d.twoFaceLowerRawHorizontalFourLineChart
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    let inv := d.twoFaceLowerRawHorizontalFourLineChartInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed
    let fRaw := sixNodeSignedEndpointLowerRawReturnedNormal
      lam base gamma beta pivot
    let zRaw := sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
    let f := fRaw ∘ chart
    let z := zRaw ∘ chart
    let a := coeff.data.lowerPrimary ∘ e.symm
    let b := coeff.data.lowerOpposite ∘ e.symm
    have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
          (nhds (e.symm 0)))
    have hchartA : AnalyticAt ℝ chart 0 := by
      have houter := d.twoFaceLowerRawFourLineChart_analyticAt
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
          hfixed
      have houter' : AnalyticAt ℝ
          (d.twoFaceLowerRawFourLineChart
            hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed) (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using houter
      simpa only [chart, twoFaceLowerRawHorizontalFourLineChart] using
        houter'.comp (e.symm.analyticAt 0)
    have hchart0 : chart 0 = 0 := by
      simp [chart, twoFaceLowerRawHorizontalFourLineChart]
    have hf : AnalyticAt ℝ f 0 := by
      have hraw := analyticAt_sixNodeSignedEndpointLowerRawReturnedNormal
        (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
          hfixed hgb hbaseGamma hbaseBeta
      have hraw' : AnalyticAt ℝ fRaw (chart 0) := by
        rw [hchart0]
        exact hraw
      exact hraw'.comp hchartA
    have ha : AnalyticAt ℝ a 0 := by
      have hout : AnalyticAt ℝ coeff.data.lowerPrimary (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using
          coeff.lowerPrimary_analyticAt
      exact hout.comp (e.symm.analyticAt 0)
    have hb : AnalyticAt ℝ b 0 := by
      have hout : AnalyticAt ℝ coeff.data.lowerOpposite (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using
          coeff.lowerOpposite_analyticAt
      exact hout.comp (e.symm.analyticAt 0)
    have hzEq : ∀ᶠ x in nhds 0,
        z x = a x * analyticFourLinePrimaryGenerator x +
          b x * analyticFourLineOppositeGenerator x := by
      have hcoeffEq := heT.eventually coeff.data.lower_eq
      filter_upwards [hcoeffEq] with x hx
      change zRaw (chart x) = _
      change d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
          hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hfixed (e.symm x) = _
      rw [hx, lowerHorizontalLinearEquiv_symm_primaryGenerator,
        lowerHorizontalLinearEquiv_symm_oppositeGenerator]
      dsimp only [a, b, Function.comp_apply]
      ring
    have hzEqSymm :
        (fun x ↦ a x * analyticFourLinePrimaryGenerator x +
          b x * analyticFourLineOppositeGenerator x) =ᶠ[nhds 0] z := by
      filter_upwards [hzEq] with x hx
      exact hx.symm
    have hz : AnalyticAt ℝ z 0 :=
      ((ha.mul analyticAt_analyticFourLinePrimaryGenerator).add
        (hb.mul analyticAt_analyticFourLineOppositeGenerator)).congr
          hzEqSymm
    have hrow : a 0 ≠ 0 ∨ b 0 ≠ 0 := by
      by_contra h
      simp only [not_or, not_ne_iff] at h
      have ha0 : coeff.data.lowerPrimary 0 = 0 := by
        simpa only [a, Function.comp_apply,
          ContinuousLinearEquiv.map_zero] using h.1
      have hb0 : coeff.data.lowerOpposite 0 = 0 := by
        simpa only [b, Function.comp_apply,
          ContinuousLinearEquiv.map_zero] using h.2
      apply hcoeff
      change coeff.data.lowerPrimary 0 * coeff.data.upperOpposite 0 -
        coeff.data.lowerOpposite 0 * coeff.data.upperPrimary 0 = 0
      rw [ha0, hb0]
      ring
    have hamp := heT.eventually
      (d.eventually_twoFaceFourLineChart_amplitudes
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
          hfixed)
    have hyEq : ∀ᶠ x in nhds 0,
        (chart x).2 = analyticFourLineHorizontalCoordinate x := by
      filter_upwards [hamp] with x hx
      have hx' := congrArg Prod.snd hx
      have hcoord : (e.symm x).1.1.1 1 = x.1.1.1.2 := by rfl
      rw [hcoord] at hx'
      simpa only [chart, twoFaceLowerRawHorizontalFourLineChart,
        Function.comp_apply, twoFaceLowerRawFourLineChart,
        sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply, e,
        sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv,
        analyticFourLineHorizontalCoordinate] using hx'
    have hchartT : Tendsto chart (nhds 0) (nhds 0) := by
      simpa only [hchart0] using hchartA.continuousAt.tendsto
    have hfstT : Tendsto (fun x ↦ (chart x).1) (nhds 0) (nhds 0) := by
      have hfst : ContinuousAt
          (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.1) 0 := by
        fun_prop
      exact hfst.tendsto.comp hchartT
    have hrawFace :=
      eventually_sixNodeSignedEndpointLowerRawReturnedNormal_eq_zero_on_reducedFace
        (pivot := pivot) hord.injective hgb hbp horder hbaseGamma hbaseBeta
          hdet henergy hdetNext henergyNext hsum hfixed
    have hfacePull := hfstT.eventually hrawFace
    have hface : ∀ᶠ x in nhds 0,
        analyticFourLineHorizontalCoordinate x = 0 →
          z x = 0 → f x = 0 := by
      filter_upwards [hyEq, hfacePull] with x hy hp
      intro hxHorizontal hxZ
      have hchartY : (chart x).2 = 0 := hy.trans hxHorizontal
      have hchartEq : chart x = ((chart x).1, 0) := by
        apply Prod.ext
        · rfl
        · exact hchartY
      change fRaw (chart x) = 0
      rw [hchartEq]
      apply hp
      change zRaw ((chart x).1, 0) = 0
      change zRaw (chart x) = 0 at hxZ
      rw [← hchartEq]
      exact hxZ
    have hsource := hdivision f z a b hf hz ha hb hzEq hrow hface
    have hsource' : AnalyticPairIdealMembershipAt
        (fRaw ∘ chart)
        ((fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2) ∘ chart)
        (zRaw ∘ chart) 0 := by
      apply hsource.congr_eventuallyEq
      · exact Filter.Eventually.of_forall fun _ ↦ rfl
      · exact hyEq
      · exact Filter.Eventually.of_forall fun _ ↦ rfl
    have hinvA : AnalyticAt ℝ inv 0 := by
      have hinner := d.twoFaceLowerRawFourLineChartInverse_analyticAt
        hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed
      have houter : AnalyticAt ℝ e
          (d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
            hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed 0) := e.analyticAt _
      simpa only [inv, twoFaceLowerRawHorizontalFourLineChartInverse] using
        houter.comp hinner
    have hinv0 : inv 0 = 0 := by
      simp [inv, twoFaceLowerRawHorizontalFourLineChartInverse]
    have hright : ∀ᶠ p in nhds 0, chart (inv p) = p := by
      have hraw := d.eventually_twoFaceLowerRawFourLineChart_rightInverse
        hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed
      filter_upwards [hraw] with p hp
      simpa only [chart, inv, twoFaceLowerRawHorizontalFourLineChart,
        twoFaceLowerRawHorizontalFourLineChartInverse, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply] using hp
    exact hsource'.of_analyticLocalRightInverse hinvA hinv0 hright

  · let e := sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv
    let chart := d.twoFaceUpperRawHorizontalFourLineChart
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    let inv := d.twoFaceUpperRawHorizontalFourLineChartInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed
    let fRaw := sixNodeSignedEndpointUpperRawReturnedNormal
      lam base gamma beta pivot
    let zRaw := sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot
    let f := fRaw ∘ chart
    let z := zRaw ∘ chart
    let a := coeff.data.upperPrimary ∘ e.symm
    let b := coeff.data.upperOpposite ∘ e.symm
    have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
          (nhds (e.symm 0)))
    have hchartA : AnalyticAt ℝ chart 0 := by
      have hraw := d.twoFaceLowerRawFourLineChart_analyticAt
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
          hfixed
      have hswap := analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
        (gamma := gamma) (beta := beta)
      have hinner : AnalyticAt ℝ
          (d.twoFaceLowerRawFourLineChart
            hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed ∘ e.symm) 0 := by
        have hraw' : AnalyticAt ℝ
            (d.twoFaceLowerRawFourLineChart
              hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
                henergy hfixed) (e.symm 0) := by
          simpa only [ContinuousLinearEquiv.map_zero] using hraw
        exact hraw'.comp (e.symm.analyticAt 0)
      have hswapAt : AnalyticAt ℝ
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
            (gamma := gamma) (beta := beta))
          ((d.twoFaceLowerRawFourLineChart
            hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed ∘ e.symm) 0) := by
        have hzero :
            (d.twoFaceLowerRawFourLineChart
              hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
                henergy hfixed ∘ e.symm) 0 = 0 := by simp
        rw [hzero]
        exact hswap
      simpa only [chart, twoFaceUpperRawHorizontalFourLineChart,
        Function.comp_assoc] using hswapAt.comp hinner
    have hchart0 : chart 0 = 0 := by
      simp [chart, twoFaceUpperRawHorizontalFourLineChart]
    have hf : AnalyticAt ℝ f 0 := by
      have hraw := analyticAt_sixNodeSignedEndpointUpperRawReturnedNormal
        (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
          hfixed hgb hbaseGamma hbaseBeta
      have hraw' : AnalyticAt ℝ fRaw (chart 0) := by
        rw [hchart0]
        exact hraw
      exact hraw'.comp hchartA
    have ha : AnalyticAt ℝ a 0 := by
      have hout : AnalyticAt ℝ coeff.data.upperPrimary (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using
          coeff.upperPrimary_analyticAt
      exact hout.comp (e.symm.analyticAt 0)
    have hb : AnalyticAt ℝ b 0 := by
      have hout : AnalyticAt ℝ coeff.data.upperOpposite (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using
          coeff.upperOpposite_analyticAt
      exact hout.comp (e.symm.analyticAt 0)
    have hzEq : ∀ᶠ x in nhds 0,
        z x = a x * analyticFourLinePrimaryGenerator x +
          b x * analyticFourLineOppositeGenerator x := by
      have hcoeffEq := heT.eventually coeff.data.upper_eq
      filter_upwards [hcoeffEq] with x hx
      change zRaw (chart x) = _
      change d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
          hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hfixed (e.symm x) = _
      rw [hx, upperHorizontalLinearEquiv_symm_primaryGenerator,
        upperHorizontalLinearEquiv_symm_oppositeGenerator]
      dsimp only [a, b, Function.comp_apply]
      ring
    have hzEqSymm :
        (fun x ↦ a x * analyticFourLinePrimaryGenerator x +
          b x * analyticFourLineOppositeGenerator x) =ᶠ[nhds 0] z := by
      filter_upwards [hzEq] with x hx
      exact hx.symm
    have hz : AnalyticAt ℝ z 0 :=
      ((ha.mul analyticAt_analyticFourLinePrimaryGenerator).add
        (hb.mul analyticAt_analyticFourLineOppositeGenerator)).congr
          hzEqSymm
    have hrow : a 0 ≠ 0 ∨ b 0 ≠ 0 := by
      by_contra h
      simp only [not_or, not_ne_iff] at h
      have ha0 : coeff.data.upperPrimary 0 = 0 := by
        simpa only [a, Function.comp_apply,
          ContinuousLinearEquiv.map_zero] using h.1
      have hb0 : coeff.data.upperOpposite 0 = 0 := by
        simpa only [b, Function.comp_apply,
          ContinuousLinearEquiv.map_zero] using h.2
      apply hcoeff
      change coeff.data.lowerPrimary 0 * coeff.data.upperOpposite 0 -
        coeff.data.lowerOpposite 0 * coeff.data.upperPrimary 0 = 0
      rw [ha0, hb0]
      ring
    have hamp := heT.eventually
      (d.eventually_twoFaceFourLineChart_amplitudes
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
          hfixed)
    have hyEq : ∀ᶠ x in nhds 0,
        (chart x).2 = analyticFourLineHorizontalCoordinate x := by
      filter_upwards [hamp] with x hx
      have hx' := congrArg Prod.fst hx
      have hcoord : (e.symm x).1.1.1 0 = x.1.1.1.2 := by rfl
      rw [hcoord] at hx'
      simpa only [chart, twoFaceUpperRawHorizontalFourLineChart,
        Function.comp_apply, twoFaceLowerRawFourLineChart,
        sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
        sixNodeSignedEndpointTwoFaceReturnCoefficientSwap, e,
        sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv,
        analyticFourLineHorizontalCoordinate] using hx'
    have hchartT : Tendsto chart (nhds 0) (nhds 0) := by
      simpa only [hchart0] using hchartA.continuousAt.tendsto
    have hfstT : Tendsto (fun x ↦ (chart x).1) (nhds 0) (nhds 0) := by
      have hfst : ContinuousAt
          (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.1) 0 := by
        fun_prop
      exact hfst.tendsto.comp hchartT
    have hrawFace :=
      eventually_sixNodeSignedEndpointUpperRawReturnedNormal_eq_zero_on_reducedFace
        (pivot := pivot) hord.injective hgb hgp horder hbaseGamma hbaseBeta
          hdet henergy hdetNext henergyNext hsum hfixed
    have hfacePull := hfstT.eventually hrawFace
    have hface : ∀ᶠ x in nhds 0,
        analyticFourLineHorizontalCoordinate x = 0 →
          z x = 0 → f x = 0 := by
      filter_upwards [hyEq, hfacePull] with x hy hp
      intro hxHorizontal hxZ
      have hchartY : (chart x).2 = 0 := hy.trans hxHorizontal
      have hchartEq : chart x = ((chart x).1, 0) := by
        apply Prod.ext
        · rfl
        · exact hchartY
      change fRaw (chart x) = 0
      rw [hchartEq]
      apply hp
      change zRaw ((chart x).1, 0) = 0
      change zRaw (chart x) = 0 at hxZ
      rw [← hchartEq]
      exact hxZ
    have hsource := hdivision f z a b hf hz ha hb hzEq hrow hface
    have hsource' : AnalyticPairIdealMembershipAt
        (fRaw ∘ chart)
        ((fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2) ∘ chart)
        (zRaw ∘ chart) 0 := by
      apply hsource.congr_eventuallyEq
      · exact Filter.Eventually.of_forall fun _ ↦ rfl
      · exact hyEq
      · exact Filter.Eventually.of_forall fun _ ↦ rfl
    have hinvA : AnalyticAt ℝ inv 0 := by
      have hswap := analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
        (gamma := gamma) (beta := beta)
      have hinner := d.twoFaceLowerRawFourLineChartInverse_analyticAt
        hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed
      have hswapThen : AnalyticAt ℝ
          (d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
            hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed ∘
            sixNodeSignedEndpointTwoFaceReturnCoefficientSwap) 0 := by
        have hout : AnalyticAt ℝ
            (d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
              hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
                henergy hfixed)
            (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
              (gamma := gamma) (beta := beta) 0) := by
          simpa only [sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero] using hinner
        exact hout.comp hswap
      have houter : AnalyticAt ℝ e
          ((d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
            hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed ∘
            sixNodeSignedEndpointTwoFaceReturnCoefficientSwap) 0) := e.analyticAt _
      simpa only [inv, twoFaceUpperRawHorizontalFourLineChartInverse,
        Function.comp_assoc] using houter.comp hswapThen
    have hinv0 : inv 0 = 0 := by
      simp [inv, twoFaceUpperRawHorizontalFourLineChartInverse]
    have hright : ∀ᶠ p in nhds 0, chart (inv p) = p := by
      have hswapT : Tendsto
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
            (gamma := gamma) (beta := beta)) (nhds 0) (nhds 0) := by
        simpa only [sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero] using
          analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap.continuousAt.tendsto
      have hraw := hswapT.eventually
        (d.eventually_twoFaceLowerRawFourLineChart_rightInverse
          hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hfixed)
      filter_upwards [hraw] with p hp
      have hp' := congrArg
        (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
          (gamma := gamma) (beta := beta)) hp
      simpa only [chart, inv, twoFaceUpperRawHorizontalFourLineChart,
        twoFaceUpperRawHorizontalFourLineChartInverse, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply,
        sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_involutive] using hp'
    exact hsource'.of_analyticLocalRightInverse hinvA hinv0 hright

end SixNodeCubicGcdSplitRootData

end

end ProofProject
