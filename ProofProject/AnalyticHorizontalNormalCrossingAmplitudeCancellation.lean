module

public import ProofProject.AnalyticHorizontalNormalCrossingPairSquare
public import ProofProject.PairSubmersionSquareJetCancellation
public import ProofProject.AnalyticPairSquareZeroJet
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnCoefficientReflection
public import ProofProject.AnalyticNormalizedReturnSquare

@[expose] public section


/-!
# Passive-amplitude cancellation at a horizontal normal crossing

In coordinates `((((p,h),u),v),z)`, the common zero set of the actual
normal pair is the union of the two smooth branches `(z,u)=0` and
`(z,v)=0`. If `p^2 h^2 H` has zero first jet on that union, the two
passive coordinate squares can be cancelled successively on each branch.
This supplies the final colon step needed in the quadratic-GCD fixed-union argument.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

abbrev HorizontalCrossingAmplitudeSource :=
  ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ)

noncomputable def horizontalCrossingP :
    HorizontalCrossingAmplitudeSource →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
      ((ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ
          (((ℝ × ℝ) × ℝ) × ℝ) ℝ)))

noncomputable def horizontalCrossingH :
    HorizontalCrossingAmplitudeSource →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
      ((ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ
          (((ℝ × ℝ) × ℝ) × ℝ) ℝ)))

noncomputable def horizontalCrossingU :
    HorizontalCrossingAmplitudeSource →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
    ((ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ
        (((ℝ × ℝ) × ℝ) × ℝ) ℝ))

noncomputable def horizontalCrossingV :
    HorizontalCrossingAmplitudeSource →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) ℝ).comp
    (ContinuousLinearMap.fst ℝ
      (((ℝ × ℝ) × ℝ) × ℝ) ℝ)

noncomputable def horizontalCrossingZ :
    HorizontalCrossingAmplitudeSource →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (((ℝ × ℝ) × ℝ) × ℝ) ℝ

/-- Cancel both passive signed-coordinate squares on each of the two
smooth branches of the coordinate normal crossing. -/
theorem eventually_horizontalCrossing_zeroJets_of_amplitudeProduct_zeroJets
    {H : HorizontalCrossingAmplitudeSource → ℝ}
    (hH : AnalyticAt ℝ H 0)
    (hproductV : ∀ᶠ x in nhds 0,
      horizontalCrossingV x = 0 → horizontalCrossingZ x = 0 →
        horizontalCrossingP x ^ 2 * horizontalCrossingH x ^ 2 * H x = 0 ∧
          fderiv ℝ (fun y ↦
            horizontalCrossingP y ^ 2 * horizontalCrossingH y ^ 2 * H y)
              x = 0)
    (hproductU : ∀ᶠ x in nhds 0,
      horizontalCrossingU x = 0 → horizontalCrossingZ x = 0 →
        horizontalCrossingP x ^ 2 * horizontalCrossingH x ^ 2 * H x = 0 ∧
          fderiv ℝ (fun y ↦
            horizontalCrossingP y ^ 2 * horizontalCrossingH y ^ 2 * H y)
              x = 0) :
    (∀ᶠ x in nhds 0,
      horizontalCrossingV x = 0 → horizontalCrossingZ x = 0 →
        H x = 0 ∧ fderiv ℝ H x = 0) ∧
    (∀ᶠ x in nhds 0,
      horizontalCrossingU x = 0 → horizontalCrossingZ x = 0 →
        H x = 0 ∧ fderiv ℝ H x = 0) := by
  let X := HorizontalCrossingAmplitudeSource
  let pL : X →L[ℝ] ℝ := horizontalCrossingP
  let hL : X →L[ℝ] ℝ := horizontalCrossingH
  let uL : X →L[ℝ] ℝ := horizontalCrossingU
  let vL : X →L[ℝ] ℝ := horizontalCrossingV
  let zL : X →L[ℝ] ℝ := horizontalCrossingZ
  let eP : X := ((((1, 0), 0), 0), 0)
  let eH : X := ((((0, 1), 0), 0), 0)
  let eU : X := ((((0, 0), 1), 0), 0)
  let eV : X := ((((0, 0), 0), 1), 0)
  let eZ : X := ((((0, 0), 0), 0), 1)
  have hbranch
      (normalS : X →L[ℝ] ℝ) (vS : X)
      (hSS : normalS vS = 1)
      (hSZ : normalS eZ = 0)
      (hZS : zL vS = 0)
      (hpvS : pL vS = 0)
      (hhvS : hL vS = 0)
      (hprod : ∀ᶠ x in nhds 0,
        normalS x = 0 → zL x = 0 →
          pL x ^ 2 * hL x ^ 2 * H x = 0 ∧
            fderiv ℝ (fun y ↦ pL y ^ 2 * hL y ^ 2 * H y) x = 0) :
      ∀ᶠ x in nhds 0, normalS x = 0 → zL x = 0 →
        H x = 0 ∧ fderiv ℝ H x = 0 := by
    let hSqH : X → ℝ := fun x ↦ hL x ^ 2 * H x
    have hnormalSDeriv :
        fderiv ℝ (normalS : X → ℝ) 0 = normalS :=
      normalS.hasFDerivAt.fderiv
    have hzLDeriv : fderiv ℝ (zL : X → ℝ) 0 = zL :=
      zL.hasFDerivAt.fderiv
    have hprod' : ∀ᶠ x in nhds 0,
        normalS x = 0 → zL x = 0 →
          pL x ^ 2 * hSqH x = 0 ∧
            fderiv ℝ (fun y ↦ pL y ^ 2 * hSqH y) x = 0 := by
      filter_upwards [hprod] with x hx
      intro hs hz
      obtain ⟨hv, hd⟩ := hx hs hz
      constructor
      · simpa only [hSqH, mul_assoc] using hv
      · have hfun : (fun y : X ↦ pL y ^ 2 * hSqH y) =
            (fun y ↦ pL y ^ 2 * hL y ^ 2 * H y) := by
          funext y
          simp only [hSqH, mul_assoc]
        rw [hfun]
        exact hd
    have hpCancel : ∀ᶠ x in nhds 0,
        normalS x = 0 → zL x = 0 →
          hSqH x = 0 ∧ fderiv ℝ hSqH x = 0 := by
      apply eventually_corner_jet_of_pair_submersion_sq_linear_amplitude
        pL (normalS.analyticAt 0).contDiffAt (zL.analyticAt 0).contDiffAt
          (by exact map_zero normalS) (by exact map_zero zL)
          (by rw [hnormalSDeriv]; exact hSS)
          (by rw [hnormalSDeriv]; exact hSZ)
          (by rw [hzLDeriv]; exact hZS)
          (by rw [hzLDeriv]; change zL eZ = 1; rfl)
          hpvS
          (by change pL eZ = 0; rfl)
          (by change pL eP = 1; rfl)
          (((hL.analyticAt 0).pow 2).mul hH).contDiffAt
          hprod'
    have hpCancel' : ∀ᶠ x in nhds 0,
        normalS x = 0 → zL x = 0 →
          hL x ^ 2 * H x = 0 ∧
            fderiv ℝ (fun y ↦ hL y ^ 2 * H y) x = 0 := by
      filter_upwards [hpCancel] with x hx
      intro hs hz
      simpa only [hSqH] using hx hs hz
    apply eventually_corner_jet_of_pair_submersion_sq_linear_amplitude
      hL (normalS.analyticAt 0).contDiffAt (zL.analyticAt 0).contDiffAt
        (by exact map_zero normalS) (by exact map_zero zL)
        (by rw [hnormalSDeriv]; exact hSS)
        (by rw [hnormalSDeriv]; exact hSZ)
        (by rw [hzLDeriv]; exact hZS)
        (by rw [hzLDeriv]; change zL eZ = 1; rfl)
        hhvS
        (by change hL eZ = 0; rfl)
        (by change hL eH = 1; rfl)
        hH.contDiffAt
        hpCancel'
  have hV : ∀ᶠ x in nhds 0, vL x = 0 → zL x = 0 →
      H x = 0 ∧ fderiv ℝ H x = 0 := by
    refine hbranch vL eV ?_ ?_ ?_ ?_ ?_ ?_
    · change vL eV = 1; rfl
    · change vL eZ = 0; rfl
    · change zL eV = 0; rfl
    · change pL eV = 0; rfl
    · change hL eV = 0; rfl
    · simpa only [pL, hL, vL, zL] using hproductV
  have hU : ∀ᶠ x in nhds 0, uL x = 0 → zL x = 0 →
      H x = 0 ∧ fderiv ℝ H x = 0 := by
    refine hbranch uL eU ?_ ?_ ?_ ?_ ?_ ?_
    · change uL eU = 1; rfl
    · change uL eZ = 0; rfl
    · change zL eU = 0; rfl
    · change pL eU = 0; rfl
    · change hL eU = 0; rfl
    · simpa only [pL, hL, uL, zL] using hproductU
  exact ⟨by simpa only [vL, zL] using hV,
    by simpa only [uL, zL] using hU⟩

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Cancel the two signed-amplitude squares from a pair-square germ
at a horizontal normal crossing. The chart has coordinates
`((((p,h),u),v),z)`; its `p` and `h` slots are required to be the two raw
signed amplitudes. -/
theorem
    AnalyticPairSquareMembershipAt.cancel_amplitude_product_of_horizontalNormalCrossingChart
    {H primary opposite amplitudeP amplitudeH : E → ℝ}
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      primary opposite amplitudeH (0 : E))
    (hchart : AnalyticAt ℝ d.chart 0)
    (hpCoordinate : ∀ᶠ x in nhds (0 : E),
      (d.chart x).1.1.1.1 = amplitudeP x)
    (hH : AnalyticAt ℝ H 0)
    (hproduct : AnalyticPairSquareMembershipAt
      (fun x : E ↦ amplitudeP x ^ 2 * amplitudeH x ^ 2 * H x)
        primary opposite 0) :
    AnalyticPairSquareMembershipAt H primary opposite 0 := by
  let Raw := E
  let Coord := HorizontalCrossingAmplitudeSource
  let inverse : Coord → Raw :=
    d.chart_contDiffAt.localInverse d.chart_hasFDerivAt (by norm_num)
  have hinverse0 : inverse 0 = (0 : Raw) := by
    have h := d.chart_contDiffAt.localInverse_apply_image
      d.chart_hasFDerivAt (by norm_num)
    rw [d.chart_base] at h
    exact h
  have hinverseA : AnalyticAt ℝ inverse 0 := by
    let e := d.chart_contDiffAt.toOpenPartialHomeomorph d.chart
      d.chart_hasFDerivAt (by norm_num)
    have hx : (0 : Raw) ∈ e.source :=
      d.chart_contDiffAt.mem_toOpenPartialHomeomorph_source
        d.chart_hasFDerivAt (by norm_num)
    have hderiv : fderiv ℝ d.chart 0 =
        (d.chart' : Raw →L[ℝ] Coord) := d.chart_hasFDerivAt.fderiv
    have hinv := e.analyticAt_symm' hx hchart hderiv
    have he0 : e 0 = (0 : Coord) := by
      change d.chart 0 = 0
      exact d.chart_base
    rw [he0] at hinv
    simpa only [inverse, e, ContDiffAt.toOpenPartialHomeomorph,
      ContDiffAt.localInverse, HasStrictFDerivAt.localInverse_def] using hinv
  have hstrict := d.chart_contDiffAt.hasStrictFDerivAt'
    d.chart_hasFDerivAt (by norm_num)
  have hright : ∀ᶠ q : Coord in nhds 0,
      d.chart (inverse q) = q := by
    have h := hstrict.eventually_right_inverse
    rw [d.chart_base] at h
    simpa only [inverse, ContDiffAt.localInverse] using h
  have hleft : ∀ᶠ x : Raw in nhds 0,
      inverse (d.chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseT : Tendsto inverse (nhds (0 : Coord)) (nhds (0 : Raw)) := by
    simpa only [hinverse0] using hinverseA.continuousAt.tendsto
  have hprimaryInverse := hinverseT.eventually d.primary_eq
  have hoppositeInverse := hinverseT.eventually d.opposite_eq
  have hpInverse := hinverseT.eventually hpCoordinate
  have hhInverse := hinverseT.eventually d.horizontal_eq
  let rawProduct : Raw → ℝ := fun x ↦ amplitudeP x ^ 2 * amplitudeH x ^ 2 * H x
  let pulledProduct : Coord → ℝ := rawProduct ∘ inverse
  let pulledH : Coord → ℝ := H ∘ inverse
  let coordinateProduct : Coord → ℝ := fun q ↦
    horizontalCrossingP q ^ 2 * horizontalCrossingH q ^ 2 * pulledH q
  have hpulledH : AnalyticAt ℝ pulledH 0 := by
    have hout : AnalyticAt ℝ H (inverse 0) := by
      rw [hinverse0]
      exact hH
    exact hout.comp hinverseA
  have hpulledProductMem : AnalyticPairSquareMembershipAt pulledProduct
      (primary ∘ inverse) (opposite ∘ inverse) 0 := by
    have h := hproduct.comp_analyticAt hinverseA hinverse0
    simpa only [pulledProduct, rawProduct] using h
  have hpulledProductJet :=
    hpulledProductMem.eventually_zeroJet_on_common_zero
  have hproductEq : pulledProduct =ᶠ[nhds 0] coordinateProduct := by
    filter_upwards [hright, hpInverse, hhInverse] with q hr hp hh
    have hp' : amplitudeP (inverse q) = horizontalCrossingP q := by
      rw [← hp, hr]
      rfl
    have hh' : amplitudeH (inverse q) = horizontalCrossingH q := by
      rw [hh, hr]
      rfl
    dsimp only [pulledProduct, rawProduct, coordinateProduct, pulledH,
      Function.comp_apply]
    rw [hp', hh']
  have hproductDerivEq : fderiv ℝ pulledProduct =ᶠ[nhds 0]
      fderiv ℝ coordinateProduct := hproductEq.fderiv
  have hproductV : ∀ᶠ q : Coord in nhds 0,
      horizontalCrossingV q = 0 → horizontalCrossingZ q = 0 →
        coordinateProduct q = 0 ∧ fderiv ℝ coordinateProduct q = 0 := by
    filter_upwards [hpulledProductJet, hright, hprimaryInverse,
      hoppositeInverse, hproductEq, hproductDerivEq] with
      q hj hr hp hs heq hdeq
    intro hv hz
    have hp0 : primary (inverse q) = 0 := by
      rw [hp, hr]
      exact hz
    have hs0 : opposite (inverse q) = 0 := by
      rw [hs, hr, hp0]
      change d.unit (inverse q) *
          (horizontalCrossingU q * horizontalCrossingV q) +
        0 * d.shear (inverse q) = 0
      rw [hv]
      ring
    obtain ⟨hvalue, hderiv⟩ := hj hp0 hs0
    exact ⟨by rw [← heq]; exact hvalue,
      by rw [← hdeq]; exact hderiv⟩
  have hproductU : ∀ᶠ q : Coord in nhds 0,
      horizontalCrossingU q = 0 → horizontalCrossingZ q = 0 →
        coordinateProduct q = 0 ∧ fderiv ℝ coordinateProduct q = 0 := by
    filter_upwards [hpulledProductJet, hright, hprimaryInverse,
      hoppositeInverse, hproductEq, hproductDerivEq] with
      q hj hr hp hs heq hdeq
    intro hu hz
    have hp0 : primary (inverse q) = 0 := by
      rw [hp, hr]
      exact hz
    have hs0 : opposite (inverse q) = 0 := by
      rw [hs, hr, hp0]
      change d.unit (inverse q) *
          (horizontalCrossingU q * horizontalCrossingV q) +
        0 * d.shear (inverse q) = 0
      rw [hu]
      ring
    obtain ⟨hvalue, hderiv⟩ := hj hp0 hs0
    exact ⟨by rw [← heq]; exact hvalue,
      by rw [← hdeq]; exact hderiv⟩
  obtain ⟨hjetV, hjetU⟩ :=
    eventually_horizontalCrossing_zeroJets_of_amplitudeProduct_zeroJets
      hpulledH hproductV hproductU

  let back : Raw → ℝ := pulledH ∘ d.chart
  have hbackEq : back =ᶠ[nhds 0] H := by
    filter_upwards [hleft] with x hx
    simp only [back, pulledH, Function.comp_apply, hx]
  have hbackDerivEq : fderiv ℝ back =ᶠ[nhds 0] fderiv ℝ H :=
    hbackEq.fderiv
  have hunitNe : ∀ᶠ x : Raw in nhds 0, d.unit x ≠ 0 :=
    d.unit_contDiffAt.continuousAt.tendsto.eventually
      (eventually_ne_nhds d.unit_ne)
  have hchartT : Tendsto d.chart (nhds (0 : Raw)) (nhds (0 : Coord)) := by
    simpa only [d.chart_base] using hchart.continuousAt.tendsto
  have hjetVChart := hchartT.eventually hjetV
  have hjetUChart := hchartT.eventually hjetU
  have hpulledHAround : ∀ᶠ q : Coord in nhds 0,
      DifferentiableAt ℝ pulledH q :=
    hpulledH.eventually_analyticAt.mono fun _ hq ↦ hq.differentiableAt
  have hpulledHChart := hchartT.eventually hpulledHAround
  have hchartAround : ∀ᶠ x : Raw in nhds 0,
      DifferentiableAt ℝ d.chart x :=
    hchart.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hHAround : ∀ᶠ x : Raw in nhds 0, DifferentiableAt ℝ H x :=
    hH.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hcorner : ∀ᶠ x : Raw in nhds 0,
      primary x = 0 → opposite x = 0 →
        H x = 0 ∧ HasFDerivAt H (0 : Raw →L[ℝ] ℝ) x := by
    filter_upwards [hleft, d.primary_eq, d.opposite_eq, hunitNe,
      hjetVChart, hjetUChart, hpulledHChart, hchartAround,
      hHAround, hbackEq, hbackDerivEq] with
      x hix hp hs hunit hV hU hpDiff hcDiff hHDiff hbeq hbdeq
    intro hpZero hsZero
    change primary x = (d.chart x).2 at hp
    change opposite x = d.unit x *
      ((d.chart x).1.1.2 * (d.chart x).1.2) +
        primary x * d.shear x at hs
    have hz : horizontalCrossingZ (d.chart x) = 0 := by
      change (d.chart x).2 = 0
      rw [← hp, hpZero]
    have huv : horizontalCrossingU (d.chart x) *
        horizontalCrossingV (d.chart x) = 0 := by
      have hraw : d.unit x *
          (horizontalCrossingU (d.chart x) *
            horizontalCrossingV (d.chart x)) = 0 := by
        rw [hsZero, hpZero] at hs
        change 0 = d.unit x *
            (horizontalCrossingU (d.chart x) *
              horizontalCrossingV (d.chart x)) + 0 * d.shear x at hs
        linarith
      exact (mul_eq_zero.mp hraw).resolve_left hunit
    have hj : pulledH (d.chart x) = 0 ∧
        fderiv ℝ pulledH (d.chart x) = 0 := by
      rcases mul_eq_zero.mp huv with hu | hv
      · exact hU hu hz
      · exact hV hv hz
    have hvalue : H x = 0 := by
      have : pulledH (d.chart x) = H x := by
        simpa only [back, Function.comp_apply] using hbeq
      rw [← this]
      exact hj.1
    have hbackZero : fderiv ℝ back x = 0 := by
      have hcomp := fderiv_comp x hpDiff hcDiff
      have hfun : back = pulledH ∘ d.chart := rfl
      rw [hfun, hcomp, hj.2]
      exact ContinuousLinearMap.zero_comp _
    have hHDeriv : fderiv ℝ H x = 0 := by
      rw [← hbdeq]
      exact hbackZero
    refine ⟨hvalue, ?_⟩
    simpa only [hHDeriv] using hHDiff.hasFDerivAt
  exact analyticPairSquareMembershipAt_of_horizontalNormalCrossingChart
    d hchart hH hproduct.2.1 hproduct.2.2.1 hcorner

/-- The two-amplitude specialization used in the corner charts. -/
theorem
    AnalyticPairSquareMembershipAt.cancel_signed_amplitude_product_of_horizontalNormalCrossingChart
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {H primary opposite : ((V × ℝ) × ℝ) → ℝ}
    (d : HorizontalNormalCrossingChartData
      (E := ((V × ℝ) × ℝ)) (P := ℝ)
      primary opposite (fun x : (V × ℝ) × ℝ ↦ x.2)
        (0 : (V × ℝ) × ℝ))
    (hchart : AnalyticAt ℝ d.chart 0)
    (hpCoordinate : ∀ᶠ x in nhds (0 : (V × ℝ) × ℝ),
      (d.chart x).1.1.1.1 = x.1.2)
    (hH : AnalyticAt ℝ H 0)
    (hproduct : AnalyticPairSquareMembershipAt
      (fun x : (V × ℝ) × ℝ ↦ x.1.2 ^ 2 * x.2 ^ 2 * H x)
        primary opposite 0) :
    AnalyticPairSquareMembershipAt H primary opposite 0 :=
  hproduct.cancel_amplitude_product_of_horizontalNormalCrossingChart
    d hchart hpCoordinate hH

/-- One passive amplitude suffices.  Multiplication by the other free chart
coordinate permits reuse of the two-amplitude cancellation theorem. -/
theorem
    AnalyticPairSquareMembershipAt.cancel_horizontal_square_of_horizontalNormalCrossingChart
    {H primary opposite horizontal : E → ℝ}
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      primary opposite horizontal (0 : E))
    (hchart : AnalyticAt ℝ d.chart 0)
    (hH : AnalyticAt ℝ H 0)
    (hproduct : AnalyticPairSquareMembershipAt
      (fun x : E ↦ horizontal x ^ 2 * H x) primary opposite 0) :
    AnalyticPairSquareMembershipAt H primary opposite 0 := by
  let p : E → ℝ := fun x ↦ (d.chart x).1.1.1.1
  have hp : AnalyticAt ℝ p 0 :=
    analyticAt_fst.comp (analyticAt_fst.comp
      (analyticAt_fst.comp (analyticAt_fst.comp hchart)))
  obtain ⟨A, B, C, hA, hB, hC, hdecomp⟩ := hproduct.toAnalyticData
  have hpProduct : AnalyticPairSquareMembershipAt
      (fun x ↦ p x ^ 2 * horizontal x ^ 2 * H x)
        primary opposite 0 := by
    have hpProductAnalytic : AnalyticAt ℝ
        (fun x ↦ p x ^ 2 * horizontal x ^ 2 * H x) 0 := by
      have h : AnalyticAt ℝ
          (fun x ↦ p x ^ 2 * (horizontal x ^ 2 * H x)) 0 :=
        (hp.pow 2).mul hproduct.1
      apply h.congr
      filter_upwards [] with x
      ring
    apply analyticPairSquareMembershipAt_of_explicit_decomposition
      (f := fun x ↦ p x ^ 2 * horizontal x ^ 2 * H x)
      hpProductAnalytic
      hproduct.2.1 hproduct.2.2.1
      ((hp.pow 2).mul hA) ((hp.pow 2).mul hB) ((hp.pow 2).mul hC)
    filter_upwards [hdecomp] with x hx
    simp only [Pi.mul_apply, Pi.pow_apply]
    calc
      p x ^ 2 * horizontal x ^ 2 * H x =
        p x ^ 2 * (horizontal x ^ 2 * H x) := by ring
      _ = _ := by rw [hx]; ring
  exact hpProduct.cancel_amplitude_product_of_horizontalNormalCrossingChart
    d hchart (Filter.Eventually.of_forall fun _ ↦ rfl) hH

end

end ProofProject
