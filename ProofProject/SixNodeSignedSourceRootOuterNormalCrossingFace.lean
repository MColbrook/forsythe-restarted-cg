module

public import ProofProject.SixNodeSignedSourceRootOuterRegularizedJet

@[expose] public section


/-!
# Horizontal support faces in the root outer-quotient normal crossing

The fixed-return argument on a deleted endpoint face does not require any
rank hypothesis.  It first gives an amplitude-square multiple of the named
outer quotient equal to zero.  A normal-crossing chart then cancels that
square by density, including at the collision axis where the amplitude
itself vanishes.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Density cancellation on the straightened horizontal-primary face -/

/-- On the face `h = z = 0` of a scalar-passive normal-crossing chart,
the complement of the passive-amplitude hyperplane `p = 0` is dense.
Thus a continuous germ killed there by `p²` vanishes on the complete
face, including the amplitude-collision locus. -/
theorem HorizontalNormalCrossingChartData.eventually_eq_zero_on_horizontal_primary_face_of_first_sq_mul
    {q primary opposite horizontal : E → ℝ} {x₀ : E}
    (d : HorizontalNormalCrossingChartData
      (P := ℝ) primary opposite horizontal x₀)
    (hq : ContDiffAt ℝ 0 q x₀)
    (hproduct : ∀ᶠ x in nhds x₀,
      horizontal x = 0 → primary x = 0 →
        (d.chart x).1.1.1.1 ^ 2 * q x = 0) :
    ∀ᶠ x in nhds x₀,
      horizontal x = 0 → primary x = 0 → q x = 0 := by
  let Coord := (((ℝ × ℝ) × ℝ) × ℝ) × ℝ
  let Axis := (ℝ × ℝ) × ℝ
  have height : (8 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : Coord → E :=
    d.chart_contDiffAt.localInverse d.chart_hasFDerivAt height
  have hinverse₀ : inverse 0 = x₀ := by
    have h := d.chart_contDiffAt.localInverse_apply_image
      d.chart_hasFDerivAt height
    rw [d.chart_base] at h
    exact h
  have hinverseSmooth : ContDiffAt ℝ 1 inverse 0 := by
    have h := d.chart_contDiffAt.to_localInverse
      d.chart_hasFDerivAt height
    rw [d.chart_base] at h
    exact h.of_le (by norm_num)
  have hstrict :=
    d.chart_contDiffAt.hasStrictFDerivAt' d.chart_hasFDerivAt height
  have hright : ∀ᶠ y in nhds 0, d.chart (inverse y) = y := by
    have h := hstrict.eventually_right_inverse
    rw [d.chart_base] at h
    simpa only [inverse, ContDiffAt.localInverse] using h
  have hleft : ∀ᶠ x in nhds x₀, inverse (d.chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseT : Tendsto inverse (nhds 0) (nhds x₀) := by
    simpa only [hinverse₀] using hinverseSmooth.continuousAt.tendsto
  have hhorizontalInv := hinverseT.eventually d.horizontal_eq
  have hprimaryInv := hinverseT.eventually d.primary_eq
  have hproductInv := hinverseT.eventually hproduct
  have hqAround : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 0 q x :=
    hq.eventually (by simp)
  have hqInv := hinverseT.eventually hqAround
  have hinverseAround : ∀ᶠ y in nhds 0, ContinuousAt inverse y := by
    have hsmooth : ∀ᶠ y in nhds 0, ContDiffAt ℝ 1 inverse y :=
      hinverseSmooth.eventually (by simp)
    filter_upwards [hsmooth] with y hy
    exact hy.continuousAt
  let G : Coord → ℝ := fun y ↦ q (inverse y)
  have hGContinuous : ∀ᶠ y in nhds 0, ContinuousAt G y := by
    filter_upwards [hqInv, hinverseAround] with y hqy hiy
    exact hqy.continuousAt.comp hiy
  have hall : ∀ᶠ y in nhds 0,
      d.chart (inverse y) = y ∧
      horizontal (inverse y) = (d.chart (inverse y)).1.1.1.2 ∧
      primary (inverse y) = (d.chart (inverse y)).2 ∧
      (horizontal (inverse y) = 0 → primary (inverse y) = 0 →
        (d.chart (inverse y)).1.1.1.1 ^ 2 * q (inverse y) = 0) ∧
      ContinuousAt G y := by
    filter_upwards [hright, hhorizontalInv, hprimaryInv, hproductInv,
      hGContinuous] with y hr hh hp hmul hc
    exact ⟨hr, hh, hp, hmul, hc⟩
  rcases mem_nhds_iff.1 hall with ⟨U, hUsub, hUopen, hzeroU⟩
  let D : Set Axis := (({0} : Set ℝ)ᶜ ×ˢ Set.univ) ×ˢ Set.univ
  have hD : Dense D := by
    exact (dense_compl_singleton (0 : ℝ)).prod dense_univ |>.prod dense_univ
  let slice : Axis → Coord := fun a ↦
    ((((a.1.1, 0), a.1.2), a.2), 0)
  have hslice : Continuous slice := by
    dsimp [slice]
    fun_prop
  let USlice : Set Axis := slice ⁻¹' U
  have hUSliceOpen : IsOpen USlice := hUopen.preimage hslice
  have hGContinuousOn : ContinuousOn (fun a ↦ G (slice a)) USlice := by
    intro a ha
    exact (hUsub ha).2.2.2.2.comp hslice.continuousAt
      |>.continuousWithinAt
  have hGZeroDense : Set.EqOn (fun a ↦ G (slice a))
      (fun _ ↦ (0 : ℝ)) (USlice ∩ D) := by
    intro a ha
    obtain ⟨hr, hh, hp, hmul, -⟩ := hUsub ha.1
    have hhzero : horizontal (inverse (slice a)) = 0 := by
      rw [hh, hr]
    have hpzero : primary (inverse (slice a)) = 0 := by
      rw [hp, hr]
    have haNe : a.1.1 ≠ 0 := by
      simpa [D] using ha.2.1.1
    have hzero := hmul hhzero hpzero
    rw [hr] at hzero
    have hsqNe : a.1.1 ^ 2 ≠ 0 := pow_ne_zero 2 haNe
    change q (inverse (slice a)) = 0
    exact (mul_eq_zero.mp (by simpa [slice] using hzero)).resolve_left hsqNe
  have hGZero : Set.EqOn (fun a ↦ G (slice a))
      (fun _ ↦ (0 : ℝ)) USlice :=
    hGZeroDense.of_subset_closure hGContinuousOn continuousOn_const
      inter_subset_left (hD.open_subset_closure_inter hUSliceOpen)
  have hchartT : Tendsto d.chart (nhds x₀) (nhds 0) := by
    simpa only [d.chart_base] using d.chart_contDiffAt.continuousAt.tendsto
  have hchartU : ∀ᶠ x in nhds x₀, d.chart x ∈ U :=
    hchartT.eventually (hUopen.mem_nhds hzeroU)
  filter_upwards [hleft, d.horizontal_eq, d.primary_eq, hchartU] with
      x hix hh hp hxU
  intro hhzero hpzero
  let a : Axis := (((d.chart x).1.1.1.1, (d.chart x).1.1.2),
    (d.chart x).1.2)
  have hsliceEq : slice a = d.chart x := by
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · rfl
          · simpa [slice, a] using (hh.symm.trans hhzero).symm
        · rfl
      · rfl
    · simpa [slice, a] using (hp.symm.trans hpzero).symm
  have haUSlice : a ∈ USlice := by
    change slice a ∈ U
    rw [hsliceEq]
    exact hxU
  have hzero := hGZero haUSlice
  change q x = 0
  change q (inverse (slice a)) = 0 at hzero
  rw [hsliceEq, hix] at hzero
  exact hzero

/-- Pull a rank-free amplitude-square identity proved on the horizontal face into a scalar-passive normal-crossing chart. The only
coordinate compatibility required is that the chart's first passive
coordinate is the amplitude whose square occurs in the face identity. -/
theorem HorizontalNormalCrossingChartData.eventually_eq_zero_on_horizontal_primary_face_of_face_product
    {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {q primary opposite : (V × ℝ) → ℝ}
    {amplitude : V → ℝ}
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      primary opposite (fun x : V × ℝ ↦ x.2) 0)
    (hq : ContDiffAt ℝ 0 q 0)
    (hslot : ∀ᶠ x : V × ℝ in nhds 0,
      (d.chart x).1.1.1.1 = amplitude x.1)
    (hfaceProduct : ∀ᶠ v : V in nhds 0,
      primary (v, 0) = 0 → amplitude v ^ 2 * q (v, 0) = 0) :
    ∀ᶠ x : V × ℝ in nhds 0,
      x.2 = 0 → primary x = 0 → q x = 0 := by
  have hfst : Tendsto (fun x : V × ℝ ↦ x.1) (nhds 0) (nhds 0) := by
    have hc : Continuous (fun x : V × ℝ ↦ x.1) := continuous_fst
    change ContinuousAt (fun x : V × ℝ ↦ x.1) 0
    exact hc.continuousAt
  have hfaceProduct' := hfst.eventually hfaceProduct
  have hproduct : ∀ᶠ x : V × ℝ in nhds 0,
      x.2 = 0 → primary x = 0 →
        (d.chart x).1.1.1.1 ^ 2 * q x = 0 := by
    filter_upwards [hslot, hfaceProduct'] with x hxslot hxface
    intro hxHorizontal hxPrimary
    rcases x with ⟨v, t⟩
    dsimp only at hxHorizontal
    subst t
    rw [hxslot]
    exact hxface hxPrimary
  exact d.eventually_eq_zero_on_horizontal_primary_face_of_first_sq_mul
    hq hproduct

/-! ## Rank-free fixed-return products -/

/-- On the deleted upper-endpoint face, a zero lower primary normal makes
the lower root increment vanish.  After the named outer division this is
the exact amplitude-square product used for collision-axis continuation. -/
theorem eventually_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_amplitude_sq_mul_eq_zero_on_primary_face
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        p.2 ^ 2 *
          sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
            lam base gamma beta pivot (p, 0) = 0 := by
  let normalZ :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot (p, 0)
  let q : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot (p, 0)
  let qOuter :=
    sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointLowerRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  let pack :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
        SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
    fun p ↦ ((p.1, 0), p.2)
  have hpack0 : pack 0 = 0 := rfl
  have hpack : Tendsto pack (nhds 0) (nhds 0) := by
    have hc : ContinuousAt pack 0 := by
      dsimp only [pack]
      fun_prop
    simpa only [hpack0] using hc.tendsto
  have houterFace := hpack.eventually houter
  let chart :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ sixNodeSignedEndpointLowerRawColonPack (p, 0)
  have hchart0 : chart 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hchart : Tendsto chart (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hc : ContinuousAt chart 0 := by
      change ContinuousAt
        (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
          (p.1, (p.2, 0))) 0
      fun_prop
    simpa only [hchart0] using hc.tendsto
  have hregularFace := hchart.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have hupperFace :=
    eventually_sixNodeSignedEndpointLowerRaw_currentUpperRoot_face_eq_beta
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder
  have hlowerOrder : ∀ᶠ p in nhds
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
          (chart p) < lam beta := by
    let lower := sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot
    have hlowerSmooth : ContDiffAt ℝ ⊤ lower
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) :=
      contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
        hlam hdet henergy hgb hbaseGamma hbaseBeta
    obtain ⟨hcoeff0, hcoeff1⟩ :=
      sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hlower0 : lower (sixNodeSignedEndpointWeightChartOrigin gamma beta) =
        lam gamma :=
      sixNodeLowerRootOfCoefficients_eq hcoeff0 hcoeff1 horder
    have ht := hlowerSmooth.continuousAt.tendsto.comp hchart
    rw [hlower0] at ht
    exact ht.eventually (eventually_lt_nhds horder)
  filter_upwards [houterFace, hregularFace, hupperFace, hlowerOrder] with
      p hpOuter hpRegular hpUpper hpOrder
  intro hz
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (chart p)
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (chart p)
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (chart p)
  have hsumW : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (chart p)
  have hzero : w beta = 0 := by
    simpa [w, chart, sixNodeSignedEndpointLowerRawColonPack] using
      sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp (chart p)
  have hrs : rho < sigma := by
    rw [show sigma = lam beta by simpa only [sigma] using hpUpper]
    simpa only [rho] using hpOrder
  have hKmonic :
      (sixNodeExplicitRecoveredQuadratic lam w).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hpRegular.1 hpRegular.2.1
  have hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C (lam beta)) := by
    have hroots := monicQuadratic_eq_factored_formula_roots hKmonic hrs
    have hcoeff :
        (fun i : Fin 2 ↦
          (sixNodeExplicitRecoveredQuadratic lam w).coeff (i : ℕ)) =
          sixNodeExplicitRecoveredQuadraticCoefficients lam w := rfl
    rw [hcoeff] at hroots
    have hroots' : sixNodeExplicitRecoveredQuadratic lam w =
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma) := by
      simpa only [rho, sigma, w,
        sixNodeSignedEndpointCurrentLowerRoot,
        sixNodeSignedEndpointCurrentUpperRoot,
        sixNodeSignedEndpointCurrentQuadraticCoefficients] using hroots
    rw [show sigma = lam beta by simpa only [sigma] using hpUpper] at hroots'
    exact hroots'
  have hnormal :
      (sixNodeExplicitFactorNormal lam w).eval rho = 0 := by
    simpa [normalZ, w, rho, chart,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointCurrentLowerMovingNormal] using hz
  have hfixedReturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
      hlam hpRegular.1 hpRegular.2.1 hpRegular.2.2.1 hpRegular.2.2.2
        hsumW hzero rfl hK hnormal
  have hdelta : sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot (chart p) = 0 := by
    simp only [sixNodeSignedEndpointLowerRootIncrement,
      sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [show threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (chart p)) =
          sixNodeSignedEndpointWeight base gamma beta pivot (chart p) by
      simpa only [w] using hfixedReturn]
    exact sub_self _
  change sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot (chart p) = p.2 ^ 2 * q p at hpOuter
  rw [← hpOuter, hdelta]

/-- On the deleted lower-endpoint face, a zero upper primary normal makes
the upper root increment vanish.  This is the reflected rank-free
amplitude-square product. -/
theorem eventually_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_amplitude_sq_mul_eq_zero_on_primary_face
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (horder : lam gamma < lam beta) :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        p.2 ^ 2 *
          sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
            lam base gamma beta pivot (p, 0) = 0 := by
  let normalZ :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot (p, 0)
  let q : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ → ℝ :=
    fun p ↦ sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot (p, 0)
  let qOuter :=
    sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized
      lam base gamma beta pivot
  have houter : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p := by
    simpa only [qOuter] using
      eventually_sixNodeSignedEndpointUpperRootIncrement_eq_sq_mul_namedAnalyticQuotient
        (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder
  let pack :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
        SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
    fun p ↦ ((p.1, 0), p.2)
  have hpack0 : pack 0 = 0 := rfl
  have hpack : Tendsto pack (nhds 0) (nhds 0) := by
    have hc : ContinuousAt pack 0 := by
      dsimp only [pack]
      fun_prop
    simpa only [hpack0] using hc.tendsto
  have houterFace := hpack.eventually houter
  let chart :
      sixNodeSignedEndpointRetainedTangent gamma beta × ℝ →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun p ↦ sixNodeSignedEndpointUpperRawColonPack (p, 0)
  have hchart0 : chart 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := rfl
  have hchart : Tendsto chart (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hc : ContinuousAt chart 0 := by
      change ContinuousAt
        (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
          (p.1, (0, p.2))) 0
      fun_prop
    simpa only [hchart0] using hc.tendsto
  have hregularFace := hchart.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have hlowerFace :=
    eventually_sixNodeSignedEndpointUpperRaw_currentLowerRoot_face_eq_gamma
      (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder
  have hupperOrder : ∀ᶠ p in nhds
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
      lam gamma < sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot (chart p) := by
    let upper := sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot
    have hupperSmooth : ContDiffAt ℝ ⊤ upper
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) :=
      contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
        hlam hdet henergy hgb hbaseGamma hbaseBeta
    obtain ⟨hcoeff0, hcoeff1⟩ :=
      sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
        (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hupper0 : upper (sixNodeSignedEndpointWeightChartOrigin gamma beta) =
        lam beta :=
      sixNodeUpperRootOfCoefficients_eq hcoeff0 hcoeff1 horder
    have ht := hupperSmooth.continuousAt.tendsto.comp hchart
    rw [hupper0] at ht
    exact ht.eventually (eventually_gt_nhds horder)
  filter_upwards [houterFace, hregularFace, hlowerFace, hupperOrder] with
      p hpOuter hpRegular hpLower hpOrder
  intro hz
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (chart p)
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (chart p)
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (chart p)
  have hsumW : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (chart p)
  have hzero : w gamma = 0 := by
    simpa [w, chart, sixNodeSignedEndpointUpperRawColonPack] using
      sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp (chart p)
  have hrs : rho < sigma := by
    rw [show rho = lam gamma by simpa only [rho] using hpLower]
    simpa only [sigma] using hpOrder
  have hKmonic :
      (sixNodeExplicitRecoveredQuadratic lam w).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hpRegular.1 hpRegular.2.1
  have hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C sigma) *
        (Polynomial.X - Polynomial.C (lam gamma)) := by
    have hroots := monicQuadratic_eq_factored_formula_roots hKmonic hrs
    have hcoeff :
        (fun i : Fin 2 ↦
          (sixNodeExplicitRecoveredQuadratic lam w).coeff (i : ℕ)) =
          sixNodeExplicitRecoveredQuadraticCoefficients lam w := rfl
    rw [hcoeff] at hroots
    have hroots' : sixNodeExplicitRecoveredQuadratic lam w =
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma) := by
      simpa only [rho, sigma, w,
        sixNodeSignedEndpointCurrentLowerRoot,
        sixNodeSignedEndpointCurrentUpperRoot,
        sixNodeSignedEndpointCurrentQuadraticCoefficients] using hroots
    rw [show rho = lam gamma by simpa only [rho] using hpLower] at hroots'
    rw [hroots']
    ring
  have hnormal :
      (sixNodeExplicitFactorNormal lam w).eval sigma = 0 := by
    simpa [normalZ, w, sigma, chart,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointCurrentUpperMovingNormal] using hz
  have hfixedReturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
      hlam hpRegular.1 hpRegular.2.1 hpRegular.2.2.1 hpRegular.2.2.2
        hsumW hzero rfl hK hnormal
  have hdelta : sixNodeSignedEndpointUpperRootIncrement
      lam base gamma beta pivot (chart p) = 0 := by
    simp only [sixNodeSignedEndpointUpperRootIncrement,
      sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [show threeStepWeightReturn lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (chart p)) =
          sixNodeSignedEndpointWeight base gamma beta pivot (chart p) by
      simpa only [w] using hfixedReturn]
    exact sub_self _
  change sixNodeSignedEndpointUpperRootIncrement
      lam base gamma beta pivot (chart p) = p.2 ^ 2 * q p at hpOuter
  rw [← hpOuter, hdelta]

end

end ProofProject
