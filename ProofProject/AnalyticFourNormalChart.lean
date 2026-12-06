module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section


/-!
# Analytic charts for four independent scalar normals

This module gives the finite-dimensional splitting and analytic inverse
function theorem needed when four scalar germs are independent at a common
zero. The coordinate order is
`(tangential, q, p, a, y)`, matching the four-plane division argument used by
the six-node boundary proof.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- The four derivative rows in the order `(q,p,a,y)`. -/
def analyticFourNormalDerivative
    (q p a y : E → ℝ) (x₀ : E) :
    E →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
  (((fderiv ℝ q x₀).prod (fderiv ℝ p x₀)).prod
    (fderiv ℝ a x₀)).prod (fderiv ℝ y x₀)

/-- The common tangent kernel of the four scalar normals. -/
abbrev AnalyticFourNormalTangent
    (q p a y : E → ℝ) (x₀ : E) :=
  LinearMap.ker (analyticFourNormalDerivative q p a y x₀).toLinearMap

/-- Coordinates `(tangential,q,p,a,y)` for four independent normals. -/
abbrev AnalyticFourNormalCoordinate
    (q p a y : E → ℝ) (x₀ : E) :=
  ((((AnalyticFourNormalTangent q p a y x₀ × ℝ) × ℝ) × ℝ) × ℝ)

/-- On a product chart `((retained,p),y)`, surjectivity of the `(q,a)`
derivative along retained directions implies independence of the full four
rows `(q,p,a,y)`.  The proof allows `q` and `a` to have arbitrary first-order
dependence on the two amplitude coordinates. -/
theorem analyticFourNormalDerivative_surjective_of_retained_pair
    {R : Type*}
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {q a : ((R × ℝ) × ℝ) → ℝ}
    (hpair : ∀ qv av : ℝ, ∃ r : R,
      fderiv ℝ q 0 ((r, 0), 0) = qv ∧
      fderiv ℝ a 0 ((r, 0), 0) = av) :
    Function.Surjective
      (analyticFourNormalDerivative q (fun x ↦ x.1.2) a
        (fun x ↦ x.2) 0) := by
  rintro ⟨⟨⟨qv, pv⟩, av⟩, yv⟩
  let amplitude : (R × ℝ) × ℝ := ((0, pv), yv)
  obtain ⟨r, hrq, hra⟩ := hpair
    (qv - fderiv ℝ q 0 amplitude)
    (av - fderiv ℝ a 0 amplitude)
  let retained : (R × ℝ) × ℝ := ((r, 0), 0)
  refine ⟨retained + amplitude, ?_⟩
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · change fderiv ℝ q 0 (retained + amplitude) = qv
        rw [map_add, show fderiv ℝ q 0 retained =
          qv - fderiv ℝ q 0 amplitude by simpa only [retained] using hrq]
        ring
      · have hpFD : HasFDerivAt
            (fun x : (R × ℝ) × ℝ ↦ x.1.2)
            ((ContinuousLinearMap.snd ℝ R ℝ).comp
              (ContinuousLinearMap.fst ℝ (R × ℝ) ℝ)) 0 :=
          hasFDerivAt_snd.comp 0 hasFDerivAt_fst
        change fderiv ℝ (fun x : (R × ℝ) × ℝ ↦ x.1.2) 0
          (retained + amplitude) = pv
        rw [hpFD.fderiv]
        simp [retained, amplitude]
    · change fderiv ℝ a 0 (retained + amplitude) = av
      rw [map_add, show fderiv ℝ a 0 retained =
        av - fderiv ℝ a 0 amplitude by simpa only [retained] using hra]
      ring
  · change fderiv ℝ (fun x : (R × ℝ) × ℝ ↦ x.2) 0
        (retained + amplitude) = yv
    rw [fderiv_snd]
    simp [retained, amplitude]

/-- Four independent analytic scalar germs admit an analytic inverse chart
whose last four coordinates are the four germs. -/
theorem exists_analyticFourNormalChart
    {q p a y : E → ℝ}
    (hq : AnalyticAt ℝ q 0) (hp : AnalyticAt ℝ p 0)
    (ha : AnalyticAt ℝ a 0) (hy : AnalyticAt ℝ y 0)
    (hq₀ : q 0 = 0) (hp₀ : p 0 = 0)
    (ha₀ : a 0 = 0) (hy₀ : y 0 = 0)
    (hsurj : Function.Surjective
      (analyticFourNormalDerivative q p a y 0)) :
    ∃ phi : AnalyticFourNormalCoordinate q p a y 0 → E,
      ∃ psi : E → AnalyticFourNormalCoordinate q p a y 0,
        AnalyticAt ℝ phi 0 ∧ phi 0 = 0 ∧
        AnalyticAt ℝ psi 0 ∧ psi 0 = 0 ∧
        (∀ᶠ x in nhds (0 : E), phi (psi x) = x) ∧
        (∀ᶠ z in nhds
          (0 : AnalyticFourNormalCoordinate q p a y 0),
          q (phi z) = z.1.1.1.2) ∧
        (∀ᶠ z in nhds
          (0 : AnalyticFourNormalCoordinate q p a y 0),
          p (phi z) = z.1.1.2) ∧
        (∀ᶠ z in nhds
          (0 : AnalyticFourNormalCoordinate q p a y 0),
          a (phi z) = z.1.2) ∧
        (∀ᶠ z in nhds
          (0 : AnalyticFourNormalCoordinate q p a y 0),
          y (phi z) = z.2) := by
  let L : E →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
    analyticFourNormalDerivative q p a y 0
  have hLrange : L.range = ⊤ := by
    exact LinearMap.range_eq_top.mpr hsurj
  obtain ⟨rightInv, hrightInv⟩ :=
    L.exists_rightInverse_of_surjective hLrange
  let projectionAmbient : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E - rightInv.comp L
  have hprojectionKernel : ∀ x : E,
      projectionAmbient x ∈ LinearMap.ker L.toLinearMap := by
    intro x
    rw [LinearMap.mem_ker]
    have happ := congrArg (fun T :
        (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ]
          (((ℝ × ℝ) × ℝ) × ℝ) ↦ T (L x)) hrightInv
    have hsec : L (rightInv (L x)) = L x := by
      simpa using happ
    dsimp only [projectionAmbient]
    simp only [sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub]
    exact sub_eq_zero.mpr hsec.symm
  let projection : E →L[ℝ] LinearMap.ker L.toLinearMap :=
    projectionAmbient.codRestrict (LinearMap.ker L.toLinearMap)
      hprojectionKernel
  let split : E →L[ℝ]
      ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ) :=
    (((projection.prod (fderiv ℝ q 0)).prod (fderiv ℝ p 0)).prod
      (fderiv ℝ a 0)).prod (fderiv ℝ y 0)
  have hsplit_injective : Function.Injective split := by
    intro x z hxz
    have hproj : projection x = projection z :=
      congrArg (fun u ↦ u.1.1.1.1) hxz
    have hL : L x = L z := by
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · exact congrArg (fun u ↦ u.1.1.1.2) hxz
          · exact congrArg (fun u ↦ u.1.1.2) hxz
        · exact congrArg (fun u ↦ u.1.2) hxz
      · change (fderiv ℝ y 0) x = (fderiv ℝ y 0) z
        exact congrArg (fun u ↦ u.2) hxz
    have hambient : projectionAmbient x = projectionAmbient z :=
      Subtype.ext_iff.mp hproj
    dsimp only [projectionAmbient] at hambient
    simp only [sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hambient
    rw [hL] at hambient
    exact sub_left_injective hambient
  have hsplit_surjective : Function.Surjective split := by
    rintro ⟨⟨⟨⟨k, qv⟩, pv⟩, av⟩, yv⟩
    let value : (((ℝ × ℝ) × ℝ) × ℝ) :=
      (((qv, pv), av), yv)
    let x : E := (k : E) + rightInv value
    have hkL : L (k : E) = 0 := k.property
    have hrightInvValue : L (rightInv value) = value := by
      have happ := congrArg (fun T :
          (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ]
            (((ℝ × ℝ) × ℝ) × ℝ) ↦ T value) hrightInv
      simpa using happ
    have hLx : L x = value := by
      simp only [x, map_add, hkL, hrightInvValue, zero_add]
    have hprojectionX : projection x = k := by
      apply Subtype.ext
      change projectionAmbient x = (k : E)
      dsimp only [projectionAmbient]
      simp only [sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        x, hLx]
      abel
    refine ⟨x, ?_⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · exact hprojectionX
          · exact congrArg (fun u ↦ u.1.1.1) hLx
        · exact congrArg (fun u ↦ u.1.1.2) hLx
      · exact congrArg (fun u ↦ u.1.2) hLx
    · change (fderiv ℝ y 0) x = yv
      exact congrArg (fun u ↦ u.2) hLx
  let splitLinearEquiv : E ≃ₗ[ℝ]
      ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ) :=
    LinearEquiv.ofBijective split.toLinearMap
      ⟨hsplit_injective, hsplit_surjective⟩
  let splitEquiv : E ≃L[ℝ]
      ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ) :=
    splitLinearEquiv.toContinuousLinearEquiv
  let chart : E →
      ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ) :=
    fun x ↦ ((((projection x, q x), p x), a x), y x)
  have hchart : AnalyticAt ℝ chart 0 := by
    exact ((((projection.analyticAt 0).prod hq).prod hp).prod ha).prod hy
  have hchart₀ : chart 0 = 0 := by
    simp [chart, hq₀, hp₀, ha₀, hy₀]
  have hchartDerivSplit : HasFDerivAt chart split 0 := by
    exact ((((projection.hasFDerivAt.prodMk
      hq.hasStrictFDerivAt.hasFDerivAt).prodMk
      hp.hasStrictFDerivAt.hasFDerivAt).prodMk
      ha.hasStrictFDerivAt.hasFDerivAt).prodMk
      hy.hasStrictFDerivAt.hasFDerivAt)
  have hsplitEquivMap :
      (splitEquiv : E →L[ℝ]
        ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ)) =
        split := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hchartDeriv : HasFDerivAt chart
      (splitEquiv : E →L[ℝ]
        ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ)) 0 := by
    simpa only [hsplitEquivMap] using hchartDerivSplit
  have hchartC : ContDiffAt ℝ ⊤ chart 0 := hchart.contDiffAt
  let phi :
      ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ) → E :=
    hchartC.localInverse hchartDeriv (by simp)
  have hphi₀ : phi 0 = 0 := by
    have h := hchartC.localInverse_apply_image hchartDeriv (by simp)
    simpa only [phi, hchart₀] using h
  have hphi : AnalyticAt ℝ phi 0 := by
    let e := hchartC.toOpenPartialHomeomorph chart hchartDeriv (by simp)
    have hx : (0 : E) ∈ e.source :=
      hchartC.mem_toOpenPartialHomeomorph_source hchartDeriv (by simp)
    have hderiv : fderiv ℝ chart 0 =
        (splitEquiv : E →L[ℝ]
          ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ)) :=
      hchartDeriv.fderiv
    have hinv := e.analyticAt_symm' hx hchart hderiv
    have he₀ : e 0 = 0 := by
      change chart 0 = 0
      exact hchart₀
    rw [he₀] at hinv
    simpa only [phi, e, ContDiffAt.toOpenPartialHomeomorph,
      ContDiffAt.localInverse, HasStrictFDerivAt.localInverse_def] using hinv
  have hstrict := hchartC.hasStrictFDerivAt' hchartDeriv (by simp)
  have hleft : ∀ᶠ x in nhds (0 : E), phi (chart x) = x := by
    simpa only [phi, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hright : ∀ᶠ z in nhds
      (0 : ((((LinearMap.ker L.toLinearMap × ℝ) × ℝ) × ℝ) × ℝ)),
      chart (phi z) = z := by
    have h := hstrict.eventually_right_inverse
    rw [hchart₀] at h
    simpa only [phi, ContDiffAt.localInverse] using h
  refine ⟨phi, chart, hphi, hphi₀, hchart, hchart₀, hleft, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hright] with z hz
    exact congrArg (fun u ↦ u.1.1.1.2) hz
  · filter_upwards [hright] with z hz
    exact congrArg (fun u ↦ u.1.1.2) hz
  · filter_upwards [hright] with z hz
    exact congrArg (fun u ↦ u.1.2) hz
  · filter_upwards [hright] with z hz
    exact congrArg Prod.snd hz

end

end ProofProject
