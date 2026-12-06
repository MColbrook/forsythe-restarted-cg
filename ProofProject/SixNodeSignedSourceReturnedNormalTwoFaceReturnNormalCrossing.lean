module

public import ProofProject.RankOnePairSquareDivision

@[expose] public section


/-!
# Transporting the normal crossing to the actual normal pair

At a tied quadratic-gcd point the two intrinsic factor normals have rank
one. The missing local geometry is an ordinary smooth chart in which one
normal is the last coordinate and the other is, up to a unit and a multiple
of the first, the crossing equation `u * v`.

This module gives the exact analytic consequence of that chart. The
zero-value and zero-first-jet assertion is requested only on the common zero set of the two normals. After pulling it through the chart,
the two coordinate axes supply precisely the six hypotheses of
`exists_contDiffAt_normalCrossing_pair_sq_decomposition_of_face_axis_jets`.
The final triangular change replaces `u * v` by the actual opposite normal.

Thus no Noetherianity, associated-prime calculation, or symbolic-power
promotion occurs in this route.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {E P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The geometric input left by ideal-membership criterion(b): a local coordinate system
`((((p,h),u),v),z)` which simultaneously straightens the horizontal face,
the primary normal, and the crossing of the opposite normal. -/
structure HorizontalNormalCrossingChartData
    (primary opposite horizontal : E → ℝ) (x₀ : E) where
  chart : E → (((P × ℝ) × ℝ) × ℝ) × ℝ
  chart' : E ≃L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ
  unit : E → ℝ
  shear : E → ℝ
  chart_contDiffAt : ContDiffAt ℝ 8 chart x₀
  chart_hasFDerivAt : HasFDerivAt chart
    (chart' : E →L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ) x₀
  chart_base : chart x₀ = 0
  unit_contDiffAt : ContDiffAt ℝ 4 unit x₀
  shear_contDiffAt : ContDiffAt ℝ 4 shear x₀
  unit_ne : unit x₀ ≠ 0
  horizontal_eq : ∀ᶠ x in nhds x₀,
    horizontal x = (chart x).1.1.1.2
  primary_eq : ∀ᶠ x in nhds x₀,
    primary x = (chart x).2
  opposite_eq : ∀ᶠ x in nhds x₀,
    opposite x = unit x * ((chart x).1.1.2 * (chart x).1.2) +
      primary x * shear x

/-- A continuous smooth germ killed by the square of a normal-crossing
equation is itself zero.  This is just scalar square cancellation twice,
after interchanging the two crossing coordinates. -/
theorem eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero
    {n : WithTop ℕ∞} {g : (P × ℝ) × ℝ → ℝ} {p₀ : P}
    (hg : ContDiffAt ℝ n g ((p₀, 0), 0))
    (hzero : ∀ᶠ q in nhds ((p₀, 0), 0),
      (q.1.2 * q.2) ^ 2 * g q = 0) :
    ∀ᶠ q in nhds ((p₀, 0), 0), g q = 0 := by
  let gv : (P × ℝ) × ℝ → ℝ := fun q ↦ q.1.2 ^ 2 * g q
  have hgv : ContDiffAt ℝ n gv ((p₀, 0), 0) := by
    dsimp only [gv]
    fun_prop
  have hvzero : ∀ᶠ q in nhds ((p₀, 0), 0),
      q.2 ^ 2 * gv q = 0 := by
    filter_upwards [hzero] with q hq
    dsimp only [gv]
    calc
      q.2 ^ 2 * (q.1.2 ^ 2 * g q) =
          (q.1.2 * q.2) ^ 2 * g q := by ring
      _ = 0 := hq
  have hgvzero : ∀ᶠ q in nhds ((p₀, 0), 0), gv q = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero hgv hvzero
  let swap : (P × ℝ) × ℝ → (P × ℝ) × ℝ := fun q ↦
    ((q.1.1, q.2), q.1.2)
  let gswap : (P × ℝ) × ℝ → ℝ := fun q ↦ g (swap q)
  have hswap : ContDiff ℝ n swap := by
    dsimp only [swap]
    fun_prop
  have hswapBase : swap ((p₀, 0), 0) = ((p₀, 0), 0) := rfl
  have hgswap : ContDiffAt ℝ n gswap ((p₀, 0), 0) := by
    have hout : ContDiffAt ℝ n g (swap ((p₀, 0), 0)) := by
      rw [hswapBase]
      exact hg
    exact hout.comp ((p₀, 0), 0) hswap.contDiffAt
  have hswapT : Tendsto swap (nhds ((p₀, 0), 0))
      (nhds ((p₀, 0), 0)) := by
    rw [← hswapBase]
    exact hswap.continuous.continuousAt.tendsto
  have huswap : ∀ᶠ q in nhds ((p₀, 0), 0),
      q.2 ^ 2 * gswap q = 0 := by
    have hpull := hswapT.eventually hgvzero
    filter_upwards [hpull] with q hq
    change gv (swap q) = 0 at hq
    simpa only [gv, gswap, swap] using hq
  have hgswapZero : ∀ᶠ q in nhds ((p₀, 0), 0), gswap q = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero hgswap huswap
  have hpull := hswapT.eventually hgswapZero
  filter_upwards [hpull] with q hq
  change gswap (swap q) = 0 at hq
  simpa only [gswap, swap] using hq

/-- In a normal-crossing chart which also straightens the horizontal
amplitude face, the opposite-square coefficient in any pair-square
decomposition vanishes on the horizontal primary face.

The chart coordinates are `((((p,h),u),v),z)`: `h=0` is the horizontal
amplitude face, `z` is the primary normal, and the opposite normal is a
unit times `u*v` modulo `z`.  On `h=z=0`, face invariance and the square
decomposition give `(u*v)^2 * residual = 0`; the preceding cancellation
lemma removes the crossing square. -/
theorem
    eventually_residual_eq_zero_on_horizontal_primary_face_of_normalCrossing_chart
    {f primary opposite horizontal residual : E → ℝ} {x₀ : E}
    {chart : E → (((P × ℝ) × ℝ) × ℝ) × ℝ}
    {chart' : E ≃L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ}
    {unit shear quad cross : E → ℝ}
    (hchart : ContDiffAt ℝ 4 chart x₀)
    (hchart' : HasFDerivAt chart
      (chart' : E →L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ) x₀)
    (hchart₀ : chart x₀ = 0)
    (hresidual : ContDiffAt ℝ 4 residual x₀)
    (hunit : ContDiffAt ℝ 4 unit x₀)
    (hunit₀ : unit x₀ ≠ 0)
    (hhorizontal : ∀ᶠ x in nhds x₀,
      horizontal x = (chart x).1.1.1.2)
    (hprimary : ∀ᶠ x in nhds x₀,
      primary x = (chart x).2)
    (hopposite : ∀ᶠ x in nhds x₀,
      opposite x = unit x * ((chart x).1.1.2 * (chart x).1.2) +
        primary x * shear x)
    (hface : ∀ᶠ x in nhds x₀,
      horizontal x = 0 → primary x = 0 → f x = 0)
    (hdecomp : ∀ᶠ x in nhds x₀,
      f x = primary x ^ 2 * quad x +
        primary x * opposite x * cross x +
        opposite x ^ 2 * residual x) :
    ∀ᶠ x in nhds x₀,
      horizontal x = 0 → primary x = 0 → residual x = 0 := by
  let Coord := (((P × ℝ) × ℝ) × ℝ) × ℝ
  let Face := (P × ℝ) × ℝ
  have hfour : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : Coord → E := hchart.localInverse hchart' hfour
  have hinverse₀ : inverse 0 = x₀ := by
    have h := hchart.localInverse_apply_image hchart' hfour
    rw [hchart₀] at h
    exact h
  have hinverseSmooth : ContDiffAt ℝ 4 inverse 0 := by
    have h := hchart.to_localInverse hchart' hfour
    rw [hchart₀] at h
    exact h
  have hstrict := hchart.hasStrictFDerivAt' hchart' hfour
  have hright : ∀ᶠ q in nhds 0, chart (inverse q) = q := by
    have h := hstrict.eventually_right_inverse
    rw [hchart₀] at h
    simpa only [inverse, ContDiffAt.localInverse] using h
  have hleft : ∀ᶠ x in nhds x₀, inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  let slice : Face → Coord := fun q ↦
    ((((q.1.1, 0), q.1.2), q.2), 0)
  have hslice : ContDiff ℝ 4 slice := by
    dsimp only [slice]
    fun_prop
  have hslice₀ : slice 0 = (0 : Coord) := by
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext <;> simp [slice]
        · simp [slice]
      · simp [slice]
    · simp [slice]
  have hsliceT : Tendsto slice (nhds 0) (nhds 0) := by
    rw [← hslice₀]
    exact hslice.continuous.continuousAt.tendsto
  have hinverseT : Tendsto inverse (nhds 0) (nhds x₀) := by
    simpa only [hinverse₀] using hinverseSmooth.continuousAt.tendsto
  have hsliceInverseT : Tendsto (fun q ↦ inverse (slice q))
      (nhds 0) (nhds x₀) := hinverseT.comp hsliceT
  let g : Face → ℝ := fun q ↦ residual (inverse (slice q))
  have hg : ContDiffAt ℝ 4 g 0 := by
    have hout : ContDiffAt ℝ 4 residual (inverse (slice 0)) := by
      rw [hslice₀, hinverse₀]
      exact hresidual
    have hinverseSlice : ContDiffAt ℝ 4
        (fun q : Face ↦ inverse (slice q)) 0 := by
      have hinverseAtSlice : ContDiffAt ℝ 4 inverse (slice 0) := by
        rw [hslice₀]
        exact hinverseSmooth
      exact hinverseAtSlice.comp 0 hslice.contDiffAt
    have hcomp : ContDiffAt ℝ 4
        (residual ∘ (fun q : Face ↦ inverse (slice q))) 0 :=
      ContDiffAt.comp (f := fun q : Face ↦ inverse (slice q))
        0 hout hinverseSlice
    simpa [g, Function.comp_def] using hcomp
  have hrightSlice := hsliceT.eventually hright
  have hhorizontalSlice := hsliceInverseT.eventually hhorizontal
  have hprimarySlice := hsliceInverseT.eventually hprimary
  have hoppositeSlice := hsliceInverseT.eventually hopposite
  have hfaceSlice := hsliceInverseT.eventually hface
  have hdecompSlice := hsliceInverseT.eventually hdecomp
  have hunitNe : ∀ᶠ x in nhds x₀, unit x ≠ 0 :=
    hunit.continuousAt.tendsto.eventually (eventually_ne_nhds hunit₀)
  have hunitSlice := hsliceInverseT.eventually hunitNe
  have hgProduct : ∀ᶠ q in nhds 0,
      (q.1.2 * q.2) ^ 2 * g q = 0 := by
    filter_upwards [hrightSlice, hhorizontalSlice, hprimarySlice,
      hoppositeSlice, hfaceSlice, hdecompSlice, hunitSlice] with
      q hq hh hp hs hf hd hu
    let x := inverse (slice q)
    have hhzero : horizontal x = 0 := by
      change horizontal (inverse (slice q)) = 0
      rw [hh, hq]
    have hpzero : primary x = 0 := by
      change primary (inverse (slice q)) = 0
      rw [hp, hq]
    have hfzero : f x = 0 := hf hhzero hpzero
    have hszero : opposite x = unit x * (q.1.2 * q.2) := by
      change opposite (inverse (slice q)) = _
      rw [hs, hpzero, hq]
      ring
    have hraw : opposite x ^ 2 * residual x = 0 := by
      rw [hfzero, hpzero] at hd
      simpa using hd.symm
    rw [hszero] at hraw
    have hfactored : unit x ^ 2 *
        ((q.1.2 * q.2) ^ 2 * residual x) = 0 := by
      nlinarith [hraw]
    have hcrossing : (q.1.2 * q.2) ^ 2 * residual x = 0 :=
      (mul_eq_zero.mp hfactored).resolve_left (pow_ne_zero 2 hu)
    simpa only [g, x] using hcrossing
  have hgzero : ∀ᶠ q in nhds 0, g q = 0 :=
    eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero hg hgProduct
  let project : E → Face := fun x ↦
    (((chart x).1.1.1.1, (chart x).1.1.2), (chart x).1.2)
  have hproject₀ : project x₀ = (0 : Face) := by
    dsimp only [project]
    rw [hchart₀]
    apply Prod.ext
    · apply Prod.ext <;> simp [project]
    · simp [project]
  have hprojectT : Tendsto project (nhds x₀) (nhds 0) := by
    have hc : ContinuousAt project x₀ := by
      dsimp only [project]
      fun_prop
    rw [← hproject₀]
    exact hc.tendsto
  have hgProject := hprojectT.eventually hgzero
  filter_upwards [hgProject, hleft, hhorizontal, hprimary] with
    x hx hix hh hp
  intro hhzero hpzero
  have hchartEq : slice (project x) = chart x := by
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · rfl
          · simpa only [slice, project] using
              (hh.symm.trans hhzero).symm
        · rfl
      · rfl
    · simpa only [slice, project] using (hp.symm.trans hpzero).symm
  change residual (inverse (slice (project x))) = 0 at hx
  rw [hchartEq, hix] at hx
  exact hx

/-- A normal-crossing chart gives an ordinary square decomposition in the
actual pair of normal generators.

The chart coordinates are `(((p,u),v),z)`. Its last coordinate is the
primary normal, while the opposite normal has the triangular form
`unit * (u*v) + z*d`, with `unit` nonzero at the base. The conclusion keeps
four derivatives, exactly what the direct colon constructor needs.
-/
theorem
    exists_contDiffAt_pair_sq_decomposition_of_normalCrossing_chart
    {f primary opposite : E → ℝ} {x₀ : E}
    {chart : E → ((P × ℝ) × ℝ) × ℝ}
    {chart' : E ≃L[ℝ] ((P × ℝ) × ℝ) × ℝ}
    {unit shear : E → ℝ}
    (hchart : ContDiffAt ℝ 8 chart x₀)
    (hchart' : HasFDerivAt chart
      (chart' : E →L[ℝ] ((P × ℝ) × ℝ) × ℝ) x₀)
    (hchart₀ : chart x₀ = 0)
    (hf : ContDiffAt ℝ 8 f x₀)
    (hunit : ContDiffAt ℝ 4 unit x₀)
    (hshear : ContDiffAt ℝ 4 shear x₀)
    (hunit₀ : unit x₀ ≠ 0)
    (hprimary : ∀ᶠ x in nhds x₀, primary x = (chart x).2)
    (hopposite : ∀ᶠ x in nhds x₀,
      opposite x = unit x * ((chart x).1.1.2 * (chart x).1.2) +
        primary x * shear x)
    (hcorner : ∀ᶠ x in nhds x₀,
      primary x = 0 → opposite x = 0 →
        f x = 0 ∧ fderiv ℝ f x = 0) :
    ∃ quad cross residual : E → ℝ,
      ContDiffAt ℝ 4 quad x₀ ∧
      ContDiffAt ℝ 4 cross x₀ ∧
      ContDiffAt ℝ 4 residual x₀ ∧
      ∀ᶠ x in nhds x₀,
        f x = primary x ^ 2 * quad x +
          primary x * opposite x * cross x +
          opposite x ^ 2 * residual x := by
  let Coord := ((P × ℝ) × ℝ) × ℝ
  have horder : (8 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : Coord → E := hchart.localInverse hchart' horder
  let pulled : Coord → ℝ := fun q ↦ f (inverse q)
  have hinverse₀ : inverse 0 = x₀ := by
    have h := hchart.localInverse_apply_image hchart' horder
    rw [hchart₀] at h
    exact h
  have hinverseSmooth : ContDiffAt ℝ 8 inverse 0 := by
    have h := hchart.to_localInverse hchart' horder
    rw [hchart₀] at h
    exact h
  have hpulledSmooth : ContDiffAt ℝ 8 pulled 0 := by
    have hout : ContDiffAt ℝ 8 f (inverse 0) := by
      rw [hinverse₀]
      exact hf
    exact hout.comp 0 hinverseSmooth
  have hstrict := hchart.hasStrictFDerivAt' hchart' horder
  have hright : ∀ᶠ q in nhds 0, chart (inverse q) = q := by
    have h := hstrict.eventually_right_inverse
    rw [hchart₀] at h
    simpa only [inverse, ContDiffAt.localInverse] using h
  have hleft : ∀ᶠ x in nhds x₀, inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseTendsto : Tendsto inverse (nhds 0) (nhds x₀) := by
    simpa only [hinverse₀] using hinverseSmooth.continuousAt.tendsto
  have hprimaryInverse := hinverseTendsto.eventually hprimary
  have hoppositeInverse := hinverseTendsto.eventually hopposite
  have hcornerInverse := hinverseTendsto.eventually hcorner
  have hfAround : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 1 f x :=
    (hf.of_le (by norm_num)).eventually (by simp)
  have hinverseAround : ∀ᶠ q in nhds 0,
      ContDiffAt ℝ 1 inverse q :=
    (hinverseSmooth.of_le (by norm_num)).eventually (by simp)
  have hfInverse := hinverseTendsto.eventually hfAround
  have hpulledCorner : ∀ᶠ q in nhds 0,
      q.2 = 0 → q.1.1.2 * q.1.2 = 0 →
        pulled q = 0 ∧ fderiv ℝ pulled q = 0 := by
    filter_upwards [hright, hprimaryInverse, hoppositeInverse,
      hcornerInverse, hfInverse, hinverseAround] with
      q hq hp hs hc hfd hinvd
    intro hz ht
    have hpzero : primary (inverse q) = 0 := by
      rw [hp, hq, hz]
    have hszero : opposite (inverse q) = 0 := by
      rw [hs, hq, ht, hpzero]
      ring
    have hj := hc hpzero hszero
    constructor
    · exact hj.1
    · have hcomp := fderiv_comp q
          (hfd.differentiableAt (by norm_num))
          (hinvd.differentiableAt (by norm_num))
      have hfun : pulled = f ∘ inverse := rfl
      rw [hfun, hcomp, hj.2]
      exact ContinuousLinearMap.zero_comp _
  let axisV : P × ℝ → Coord := fun pu ↦ ((pu, 0), 0)
  let axisU : P × ℝ → Coord := fun pv ↦ (((pv.1, 0), pv.2), 0)
  have haxisVT : Tendsto axisV (nhds 0) (nhds 0) := by
    have h : ContinuousAt axisV 0 := by
      dsimp only [axisV]
      fun_prop
    have hzero : axisV 0 = (0 : Coord) := by
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext <;> simp [axisV]
        · simp [axisV]
      · simp [axisV]
    rw [← hzero]
    exact h.tendsto
  have haxisUT : Tendsto axisU (nhds 0) (nhds 0) := by
    have h : ContinuousAt axisU 0 := by
      dsimp only [axisU]
      fun_prop
    have hzero : axisU 0 = (0 : Coord) := by
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext <;> simp [axisU]
        · simp [axisU]
      · simp [axisU]
    rw [← hzero]
    exact h.tendsto
  have hjetV : ∀ᶠ pu in nhds (0 : P × ℝ),
      pulled ((pu, 0), 0) = 0 ∧
        fderiv ℝ pulled ((pu, 0), 0) = 0 := by
    have h := haxisVT.eventually hpulledCorner
    filter_upwards [h] with pu hpu
    exact hpu rfl (by
      change pu.2 * 0 = 0
      ring)
  have hjetU : ∀ᶠ pv in nhds (0 : P × ℝ),
      pulled (((pv.1, 0), pv.2), 0) = 0 ∧
        fderiv ℝ pulled (((pv.1, 0), pv.2), 0) = 0 := by
    have h := haxisUT.eventually hpulledCorner
    filter_upwards [h] with pv hpv
    exact hpv rfl (by
      change 0 * pv.2 = 0
      ring)
  have hvalueV : ∀ᶠ pu in nhds (0 : P × ℝ),
      pulled ((pu, 0), 0) = 0 := hjetV.mono fun _ h ↦ h.1
  have hvalueU : ∀ᶠ pv in nhds (0 : P × ℝ),
      pulled (((pv.1, 0), pv.2), 0) = 0 := hjetU.mono fun _ h ↦ h.1
  let face : (P × ℝ) × ℝ → ℝ := fun q ↦ pulled (q, 0)
  have hpulledAround : ∀ᶠ q in nhds 0, ContDiffAt ℝ 1 pulled q :=
    (hpulledSmooth.of_le (by norm_num)).eventually (by simp)
  have hlinearV : ∀ᶠ pu in nhds (0 : P × ℝ),
      fderiv ℝ face (pu, 0) (0, 1) = 0 := by
    have hsmooth := haxisVT.eventually hpulledAround
    filter_upwards [hjetV, hsmooth] with pu hjet hsmooth
    let insert : (P × ℝ) × ℝ → Coord := fun q ↦ (q, 0)
    have hinsert : DifferentiableAt ℝ insert (pu, 0) := by
      dsimp only [insert]
      fun_prop
    have hcomp := fderiv_comp (pu, (0 : ℝ))
      (by simpa only [axisV] using hsmooth.differentiableAt (by norm_num))
      hinsert
    have hfun : face = pulled ∘ insert := rfl
    rw [hfun, hcomp, hjet.2]
    rfl
  have hlinearU : ∀ᶠ pv in nhds (0 : P × ℝ),
      fderiv ℝ face ((pv.1, 0), pv.2) ((0, 1), 0) = 0 := by
    have hsmooth := haxisUT.eventually hpulledAround
    filter_upwards [hjetU, hsmooth] with pv hjet hsmooth
    let insert : (P × ℝ) × ℝ → Coord := fun q ↦ (q, 0)
    have hinsert : DifferentiableAt ℝ insert ((pv.1, 0), pv.2) := by
      dsimp only [insert]
      fun_prop
    have hcomp := fderiv_comp ((pv.1, 0), pv.2)
      (by simpa only [axisU] using hsmooth.differentiableAt (by norm_num))
      hinsert
    have hfun : face = pulled ∘ insert := rfl
    rw [hfun, hcomp, hjet.2]
    rfl
  have hprimaryV : ∀ᶠ pu in nhds (0 : P × ℝ),
      fderiv ℝ pulled ((pu, 0), 0) (0, 1) = 0 :=
    hjetV.mono fun _ h ↦ by rw [h.2]; rfl
  have hprimaryU : ∀ᶠ pv in nhds (0 : P × ℝ),
      fderiv ℝ pulled (((pv.1, 0), pv.2), 0) (0, 1) = 0 :=
    hjetU.mono fun _ h ↦ by rw [h.2]; rfl
  obtain ⟨q₀, q₁, q₂, hq₀, hq₁, hq₂, hdecomp⟩ :=
    exists_contDiffAt_normalCrossing_pair_sq_decomposition_of_face_axis_jets
      (P := P) (n := 4) hpulledSmooth hvalueV hlinearV hvalueU
        hlinearU hprimaryV hprimaryU
  let crossing : E → ℝ := fun x ↦
    (chart x).1.1.2 * (chart x).1.2
  let a₀ : E → ℝ := fun x ↦ q₀ (chart x)
  let b₀ : E → ℝ := fun x ↦ q₁ (chart x)
  let c₀ : E → ℝ := fun x ↦ q₂ (chart x)
  have hchartFour : ContDiffAt ℝ 4 chart x₀ :=
    hchart.of_le (by norm_num)
  have ha₀ : ContDiffAt ℝ 4 a₀ x₀ := by
    have hq : ContDiffAt ℝ 4 q₀ (chart x₀) := by
      rw [hchart₀]
      exact hq₀
    exact hq.comp x₀ hchartFour
  have hb₀ : ContDiffAt ℝ 4 b₀ x₀ := by
    have hq : ContDiffAt ℝ 4 q₁ (chart x₀) := by
      rw [hchart₀]
      exact hq₁
    exact hq.comp x₀ hchartFour
  have hc₀ : ContDiffAt ℝ 4 c₀ x₀ := by
    have hq : ContDiffAt ℝ 4 q₂ (chart x₀) := by
      rw [hchart₀]
      exact hq₂
    exact hq.comp x₀ hchartFour
  have hdecompAtChart : ∀ᶠ q in nhds (chart x₀),
      pulled q = q.2 ^ 2 * q₀ q +
        q.2 * (q.1.1.2 * q.1.2) * q₁ q +
        (q.1.1.2 * q.1.2) ^ 2 * q₂ q := by
    rw [hchart₀]
    exact hdecomp
  have hdecompChart :=
    hchart.continuousAt.tendsto.eventually hdecompAtChart
  have hcoordinateDecomp : ∀ᶠ x in nhds x₀,
      f x = primary x ^ 2 * a₀ x +
        primary x * crossing x * b₀ x + crossing x ^ 2 * c₀ x := by
    filter_upwards [hdecompChart, hleft, hprimary] with x hx hix hp
    change f (inverse (chart x)) = _ at hx
    rw [hix] at hx
    simpa only [a₀, b₀, c₀, crossing, hp] using hx
  let unitInv : E → ℝ := fun x ↦ (unit x)⁻¹
  have hunitInv : ContDiffAt ℝ 4 unitInv x₀ := by
    exact hunit.inv hunit₀
  have hunitNe : ∀ᶠ x in nhds x₀, unit x ≠ 0 :=
    hunit.continuousAt.tendsto.eventually (eventually_ne_nhds hunit₀)
  have hinv : ∀ᶠ x in nhds x₀, unitInv x * unit x = 1 := by
    filter_upwards [hunitNe] with x hx
    exact inv_mul_cancel₀ hx
  exact exists_contDiffAt_pair_sq_decomposition_change_opposite
    ha₀ hb₀ hc₀ hunitInv hshear hinv hopposite hcoordinateDecomp

/-- Normal-crossing square division together with the exact horizontal-face
cancellation needed by the direct colon constructor.

Compared with
`exists_contDiffAt_pair_sq_decomposition_of_normalCrossing_chart`, the
passive block has one distinguished scalar coordinate. Straightening the
horizontal amplitude as that coordinate makes the opposite-square
coefficient vanish on the horizontal primary face automatically. -/
theorem
    exists_contDiffAt_pair_sq_decomposition_and_face_of_normalCrossing_chart
    {f primary opposite horizontal : E → ℝ} {x₀ : E}
    {chart : E → (((P × ℝ) × ℝ) × ℝ) × ℝ}
    {chart' : E ≃L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ}
    {unit shear : E → ℝ}
    (hchart : ContDiffAt ℝ 8 chart x₀)
    (hchart' : HasFDerivAt chart
      (chart' : E →L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ) x₀)
    (hchart₀ : chart x₀ = 0)
    (hf : ContDiffAt ℝ 8 f x₀)
    (hunit : ContDiffAt ℝ 4 unit x₀)
    (hshear : ContDiffAt ℝ 4 shear x₀)
    (hunit₀ : unit x₀ ≠ 0)
    (hhorizontal : ∀ᶠ x in nhds x₀,
      horizontal x = (chart x).1.1.1.2)
    (hprimary : ∀ᶠ x in nhds x₀,
      primary x = (chart x).2)
    (hopposite : ∀ᶠ x in nhds x₀,
      opposite x = unit x * ((chart x).1.1.2 * (chart x).1.2) +
        primary x * shear x)
    (hcorner : ∀ᶠ x in nhds x₀,
      primary x = 0 → opposite x = 0 →
        f x = 0 ∧ fderiv ℝ f x = 0)
    (hface : ∀ᶠ x in nhds x₀,
      horizontal x = 0 → primary x = 0 → f x = 0) :
    ∃ quad cross residual : E → ℝ,
      ContDiffAt ℝ 4 quad x₀ ∧
      ContDiffAt ℝ 4 cross x₀ ∧
      ContDiffAt ℝ 4 residual x₀ ∧
      (∀ᶠ x in nhds x₀,
        f x = primary x ^ 2 * quad x +
          primary x * opposite x * cross x +
          opposite x ^ 2 * residual x) ∧
      ∀ᶠ x in nhds x₀,
        horizontal x = 0 → primary x = 0 → residual x = 0 := by
  obtain ⟨quad, cross, residual, hquad, hcross, hresidual, hdecomp⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_normalCrossing_chart
      (P := P × ℝ) hchart hchart' hchart₀ hf hunit hshear hunit₀
        hprimary hopposite hcorner
  have hfaceResidual :=
    eventually_residual_eq_zero_on_horizontal_primary_face_of_normalCrossing_chart
      (P := P) (f := f) (primary := primary) (opposite := opposite)
        (horizontal := horizontal) (residual := residual) (unit := unit)
          (shear := shear) (quad := quad) (cross := cross)
            (hchart.of_le (by norm_num)) hchart' hchart₀ hresidual hunit
              hunit₀ hhorizontal hprimary hopposite hface hdecomp
  exact ⟨quad, cross, residual, hquad, hcross, hresidual,
    hdecomp, hfaceResidual⟩

/-- Structure-valued convenience form of the preceding theorem. -/
theorem HorizontalNormalCrossingChartData.exists_pair_sq_decomposition_and_face
    {f primary opposite horizontal : E → ℝ} {x₀ : E}
    (d : HorizontalNormalCrossingChartData
      (P := P) primary opposite horizontal x₀)
    (hf : ContDiffAt ℝ 8 f x₀)
    (hcorner : ∀ᶠ x in nhds x₀,
      primary x = 0 → opposite x = 0 →
        f x = 0 ∧ fderiv ℝ f x = 0)
    (hface : ∀ᶠ x in nhds x₀,
      horizontal x = 0 → primary x = 0 → f x = 0) :
    ∃ quad cross residual : E → ℝ,
      ContDiffAt ℝ 4 quad x₀ ∧
      ContDiffAt ℝ 4 cross x₀ ∧
      ContDiffAt ℝ 4 residual x₀ ∧
      (∀ᶠ x in nhds x₀,
        f x = primary x ^ 2 * quad x +
          primary x * opposite x * cross x +
          opposite x ^ 2 * residual x) ∧
      ∀ᶠ x in nhds x₀,
        horizontal x = 0 → primary x = 0 → residual x = 0 := by
  exact
    exists_contDiffAt_pair_sq_decomposition_and_face_of_normalCrossing_chart
      d.chart_contDiffAt d.chart_hasFDerivAt d.chart_base hf
        d.unit_contDiffAt d.shear_contDiffAt d.unit_ne d.horizontal_eq
          d.primary_eq d.opposite_eq hcorner hface

end

end ProofProject
