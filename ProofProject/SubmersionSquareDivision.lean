module

public import ProofProject.SmoothHadamardRegularDivision
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


/-!
# Square division in a local submersion coordinate

This packages the inverse-function/Hadamard argument used when a smooth
scalar normal is one coordinate of a local chart.  If a function and its
full first derivative vanish on the zero-normal sheet, then the function is
locally the square of that normal times a continuous coefficient.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Local square division after completing a scalar normal to a smooth
coordinate chart.  The hypothesis on the zero sheet asks for vanishing of
both the value and the full Fréchet derivative; consequently no preferred
normal vector has to be chosen in the statement. -/
theorem exists_continuousAt_sq_factor_of_submersion_chart
    {chart : E → P × ℝ} {f : E → ℝ} {x₀ : E}
    {chart' : E ≃L[ℝ] P × ℝ}
    (hchart : ContDiffAt ℝ 2 chart x₀)
    (hchart' : HasFDerivAt chart (chart' : E →L[ℝ] P × ℝ) x₀)
    (hbase : (chart x₀).2 = 0)
    (hf : ContDiffAt ℝ 2 f x₀)
    (hzero : ∀ᶠ x in nhds x₀,
      (chart x).2 = 0 → f x = 0 ∧ fderiv ℝ f x = 0) :
    ∃ q : E → ℝ,
      ContinuousAt q x₀ ∧
      ∀ᶠ x in nhds x₀, f x = (chart x).2 ^ 2 * q x := by
  have htwo : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : P × ℝ → E :=
    hchart.localInverse hchart' htwo
  let p₀ : P := (chart x₀).1
  let pulled : P × ℝ → ℝ := fun p ↦ f (inverse p)
  have hbasePair : (p₀, (0 : ℝ)) = chart x₀ := by
    apply Prod.ext
    · rfl
    · simpa [p₀] using hbase.symm
  have hinverseBase : inverse (chart x₀) = x₀ := by
    dsimp only [inverse]
    exact hchart.localInverse_apply_image hchart' htwo
  have hinverseSmooth : ContDiffAt ℝ 2 inverse (chart x₀) := by
    dsimp only [inverse]
    exact hchart.to_localInverse hchart' htwo
  have hpulledSmooth : ContDiffAt ℝ 2 pulled (p₀, 0) := by
    have hf' : ContDiffAt ℝ 2 f (inverse (chart x₀)) := by
      simpa only [hinverseBase] using hf
    have hcomp : ContDiffAt ℝ 2 (fun p ↦ f (inverse p)) (chart x₀) :=
      hf'.comp (chart x₀) hinverseSmooth
    simpa only [pulled, hbasePair] using hcomp
  have hstrict := hchart.hasStrictFDerivAt' hchart' htwo
  have hright : ∀ᶠ p in nhds (chart x₀),
      chart (inverse p) = p := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_right_inverse
  have hleft : ∀ᶠ x in nhds x₀,
      inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseTendsto : Tendsto inverse (nhds (chart x₀)) (nhds x₀) :=
    by simpa only [hinverseBase] using hinverseSmooth.continuousAt.tendsto
  have hzeroInverse : ∀ᶠ p in nhds (chart x₀),
      (chart (inverse p)).2 = 0 →
        f (inverse p) = 0 ∧ fderiv ℝ f (inverse p) = 0 :=
    hinverseTendsto hzero
  have hfAround : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 2 f x :=
    hf.eventually (by simp)
  have hfInverse : ∀ᶠ p in nhds (chart x₀),
      ContDiffAt ℝ 2 f (inverse p) :=
    hinverseTendsto hfAround
  have hinverseAround : ∀ᶠ p in nhds (chart x₀),
      ContDiffAt ℝ 2 inverse p :=
    hinverseSmooth.eventually (by simp)
  let insertZero : P → P × ℝ := fun p ↦ (p, 0)
  have hinsert : Tendsto insertZero (nhds p₀) (nhds (chart x₀)) := by
    have hc : ContinuousAt insertZero p₀ := by
      dsimp only [insertZero]
      fun_prop
    change Tendsto insertZero (nhds p₀) (nhds (insertZero p₀)) at hc
    rw [show insertZero p₀ = chart x₀ by
      simpa only [insertZero] using hbasePair] at hc
    exact hc
  have hface : ∀ᶠ p in nhds p₀, pulled (p, 0) = 0 := by
    have hr := hinsert hright
    have hz := hinsert hzeroInverse
    filter_upwards [hr, hz] with p hp hzp
    have hnormal : (chart (inverse (p, 0))).2 = 0 := by
      rw [hp]
    exact (hzp hnormal).1
  have hlinear : ∀ᶠ p in nhds p₀,
      fderiv ℝ pulled (p, 0) (0, 1) = 0 := by
    have hr := hinsert hright
    have hz := hinsert hzeroInverse
    have hfi : ∀ᶠ p in nhds p₀,
        ContDiffAt ℝ 2 f (inverse (p, 0)) := by
      simpa only [insertZero] using hinsert.eventually hfInverse
    have hini : ∀ᶠ p in nhds p₀,
        ContDiffAt ℝ 2 inverse (p, 0) := by
      simpa only [insertZero] using hinsert.eventually hinverseAround
    filter_upwards [hr, hz, hfi, hini] with p hp hzp hfp hip
    have hnormal : (chart (inverse (p, 0))).2 = 0 := by
      rw [hp]
    have hdf : fderiv ℝ f (inverse (p, 0)) = 0 := (hzp hnormal).2
    have hcomp := fderiv_comp (p, (0 : ℝ))
      (hfp.differentiableAt (by norm_num))
      (hip.differentiableAt (by norm_num))
    have hfun : pulled = f ∘ inverse := by rfl
    rw [hfun, hcomp, hdf]
    simp
  obtain ⟨coefficient, hcoefficient, hfactor⟩ :=
    exists_continuousAt_sq_factor_last hpulledSmooth hface hlinear
  let q : E → ℝ := fun x ↦ coefficient (chart x)
  have hcoefficient' : ContinuousAt coefficient (chart x₀) := by
    simpa only [hbasePair] using hcoefficient
  have hq : ContinuousAt q x₀ := by
    exact hcoefficient'.comp hchart.continuousAt
  refine ⟨q, hq, ?_⟩
  have hfactor' : ∀ᶠ p in nhds (chart x₀),
      pulled p = p.2 ^ 2 * coefficient p := by
    simpa only [hbasePair, smul_eq_mul] using hfactor
  have hfactorChart : ∀ᶠ x in nhds x₀,
      pulled (chart x) = (chart x).2 ^ 2 * coefficient (chart x) :=
    hchart.continuousAt.tendsto hfactor'
  filter_upwards [hfactorChart, hleft] with x hx hinv
  change f x = (chart x).2 ^ 2 * coefficient (chart x)
  dsimp only [pulled] at hx
  rw [hinv] at hx
  exact hx

/-- The value of a continuous square quotient at the base is the explicit
second-order Hadamard coefficient in every normalized transverse
direction.  This is the uniqueness bridge between a multidimensional
submersion division and a one-dimensional curvature computation. -/
theorem sq_factor_coefficient_at_base
    {normal f q : E → ℝ} {x₀ v : E}
    [FiniteDimensional ℝ E]
    (hnormal : ContDiffAt ℝ 2 normal x₀)
    (hnormal0 : normal x₀ = 0)
    (hv : fderiv ℝ normal x₀ v = 1)
    (hf : ContDiffAt ℝ 2 f x₀)
    (hf0 : f x₀ = 0)
    (hfv : fderiv ℝ f x₀ v = 0)
    (hq : ContinuousAt q x₀)
    (hfactor : ∀ᶠ x in nhds x₀,
      f x = normal x ^ 2 * q x) :
    q x₀ = secondOrderHadamardCoefficient f x₀ v 0 := by
  let line : ℝ → E := fun s ↦ x₀ + s • v
  let g : ℝ → ℝ := fun s ↦ normal (line s)
  let coefficient : ℝ → ℝ := fun s ↦
    secondOrderHadamardCoefficient f x₀ v s
  have hline0 : line 0 = x₀ := by simp [line]
  have hlineDeriv : HasDerivAt line v 0 := by
    convert ((hasDerivAt_const (0 : ℝ) x₀).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const v)) using 1
    simp
  have hgDeriv : HasDerivAt g 1 0 := by
    have hnFD : HasFDerivAt normal (fderiv ℝ normal x₀) x₀ :=
      (hnormal.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hnFD.comp_hasDerivAt_of_eq 0 hlineDeriv hline0.symm
    rw [hv] at hcomp
    change HasDerivAt (normal ∘ line) 1 0
    exact hcomp
  have hg0 : g 0 = 0 := by simp [g, hline0, hnormal0]
  have hslope : Tendsto (fun s ↦ g s / s)
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa only [slope, zero_add, sub_zero, hg0, div_eq_mul_inv,
      inv_smul_smul₀, one_smul, smul_eq_mul, mul_comm] using
      hgDeriv.tendsto_slope_zero
  have hcoefficient : ContinuousAt coefficient 0 := by
    have hjoint := continuousAt_secondOrderHadamardCoefficient_zero
      (f := f) (x := x₀) (e := v) hf
    have hembed : ContinuousAt (fun s : ℝ ↦ (x₀, s)) 0 := by fun_prop
    simpa only [coefficient] using ContinuousAt.comp'
      (f := fun s : ℝ ↦ (x₀, s))
      (g := fun p : E × ℝ ↦
        secondOrderHadamardCoefficient f p.1 v p.2)
      hjoint hembed
  have hlineContinuous : Tendsto line (nhds 0) (nhds x₀) := by
    simpa only [hline0] using hlineDeriv.continuousAt.tendsto
  have hfactorLine : ∀ᶠ s : ℝ in nhds 0,
      f (line s) = g s ^ 2 * q (line s) := by
    filter_upwards [hlineContinuous hfactor] with s hs
    change f (line s) = normal (line s) ^ 2 * q (line s) at hs
    simpa only [g] using hs
  have hsmooth : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 2 f x :=
    hf.eventually (by simp)
  have hsegments : ∀ᶠ s : ℝ in nhds (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 f (x₀ + t • (s • v)) := by
    let path : ℝ × ℝ → E := fun p ↦ x₀ + p.2 • (p.1 • v)
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hpath : ContinuousAt path ((0 : ℝ), t) := by
      dsimp only [path]
      fun_prop
    have hpathZero : path ((0 : ℝ), t) = x₀ := by simp [path]
    change Tendsto path (nhds ((0 : ℝ), t))
      (nhds (path ((0 : ℝ), t))) at hpath
    rw [hpathZero] at hpath
    filter_upwards [hpath hsmooth] with p hp
    exact hp
  have hTaylor : ∀ᶠ s : ℝ in nhds 0,
      f (line s) = s ^ 2 * coefficient s := by
    filter_upwards [hsegments] with s hs
    have ht := map_add_smul_eq_sq_smul_secondOrderHadamard
      (f := f) (x := x₀) (e := v) (a := s) hs hf0 hfv
    simpa only [line, coefficient, smul_eq_mul] using ht
  have hquotient : ∀ᶠ s in nhdsWithin 0 {0}ᶜ,
      q (line s) = coefficient s / (g s / s) ^ 2 := by
    have hslopeNe : ∀ᶠ s in nhdsWithin 0 {0}ᶜ, g s / s ≠ 0 :=
      hslope.eventually (eventually_ne_nhds (by norm_num : (1 : ℝ) ≠ 0))
    filter_upwards [hfactorLine.filter_mono inf_le_left,
      hTaylor.filter_mono inf_le_left, hslopeNe,
      self_mem_nhdsWithin] with s hfac htay hslope_ne hsne
    have hs0 : s ≠ 0 := hsne
    have hg_ne : g s ≠ 0 := by
      intro hgzero
      apply hslope_ne
      simp [hgzero]
    rw [htay] at hfac
    field_simp [hs0, hg_ne] at hfac ⊢
    nlinarith
  have hquotientTendsto :=
    (hcoefficient.tendsto.mono_left inf_le_left).div
      (hslope.pow 2) (by norm_num)
  have hqLineTendsto : Tendsto (fun s ↦ q (line s))
      (nhdsWithin 0 {0}ᶜ) (nhds (q x₀)) :=
    (hq.tendsto.comp hlineContinuous).mono_left inf_le_left
  have heq : (fun s ↦ q (line s)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (coefficient / (fun s ↦ (g s / s) ^ 2)) := by
    filter_upwards [hquotient] with s hs
    exact hs
  have hqLineTendsto' := hquotientTendsto.congr' heq.symm
  have hbase := tendsto_nhds_unique hqLineTendsto hqLineTendsto'
  simpa only [coefficient, one_pow, div_one] using hbase

/-- A scalar submersion supplies its own local product chart.  The vector
`v` is a normalized transverse direction: the derivative of `normal` on
`v` is one.  This formulation avoids making a noncanonical choice of a
complement in callers. -/
theorem exists_continuousAt_sq_factor_of_scalar_submersion
    {normal f : E → ℝ} {x₀ v : E}
    [FiniteDimensional ℝ E]
    (hnormal : ContDiffAt ℝ 2 normal x₀)
    (hnormal0 : normal x₀ = 0)
    (hv : fderiv ℝ normal x₀ v = 1)
    (hf : ContDiffAt ℝ 2 f x₀)
    (hzero : ∀ᶠ x in nhds x₀,
      normal x = 0 → f x = 0 ∧ fderiv ℝ f x = 0) :
    ∃ q : E → ℝ,
      ContinuousAt q x₀ ∧
      ∀ᶠ x in nhds x₀, f x = normal x ^ 2 * q x := by
  let L : E →L[ℝ] ℝ := fderiv ℝ normal x₀
  have hLv : L v = 1 := by simpa only [L] using hv
  let projectionAmbient : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E - L.smulRight v
  have hprojectionKernel : ∀ x : E,
      projectionAmbient x ∈ LinearMap.ker L.toLinearMap := by
    intro x
    change L (projectionAmbient x) = 0
    simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      map_sub, map_smul, hLv, smul_eq_mul, mul_one, sub_self]
  let projection : E →L[ℝ] LinearMap.ker L.toLinearMap :=
    projectionAmbient.codRestrict (LinearMap.ker L.toLinearMap) hprojectionKernel
  let split : E →L[ℝ] LinearMap.ker L.toLinearMap × ℝ :=
    projection.prod L
  have hsplit_injective : Function.Injective split := by
    intro x y hxy
    have hproj : projection x = projection y := congrArg Prod.fst hxy
    have hL : L x = L y := congrArg Prod.snd hxy
    have hambient : projectionAmbient x = projectionAmbient y := by
      exact Subtype.ext_iff.mp hproj
    dsimp only [projectionAmbient] at hambient
    simp only [ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply] at hambient
    rw [hL] at hambient
    exact sub_left_injective hambient
  have hsplit_surjective : Function.Surjective split := by
    rintro ⟨p, a⟩
    refine ⟨(p : E) + a • v, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change projectionAmbient ((p : E) + a • v) = (p : E)
      have hp : L (p : E) = 0 := p.property
      simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        map_add, map_smul, hp, hLv, zero_add, smul_eq_mul, mul_one]
      module
    · change L ((p : E) + a • v) = a
      have hp : L (p : E) = 0 := p.property
      rw [map_add, map_smul, hp, hLv]
      simp
  let splitEquiv : E ≃ₗ[ℝ] LinearMap.ker L.toLinearMap × ℝ :=
    LinearEquiv.ofBijective split.toLinearMap
      ⟨hsplit_injective, hsplit_surjective⟩
  let splitCLE : E ≃L[ℝ] LinearMap.ker L.toLinearMap × ℝ :=
    splitEquiv.toContinuousLinearEquiv
  let chart : E → LinearMap.ker L.toLinearMap × ℝ := fun x =>
    (projection (x - x₀), normal x)
  have hnormalDeriv : HasFDerivAt normal L x₀ := by
    exact hnormal.differentiableAt (by norm_num) |>.hasFDerivAt
  have hprojectionDeriv :
      HasFDerivAt (fun x : E => projection (x - x₀)) projection x₀ := by
    exact projection.hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).sub_const x₀)
  have hchartDeriv : HasFDerivAt chart split x₀ := by
    exact hprojectionDeriv.prodMk hnormalDeriv
  have hsplitCLE :
      (splitCLE : E →L[ℝ] LinearMap.ker L.toLinearMap × ℝ) = split := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hchartDeriv' : HasFDerivAt chart
      (splitCLE : E →L[ℝ] LinearMap.ker L.toLinearMap × ℝ) x₀ := by
    simpa only [hsplitCLE] using hchartDeriv
  have hchartSmooth : ContDiffAt ℝ 2 chart x₀ := by
    dsimp only [chart]
    apply ContDiffAt.prodMk
    · fun_prop
    · exact hnormal
  have hchartBase : (chart x₀).2 = 0 := by
    simpa only [chart] using hnormal0
  exact exists_continuousAt_sq_factor_of_submersion_chart
    hchartSmooth hchartDeriv' hchartBase hf hzero

/-- A negative normalized transverse half-second coefficient controls the
sign on a full neighborhood, not just on the chosen transverse line. -/
theorem eventually_nonpos_of_scalar_submersion_sq_factor
    {normal f : E → ℝ} {x₀ v : E}
    [FiniteDimensional ℝ E]
    (hnormal : ContDiffAt ℝ 2 normal x₀)
    (hnormal0 : normal x₀ = 0)
    (hv : fderiv ℝ normal x₀ v = 1)
    (hf : ContDiffAt ℝ 2 f x₀)
    (hzero : ∀ᶠ x in nhds x₀,
      normal x = 0 → f x = 0 ∧ fderiv ℝ f x = 0)
    (hcoefficientNeg :
      secondOrderHadamardCoefficient f x₀ v 0 < 0) :
    ∀ᶠ x in nhds x₀, f x ≤ 0 := by
  obtain ⟨q, hq, hfactor⟩ :=
    exists_continuousAt_sq_factor_of_scalar_submersion
      hnormal hnormal0 hv hf hzero
  have hbase : f x₀ = 0 ∧ fderiv ℝ f x₀ = 0 :=
    hzero.self_of_nhds hnormal0
  have hqBase : q x₀ = secondOrderHadamardCoefficient f x₀ v 0 :=
    sq_factor_coefficient_at_base hnormal hnormal0 hv hf hbase.1
      (by rw [hbase.2]; simp) hq hfactor
  have hqNeg : q x₀ < 0 := by
    rw [hqBase]
    exact hcoefficientNeg
  have hqNegEventually : ∀ᶠ x in nhds x₀, q x < 0 :=
    hq.tendsto.eventually (eventually_lt_nhds hqNeg)
  filter_upwards [hfactor, hqNegEventually] with x hfx hqx
  rw [hfx]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hqx.le

/-! ## Normalizing a nonzero conormal on the probability hyperplane -/

/-- A nonzero linear functional which kills the radial probability vector
has a unit-normalized vector tangent to the probability hyperplane.  This
is the linear-algebra adapter used to feed a scalar normal into the local
submersion theorem without choosing coordinates on the simplex. -/
theorem exists_probabilityTangent_apply_eq_one_of_ne_zero
    {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (L : (ι → ℝ) →L[ℝ] ℝ)
    (hsum : ∑ i, w i = 1)
    (hradial : L w = 0)
    (hne : L ≠ 0) :
    ∃ z : ι → ℝ, (∑ i, z i = 0) ∧ L z = 1 := by
  have hex : ∃ x : ι → ℝ, L x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    ext x
    simpa using h x
  obtain ⟨x, hx⟩ := hex
  let c : ℝ := ∑ i, x i
  let y : ι → ℝ := x - c • w
  have hysum : ∑ i, y i = 0 := by
    dsimp only [y, c]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hsum]
    ring
  have hLy : L y = L x := by
    dsimp only [y]
    rw [map_sub, map_smul, hradial, smul_zero, sub_zero]
  refine ⟨(L x)⁻¹ • y, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hysum, mul_zero]
  · rw [map_smul, hLy]
    simpa [smul_eq_mul] using inv_mul_cancel₀ hx

end

end ProofProject
