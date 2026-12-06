module

public import ProofProject.SmoothPairSubmersionSquareDivision
public import ProofProject.SubmersionSquareDivision

@[expose] public section


/-!
# Intrinsic coefficients of a smooth pair-square germ

This module gives the one-dimensional uniqueness argument which extracts an
opposite-square coefficient from a smooth pair-square decomposition. The
distinguished direction is tangent to the first normal and normalized for the
second normal.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Uniqueness of a continuous square coefficient along one affine line. -/
theorem line_sq_factor_coefficient_at_base
    {f : E → ℝ} {x₀ v : E} {q : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f x₀)
    (hf0 : f x₀ = 0)
    (hfv : fderiv ℝ f x₀ v = 0)
    (hq : ContinuousAt q 0)
    (hfactor : ∀ᶠ s in nhds (0 : ℝ),
      f (x₀ + s • v) = s ^ 2 * q s) :
    q 0 = secondOrderHadamardCoefficient f x₀ v 0 := by
  let line : ℝ → E := fun s ↦ x₀ + s • v
  let pulled : ℝ → ℝ := fun s ↦ f (line s)
  let intrinsic : ℝ → ℝ := fun s ↦
    secondOrderHadamardCoefficient f x₀ v s
  have hline0 : line 0 = x₀ := by simp [line]
  have hline : ContDiffAt ℝ 2 line 0 := by
    dsimp only [line]
    fun_prop
  have hpulled : ContDiffAt ℝ 2 pulled 0 := by
    have hf' : ContDiffAt ℝ 2 f (line 0) := by
      simpa only [hline0] using hf
    exact hf'.comp 0 hline
  have hpulled0 : pulled 0 = 0 := by
    simp [pulled, hline0, hf0]
  have hlineDeriv : HasDerivAt line v 0 := by
    convert ((hasDerivAt_const (0 : ℝ) x₀).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const v)) using 1
    simp
  have hpulledDeriv : HasDerivAt pulled 0 0 := by
    have hfFD : HasFDerivAt f (fderiv ℝ f x₀) x₀ :=
      hf.differentiableAt (by norm_num) |>.hasFDerivAt
    have hcomp := hfFD.comp_hasDerivAt_of_eq 0 hlineDeriv hline0.symm
    rw [hfv] at hcomp
    simpa only [pulled, Function.comp_def] using hcomp
  have hpulledFDeriv : fderiv ℝ pulled 0 (1 : ℝ) = 0 := by
    rw [hpulledDeriv.hasFDerivAt.fderiv]
    simp
  have hidSmooth : ContDiffAt ℝ 2 (fun s : ℝ ↦ s) 0 := by fun_prop
  have hidDeriv : fderiv ℝ (fun s : ℝ ↦ s) 0 (1 : ℝ) = 1 := by simp
  have hqCoefficient :
      q 0 = secondOrderHadamardCoefficient pulled 0 1 0 := by
    apply sq_factor_coefficient_at_base
      (normal := fun s : ℝ ↦ s) (f := pulled) (q := q)
      (x₀ := 0) (v := 1)
    · exact hidSmooth
    · rfl
    · exact hidDeriv
    · exact hpulled
    · exact hpulled0
    · exact hpulledFDeriv
    · exact hq
    · simpa only [pulled, line] using hfactor
  have hintrinsicContinuous : ContinuousAt intrinsic 0 := by
    have hjoint := continuousAt_secondOrderHadamardCoefficient_zero
      (f := f) (x := x₀) (e := v) hf
    have hembed : ContinuousAt (fun s : ℝ ↦ (x₀, s)) 0 := by fun_prop
    simpa only [intrinsic] using ContinuousAt.comp'
      (f := fun s : ℝ ↦ (x₀, s))
      (g := fun p : E × ℝ ↦
        secondOrderHadamardCoefficient f p.1 v p.2)
      hjoint hembed
  have hsmooth : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 2 f x :=
    hf.eventually (by simp)
  let path : ℝ × ℝ → E := fun p ↦ x₀ + p.2 • (p.1 • v)
  have hsegments : ∀ᶠ s : ℝ in nhds (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 f (path (s, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hpath : ContinuousAt path ((0 : ℝ), t) := by
      dsimp only [path]
      fun_prop
    have hpath0 : path ((0 : ℝ), t) = x₀ := by simp [path]
    change Tendsto path (nhds ((0 : ℝ), t))
      (nhds (path ((0 : ℝ), t))) at hpath
    rw [hpath0] at hpath
    exact hpath hsmooth
  have hintrinsicFactor : ∀ᶠ s in nhds (0 : ℝ),
      pulled s = s ^ 2 * intrinsic s := by
    filter_upwards [hsegments] with s hs
    have hTaylor := map_add_smul_eq_sq_smul_secondOrderHadamard
      (f := f) (x := x₀) (e := v) (a := s)
      (by
        intro t ht
        simpa only [path] using hs t ht)
      hf0 hfv
    simpa only [pulled, line, intrinsic, smul_eq_mul] using hTaylor
  have hintrinsicCoefficient :
      intrinsic 0 = secondOrderHadamardCoefficient pulled 0 1 0 := by
    apply sq_factor_coefficient_at_base
      (normal := fun s : ℝ ↦ s) (f := pulled) (q := intrinsic)
      (x₀ := 0) (v := 1)
    · exact hidSmooth
    · rfl
    · exact hidDeriv
    · exact hpulled
    · exact hpulled0
    · exact hpulledFDeriv
    · exact hintrinsicContinuous
    · exact hintrinsicFactor
  exact hqCoefficient.trans hintrinsicCoefficient.symm

/-- In a smooth pair-square factorization, the coefficient of the square of
`normalS` is the intrinsic second-order coefficient in every direction which
is tangent to `normalZ` and normalized for `normalS`. -/
theorem pair_sq_residual_eq_secondOrderHadamardCoefficient
    {normalZ normalS f a b c : E → ℝ} {x₀ v : E}
    (hnormalZ : ContDiffAt ℝ 2 normalZ x₀)
    (hnormalS : ContDiffAt ℝ 2 normalS x₀)
    (hf : ContDiffAt ℝ 2 f x₀)
    (ha : ContDiffAt ℝ 2 a x₀)
    (hb : ContDiffAt ℝ 2 b x₀)
    (hc : ContDiffAt ℝ 2 c x₀)
    (hnormalZ0 : normalZ x₀ = 0)
    (hnormalS0 : normalS x₀ = 0)
    (hZv : fderiv ℝ normalZ x₀ v = 0)
    (hSv : fderiv ℝ normalS x₀ v = 1)
    (hfactor : ∀ᶠ x in nhds x₀,
      f x = normalZ x ^ 2 * a x +
        normalZ x * normalS x * b x + normalS x ^ 2 * c x) :
    c x₀ = secondOrderHadamardCoefficient f x₀ v 0 := by
  let rhs : E → ℝ := fun x ↦ normalZ x ^ 2 * a x +
    normalZ x * normalS x * b x + normalS x ^ 2 * c x
  have hrhs : ContDiffAt ℝ 2 rhs x₀ := by
    dsimp only [rhs]
    fun_prop
  have hf0 : f x₀ = 0 := by
    have hbase := hfactor.self_of_nhds
    simpa [hnormalZ0, hnormalS0] using hbase
  have hfrhs : f =ᶠ[nhds x₀] rhs := by
    filter_upwards [hfactor] with x hx
    exact hx
  have hfderivEq : fderiv ℝ f x₀ = fderiv ℝ rhs x₀ :=
    hfrhs.fderiv_eq
  have hrhsDeriv : fderiv ℝ rhs x₀ v = 0 := by
    have hZ := hnormalZ.differentiableAt (by norm_num)
    have hS := hnormalS.differentiableAt (by norm_num)
    have ha' := ha.differentiableAt (by norm_num)
    have hb' := hb.differentiableAt (by norm_num)
    have hc' := hc.differentiableAt (by norm_num)
    have hderivRaw :=
      (((hZ.hasFDerivAt.pow 2).mul ha'.hasFDerivAt).add
        (((hZ.hasFDerivAt.mul hS.hasFDerivAt).mul hb'.hasFDerivAt))).add
          ((hS.hasFDerivAt.pow 2).mul hc'.hasFDerivAt)
    have hrhsRaw : rhs =
        (fun x ↦ normalZ x ^ 2) * a + normalZ * normalS * b +
          (fun x ↦ normalS x ^ 2) * c := by
      rfl
    change fderiv ℝ rhs x₀ v = 0
    rw [hrhsRaw]
    rw [hderivRaw.fderiv]
    simp [hnormalZ0, hnormalS0]
  have hfv : fderiv ℝ f x₀ v = 0 := by
    rw [hfderivEq]
    exact hrhsDeriv
  let line : ℝ → E := fun s ↦ x₀ + s • v
  let zCoefficient : ℝ → ℝ := fun s ↦
    secondOrderHadamardCoefficient normalZ x₀ v s
  let sCoefficient : ℝ → ℝ := fun s ↦
    secondOrderHadamardCoefficient normalS x₀ v s
  let sSlope : ℝ → ℝ := fun s ↦ 1 + s * sCoefficient s
  let q : ℝ → ℝ := fun s ↦
    s ^ 2 * zCoefficient s ^ 2 * a (line s) +
      s * zCoefficient s * sSlope s * b (line s) +
        sSlope s ^ 2 * c (line s)
  have hline0 : line 0 = x₀ := by simp [line]
  have hzCoefficient : ContinuousAt zCoefficient 0 := by
    have hjoint := continuousAt_secondOrderHadamardCoefficient_zero
      (f := normalZ) (x := x₀) (e := v) hnormalZ
    have hembed : ContinuousAt (fun s : ℝ ↦ (x₀, s)) 0 := by fun_prop
    simpa only [zCoefficient] using ContinuousAt.comp'
      (f := fun s : ℝ ↦ (x₀, s))
      (g := fun p : E × ℝ ↦
        secondOrderHadamardCoefficient normalZ p.1 v p.2)
      hjoint hembed
  have hsCoefficient : ContinuousAt sCoefficient 0 := by
    have hjoint := continuousAt_secondOrderHadamardCoefficient_zero
      (f := normalS) (x := x₀) (e := v) hnormalS
    have hembed : ContinuousAt (fun s : ℝ ↦ (x₀, s)) 0 := by fun_prop
    simpa only [sCoefficient] using ContinuousAt.comp'
      (f := fun s : ℝ ↦ (x₀, s))
      (g := fun p : E × ℝ ↦
        secondOrderHadamardCoefficient normalS p.1 v p.2)
      hjoint hembed
  have hlineContinuous : ContinuousAt line 0 := by
    dsimp only [line]
    fun_prop
  have haLine : ContinuousAt (fun s : ℝ ↦ a (line s)) 0 := by
    have haBase : ContinuousAt a (line 0) := by
      simpa only [hline0] using ha.continuousAt
    exact haBase.comp hlineContinuous
  have hbLine : ContinuousAt (fun s : ℝ ↦ b (line s)) 0 := by
    have hbBase : ContinuousAt b (line 0) := by
      simpa only [hline0] using hb.continuousAt
    exact hbBase.comp hlineContinuous
  have hcLine : ContinuousAt (fun s : ℝ ↦ c (line s)) 0 := by
    have hcBase : ContinuousAt c (line 0) := by
      simpa only [hline0] using hc.continuousAt
    exact hcBase.comp hlineContinuous
  have hsSlope : ContinuousAt sSlope 0 := by
    dsimp only [sSlope]
    exact continuousAt_const.add (continuousAt_id.mul hsCoefficient)
  have hq : ContinuousAt q 0 := by
    dsimp only [q, sSlope]
    exact ((((continuousAt_id.pow 2).mul (hzCoefficient.pow 2)).mul haLine).add
      (((continuousAt_id.mul hzCoefficient).mul hsSlope).mul hbLine)).add
        ((hsSlope.pow 2).mul hcLine)
  have hq0 : q 0 = c x₀ := by
    simp [q, sSlope, line]
  have hZsmooth : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 2 normalZ x :=
    hnormalZ.eventually (by simp)
  have hSsmooth : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 2 normalS x :=
    hnormalS.eventually (by simp)
  let path : ℝ × ℝ → E := fun p ↦ x₀ + p.2 • (p.1 • v)
  have hZsegments : ∀ᶠ s : ℝ in nhds (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 normalZ (path (s, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hpath : ContinuousAt path ((0 : ℝ), t) := by
      dsimp only [path]
      fun_prop
    have hpath0 : path ((0 : ℝ), t) = x₀ := by simp [path]
    change Tendsto path (nhds ((0 : ℝ), t))
      (nhds (path ((0 : ℝ), t))) at hpath
    rw [hpath0] at hpath
    exact hpath hZsmooth
  have hSsegments : ∀ᶠ s : ℝ in nhds (0 : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 normalS (path (s, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hpath : ContinuousAt path ((0 : ℝ), t) := by
      dsimp only [path]
      fun_prop
    have hpath0 : path ((0 : ℝ), t) = x₀ := by simp [path]
    change Tendsto path (nhds ((0 : ℝ), t))
      (nhds (path ((0 : ℝ), t))) at hpath
    rw [hpath0] at hpath
    exact hpath hSsmooth
  have hfactorLine : ∀ᶠ s in nhds (0 : ℝ),
      f (x₀ + s • v) = s ^ 2 * q s := by
    have hlineTendsto : Tendsto line (nhds 0) (nhds x₀) := by
      simpa only [hline0] using hlineContinuous.tendsto
    have hpair := hlineTendsto hfactor
    filter_upwards [hpair, hZsegments, hSsegments] with s hpairS hzS hsS
    have hzTaylor := map_add_smul_eq_secondOrderHadamard
      (f := normalZ) (x := x₀) (e := v) (a := s)
      (by
        intro t ht
        simpa only [path] using hzS t ht)
    have hsTaylor := map_add_smul_eq_secondOrderHadamard
      (f := normalS) (x := x₀) (e := v) (a := s)
      (by
        intro t ht
        simpa only [path] using hsS t ht)
    rw [hnormalZ0, hZv] at hzTaylor
    rw [hnormalS0, hSv] at hsTaylor
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hzTaylor hsTaylor
    change f (line s) = _ at hpairS
    change normalZ (line s) = s ^ 2 * zCoefficient s at hzTaylor
    change normalS (line s) = s + s ^ 2 * sCoefficient s at hsTaylor
    change f (line s) = s ^ 2 * q s
    rw [hpairS, hzTaylor, hsTaylor]
    dsimp only [q, sSlope]
    ring
  rw [← hq0]
  exact line_sq_factor_coefficient_at_base hf hf0 hfv hq hfactorLine

end

end ProofProject
