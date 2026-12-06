module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import ProofProject.EvenQuadraticBound

@[expose] public section


/-!
# Exact smooth Hadamard coefficients

This module gives the integral second-order Hadamard coefficient along a
distinguished real direction. Unlike an estimate-only Taylor theorem, the
result is an exact factorization and the coefficient is an explicit
kernel-checked interval integral.
-/

namespace ProofProject

noncomputable section

open scoped Interval

set_option maxHeartbeats 2400000

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integral second-order coefficient along `e`, based at `x`, evaluated at
signed amplitude `a`. -/
def secondOrderHadamardCoefficient
    (f : E → F) (x e : E) (a : ℝ) : F :=
  ∫ t in 0..1, (1 - t) •
    iteratedFDeriv ℝ 2 f (x + t • (a • e)) (fun _ ↦ e)

/-- Exact second-order Taylor/Hadamard identity in one distinguished
direction. -/
theorem map_add_smul_eq_secondOrderHadamard
    {f : E → F} {x e : E} {a : ℝ}
    (hf : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      ContDiffAt ℝ 2 f (x + t • (a • e))) :
    f (x + a • e) =
      f x + a • (fderiv ℝ f x e) +
        a ^ 2 • secondOrderHadamardCoefficient f x e a := by
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := x) (y := a • e) (n := 1) hf
  simpa [secondOrderHadamardCoefficient, Finset.sum_range_succ,
    map_smul, ContinuousMultilinearMap.map_smul_univ, smul_smul,
    mul_comm, ← intervalIntegral.integral_smul] using hTaylor

/-- If the constant and linear terms vanish, the distinguished amplitude
appears as an exact square factor. -/
theorem map_add_smul_eq_sq_smul_secondOrderHadamard
    {f : E → F} {x e : E} {a : ℝ}
    (hf : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      ContDiffAt ℝ 2 f (x + t • (a • e)))
    (hface : f x = 0) (hlinear : fderiv ℝ f x e = 0) :
    f (x + a • e) =
      a ^ 2 • secondOrderHadamardCoefficient f x e a := by
  rw [map_add_smul_eq_secondOrderHadamard hf, hface, hlinear]
  simp

/-- For a globally `C²` map the explicit Hadamard coefficient varies
continuously with both its base point and its amplitude. -/
theorem continuous_secondOrderHadamardCoefficient
    {f : E → F} (hf : ContDiff ℝ 2 f) (e : E) :
    Continuous (fun p : E × ℝ ↦
      secondOrderHadamardCoefficient f p.1 e p.2) := by
  unfold secondOrderHadamardCoefficient
  fun_prop

/-- A finite-order smooth germ on a finite-dimensional real space admits a
globally smooth representative with the same germ.  The proof uses one
compactly supported smooth cutoff strictly inside a neighborhood on which
the original germ is smooth. -/
theorem ContDiffAt.exists_contDiff_eventuallyEq
    [FiniteDimensional ℝ E] {n : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[nhds x] f := by
  have hevent : ∀ᶠ y in nhds x, ContDiffAt ℝ n f y :=
    hf.eventually (by simp)
  rcases mem_nhds_iff.1 hevent with ⟨s, hs, hsopen, hxs⟩
  rcases Metric.isOpen_iff.1 hsopen x hxs with ⟨r, hr, hball⟩
  let bump : ContDiffBump x := {
    rIn := r / 4
    rOut := r / 2
    rIn_pos := div_pos hr (by norm_num)
    rIn_lt_rOut := by linarith }
  let g : E → F := fun y ↦ bump y • f y
  have hclosed : Metric.closedBall x bump.rOut ⊆ s := by
    refine (Metric.closedBall_subset_ball ?_).trans hball
    dsimp [bump]
    linarith
  have hg : ContDiff ℝ n g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ s
    · exact bump.contDiffAt.smul (hs hy)
    · have hySupport : y ∉ tsupport bump := by
        rw [bump.tsupport_eq]
        exact fun hyBall ↦ hy (hclosed hyBall)
      have hbzero : bump =ᶠ[nhds y] (0 : E → ℝ) := by
        rwa [notMem_tsupport_iff_eventuallyEq] at hySupport
      have hgzero : g =ᶠ[nhds y] (0 : E → F) := by
        filter_upwards [hbzero] with z hz
        simp [g, hz]
      exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hgzero
  refine ⟨g, hg, ?_⟩
  filter_upwards [bump.eventuallyEq_one] with y hy
  simp [g, hy]

/-- Local continuity of the explicit coefficient at zero amplitude.  A
global smooth representative of the germ is used only inside the proof; the
compact interval `0 ≤ t ≤ 1` supplies one common neighborhood on which all
line segments see the same representative. -/
theorem continuousAt_secondOrderHadamardCoefficient_zero
    [FiniteDimensional ℝ E]
    {f : E → F} {x e : E} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fun p : E × ℝ ↦
      secondOrderHadamardCoefficient f p.1 e p.2) (x, 0) := by
  obtain ⟨g, hg, hgf⟩ :=
    ProofProject.ContDiffAt.exists_contDiff_eventuallyEq hf
  rcases mem_nhds_iff.1 hgf with ⟨u, hu, huOpen, hxu⟩
  let line : (E × ℝ) × ℝ → E :=
    fun q ↦ q.1.1 + q.2 • (q.1.2 • e)
  have hline : ∀ᶠ p : E × ℝ in nhds (x, 0),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, line (p, t) ∈ u := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont : ContinuousAt line ((x, 0), t) := by
      dsimp [line]
      fun_prop
    have hmem0 : line ((x, 0), t) ∈ u := by
      simpa [line] using hxu
    exact hcont (huOpen.mem_nhds hmem0)
  have hcoeff :
      (fun p : E × ℝ ↦
        secondOrderHadamardCoefficient f p.1 e p.2) =ᶠ[nhds (x, 0)]
      (fun p : E × ℝ ↦
        secondOrderHadamardCoefficient g p.1 e p.2) := by
    filter_upwards [hline] with p hp
    unfold secondOrderHadamardCoefficient
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using ht
    have hmem : line (p, t) ∈ u := hp t ht'
    have hlocal : g =ᶠ[nhds (line (p, t))] f :=
      Filter.mem_of_superset (huOpen.mem_nhds hmem) hu
    have hd2 : iteratedFDeriv ℝ 2 g (line (p, t)) =
        iteratedFDeriv ℝ 2 f (line (p, t)) :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ hlocal 2).eq_of_nhds
    change (1 - t) •
        iteratedFDeriv ℝ 2 f (p.1 + t • (p.2 • e)) (fun _ ↦ e) =
      (1 - t) •
        iteratedFDeriv ℝ 2 g (p.1 + t • (p.2 • e)) (fun _ ↦ e)
    rw [← hd2]
  exact (continuous_secondOrderHadamardCoefficient hg e).continuousAt
    |>.congr_of_eventuallyEq hcoeff

section Parameterized

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The exact second-order Hadamard coefficient in the last real coordinate,
with all variables in `P` treated as passive parameters. -/
def parameterizedSecondOrderHadamardCoefficient
    (f : P × ℝ → F) (p : P × ℝ) : F :=
  secondOrderHadamardCoefficient f (p.1, 0) (0, 1) p.2

/-- A `C²` germ gives a continuous parameterized Hadamard coefficient at
the zero section. -/
theorem continuousAt_parameterizedSecondOrderHadamardCoefficient
    {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ 2 f (p₀, 0)) :
    ContinuousAt (parameterizedSecondOrderHadamardCoefficient f) (p₀, 0) := by
  have hcoeff : ContinuousAt
      (fun q : (P × ℝ) × ℝ ↦
        secondOrderHadamardCoefficient f q.1 (0, 1) q.2)
      ((p₀, 0), 0) :=
    continuousAt_secondOrderHadamardCoefficient_zero
      (E := P × ℝ) (x := (p₀, 0)) (e := (0, 1)) hf
  have hembed : ContinuousAt
      (fun p : P × ℝ ↦ ((p.1, (0 : ℝ)), p.2)) (p₀, 0) := by
    fun_prop
  change ContinuousAt
    (fun p : P × ℝ ↦
      secondOrderHadamardCoefficient f (p.1, 0) (0, 1) p.2) (p₀, 0)
  exact ContinuousAt.comp'
    (f := fun p : P × ℝ ↦ ((p.1, (0 : ℝ)), p.2))
    (g := fun q : (P × ℝ) × ℝ ↦
      secondOrderHadamardCoefficient f q.1 (0, 1) q.2)
    hcoeff hembed

/-- Local parameterized Hadamard division.  Vanishing of the constant and
last-coordinate linear terms on the nearby zero section gives an exact
square factor, with a coefficient continuous at the base point. -/
theorem exists_continuousAt_sq_factor_last
    {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ 2 f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0)
    (hlinear : ∀ᶠ p in nhds p₀,
      fderiv ℝ f (p, 0) (0, 1) = 0) :
    ∃ q : P × ℝ → F,
      ContinuousAt q (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0), f p = p.2 ^ 2 • q p := by
  let q := parameterizedSecondOrderHadamardCoefficient f
  refine ⟨q,
    continuousAt_parameterizedSecondOrderHadamardCoefficient hf, ?_⟩
  have hsmooth : ∀ᶠ z in nhds (p₀, 0), ContDiffAt ℝ 2 f z :=
    hf.eventually (by simp)
  let line : ((P × ℝ) × ℝ) → P × ℝ :=
    fun z ↦ (z.1.1, z.2 * z.1.2)
  have hsegments : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 f (line (p, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont : ContinuousAt line (((p₀, 0), t)) := by
      dsimp [line]
      fun_prop
    have hline0 : line ((p₀, 0), t) = (p₀, 0) := by
      simp [line]
    change Filter.Tendsto line (nhds ((p₀, 0), t))
      (nhds (line ((p₀, 0), t))) at hcont
    rw [hline0] at hcont
    exact hcont hsmooth
  have hfst : ContinuousAt (fun p : P × ℝ ↦ p.1) (p₀, 0) := by
    fun_prop
  have hface' : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      f (p.1, 0) = 0 := hfst hface
  have hlinear' : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      fderiv ℝ f (p.1, 0) (0, 1) = 0 := hfst hlinear
  filter_upwards [hsegments, hface', hlinear'] with p hp hfp hlp
  have hTaylor := map_add_smul_eq_sq_smul_secondOrderHadamard
    (f := f) (x := (p.1, 0)) (e := (0, 1)) (a := p.2)
    (by
      intro t ht
      simpa [line, smul_eq_mul] using hp t ht)
    hfp hlp
  simpa [q, parameterizedSecondOrderHadamardCoefficient,
    smul_eq_mul] using hTaylor

/-- Local evenness in the last coordinate kills its complete directional
first derivative all along a nearby zero section. -/
theorem eventually_fderiv_last_eq_zero_of_eventually_even
    {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ 1 f (p₀, 0))
    (heven : (fun p : P × ℝ ↦ f (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] f) :
    ∀ᶠ p in nhds p₀, fderiv ℝ f (p, 0) (0, 1) = 0 := by
  have hsmoothAll : ∀ᶠ z in nhds (p₀, 0), ContDiffAt ℝ 1 f z :=
    hf.eventually (by simp)
  have hinsert : ContinuousAt (fun p : P ↦ (p, (0 : ℝ))) p₀ := by
    fun_prop
  have hsmooth : ∀ᶠ p in nhds p₀, ContDiffAt ℝ 1 f (p, 0) :=
    hinsert hsmoothAll
  rcases mem_nhds_iff.1 heven with ⟨u, hu, huOpen, hbase⟩
  have huZero : ∀ᶠ p in nhds p₀, (p, (0 : ℝ)) ∈ u :=
    hinsert (huOpen.mem_nhds hbase)
  filter_upwards [hsmooth, huZero] with p hfp hpU
  have hinner : HasDerivAt (fun a : ℝ ↦ (p, a)) (0, 1) 0 := by
    have hin : HasFDerivAt
        (ContinuousLinearMap.inr ℝ P ℝ : ℝ → P × ℝ)
        (ContinuousLinearMap.inr ℝ P ℝ) (0 : ℝ) :=
      (ContinuousLinearMap.inr ℝ P ℝ).hasFDerivAt
    have hsum : HasFDerivAt (fun a : ℝ ↦ (p, (0 : ℝ)) + (0, a))
        (ContinuousLinearMap.inr ℝ P ℝ) 0 := by
      simpa using hin.const_add (p, (0 : ℝ))
    simpa using hsum.hasDerivAt
  have hcurve : HasDerivAt (fun a : ℝ ↦ f (p, a))
      (fderiv ℝ f (p, 0) (0, 1)) 0 := by
    have hout := (hfp.differentiableAt (by norm_num)).hasFDerivAt
    simpa [Function.comp_def] using
      (HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hout hinner)
  have hevenCurve : (fun a : ℝ ↦ f (p, -a)) =ᶠ[nhds 0]
      (fun a : ℝ ↦ f (p, a)) := by
    have hvertical : ContinuousAt (fun a : ℝ ↦ (p, a)) 0 := by
      fun_prop
    filter_upwards [hvertical (huOpen.mem_nhds hpU)] with a ha
    exact hu ha
  exact ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
    hcurve hevenCurve

/-- Even face-vanishing form of local parameterized square division. -/
theorem exists_continuousAt_sq_factor_last_of_even_face
    {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ 2 f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0)
    (heven : (fun p : P × ℝ ↦ f (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] f) :
    ∃ q : P × ℝ → F,
      ContinuousAt q (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0), f p = p.2 ^ 2 • q p := by
  exact exists_continuousAt_sq_factor_last hf hface
    (eventually_fderiv_last_eq_zero_of_eventually_even
      (hf.of_le (by norm_num)) heven)

end Parameterized

end

end ProofProject
