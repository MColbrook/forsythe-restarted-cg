module

public import ProofProject.AnalyticCoordinateHadamard
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section


/-!
# Constant four-line quadratic remainder rigidity

This module treats the elementary real part of the singular face-division
argument. For the frozen quadratic

`b^2 - (c+d)b + tau*c*d`,

an affine remainder in `b` which vanishes on the real quadric has both
coefficients equal to zero as analytic germs. The proof uses the two
distinct real roots on an open patch of the quadric and analytic
continuation back to the origin.

Convergent analytic Weierstrass division supplies such an affine remainder
for a general analytic dividend.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

set_option maxHeartbeats 4000000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The variables other than the distinguished quadratic variable `b`. -/
abbrev AnalyticFourLineHorizontalFaceBase (P : Type*) :=
  (P × ℝ) × ℝ

/-- Discriminant of `b^2 - (c+d)b + tau*c*d`. -/
def analyticFourLineConstantQuadraticDiscriminant
    (tau : ℝ) (u : AnalyticFourLineHorizontalFaceBase P) : ℝ :=
  (u.1.2 + u.2) ^ 2 - 4 * tau * u.1.2 * u.2

/-- The plus root of the frozen monic quadratic (on the nonnegative
discriminant locus). -/
def analyticFourLineConstantQuadraticRootPlus
    (tau : ℝ) (u : AnalyticFourLineHorizontalFaceBase P) : ℝ :=
  (u.1.2 + u.2 + Real.sqrt
    (analyticFourLineConstantQuadraticDiscriminant tau u)) / 2

/-- The minus root of the frozen monic quadratic (on the nonnegative
discriminant locus). -/
def analyticFourLineConstantQuadraticRootMinus
    (tau : ℝ) (u : AnalyticFourLineHorizontalFaceBase P) : ℝ :=
  (u.1.2 + u.2 - Real.sqrt
    (analyticFourLineConstantQuadraticDiscriminant tau u)) / 2

/-- The frozen four-line quadratic. -/
def analyticFourLineConstantQuadratic
    (tau : ℝ) (x : AnalyticFourLineHorizontalFaceBase P × ℝ) : ℝ :=
  x.2 ^ 2 - (x.1.1.2 + x.1.2) * x.2 +
    tau * x.1.1.2 * x.1.2

@[simp]
theorem analyticFourLineConstantQuadraticDiscriminant_zero (tau : ℝ) :
    analyticFourLineConstantQuadraticDiscriminant tau
      (0 : AnalyticFourLineHorizontalFaceBase P) = 0 := by
  simp [analyticFourLineConstantQuadraticDiscriminant]

@[simp]
theorem analyticFourLineConstantQuadraticRootPlus_zero (tau : ℝ) :
    analyticFourLineConstantQuadraticRootPlus tau
      (0 : AnalyticFourLineHorizontalFaceBase P) = 0 := by
  simp [analyticFourLineConstantQuadraticRootPlus]

@[simp]
theorem analyticFourLineConstantQuadraticRootMinus_zero (tau : ℝ) :
    analyticFourLineConstantQuadraticRootMinus tau
      (0 : AnalyticFourLineHorizontalFaceBase P) = 0 := by
  simp [analyticFourLineConstantQuadraticRootMinus]

theorem continuous_analyticFourLineConstantQuadraticDiscriminant
    (tau : ℝ) :
    Continuous (analyticFourLineConstantQuadraticDiscriminant
      (P := P) tau) := by
  unfold analyticFourLineConstantQuadraticDiscriminant
  fun_prop

theorem continuous_analyticFourLineConstantQuadraticRootPlus
    (tau : ℝ) :
    Continuous (analyticFourLineConstantQuadraticRootPlus
      (P := P) tau) := by
  unfold analyticFourLineConstantQuadraticRootPlus
  unfold analyticFourLineConstantQuadraticDiscriminant
  fun_prop

theorem continuous_analyticFourLineConstantQuadraticRootMinus
    (tau : ℝ) :
    Continuous (analyticFourLineConstantQuadraticRootMinus
      (P := P) tau) := by
  unfold analyticFourLineConstantQuadraticRootMinus
  unfold analyticFourLineConstantQuadraticDiscriminant
  fun_prop

theorem analyticFourLineConstantQuadratic_rootPlus_eq_zero
    (tau : ℝ) (u : AnalyticFourLineHorizontalFaceBase P)
    (hdisc : 0 ≤ analyticFourLineConstantQuadraticDiscriminant tau u) :
    analyticFourLineConstantQuadratic tau
      (u, analyticFourLineConstantQuadraticRootPlus tau u) = 0 := by
  unfold analyticFourLineConstantQuadraticRootPlus
  unfold analyticFourLineConstantQuadratic
  simp only [Prod.fst, Prod.snd]
  have hsqrt := Real.sq_sqrt hdisc
  unfold analyticFourLineConstantQuadraticDiscriminant
  unfold analyticFourLineConstantQuadraticDiscriminant at hsqrt
  nlinarith

theorem analyticFourLineConstantQuadratic_rootMinus_eq_zero
    (tau : ℝ) (u : AnalyticFourLineHorizontalFaceBase P)
    (hdisc : 0 ≤ analyticFourLineConstantQuadraticDiscriminant tau u) :
    analyticFourLineConstantQuadratic tau
      (u, analyticFourLineConstantQuadraticRootMinus tau u) = 0 := by
  unfold analyticFourLineConstantQuadraticRootMinus
  unfold analyticFourLineConstantQuadratic
  simp only [Prod.fst, Prod.snd]
  have hsqrt := Real.sq_sqrt hdisc
  unfold analyticFourLineConstantQuadraticDiscriminant
  unfold analyticFourLineConstantQuadraticDiscriminant at hsqrt
  nlinarith

theorem analyticFourLineConstantQuadratic_rootPlus_sub_rootMinus
    (tau : ℝ) (u : AnalyticFourLineHorizontalFaceBase P) :
    analyticFourLineConstantQuadraticRootPlus tau u -
        analyticFourLineConstantQuadraticRootMinus tau u =
      Real.sqrt (analyticFourLineConstantQuadraticDiscriminant tau u) := by
  unfold analyticFourLineConstantQuadraticRootPlus
  unfold analyticFourLineConstantQuadraticRootMinus
  ring

/-- A useful multivariable form of analytic continuation: if arbitrarily
close points have a whole zero neighbourhood, then the germ at the origin
is zero. -/
theorem AnalyticAt.eventuallyEq_zero_of_arbitrarily_close_local_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : AnalyticAt ℝ f 0)
    (hlocal : ∀ ε : ℝ, 0 < ε →
      ∃ u : E, dist u 0 < ε ∧ f =ᶠ[nhds u] 0) :
    f =ᶠ[nhds 0] 0 := by
  obtain ⟨r, hr, han⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨u, hu, hzero⟩ := hlocal r hr
  have huBall : u ∈ Metric.ball (0 : E) r := by
    simpa [Metric.mem_ball] using hu
  have hEqOn : Set.EqOn f 0 (Metric.ball (0 : E) r) :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      Metric.isPreconnected_ball huBall hzero
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  simpa using hEqOn hx

/-- A ray whose transverse coordinates are `(c,d)=(s,-s)`.  It gives a
strictly positive discriminant whenever `tau>0` and `s≠0`. -/
def analyticFourLinePositiveTauBaseRay (s : ℝ) :
    AnalyticFourLineHorizontalFaceBase P :=
  ((0, s), -s)

/-- A ray whose transverse coordinates are `(c,d)=(s,s)`.  It gives a
strictly positive discriminant whenever `tau≤0` and `s≠0`. -/
def analyticFourLineNonpositiveTauBaseRay (s : ℝ) :
    AnalyticFourLineHorizontalFaceBase P :=
  ((0, s), s)

theorem analyticFourLinePositiveTauBaseRay_tendsto :
    Tendsto (analyticFourLinePositiveTauBaseRay (P := P))
      (nhds 0) (nhds 0) := by
  have h : ContinuousAt
      (analyticFourLinePositiveTauBaseRay (P := P)) 0 := by
    unfold analyticFourLinePositiveTauBaseRay
    fun_prop
  have hzero : analyticFourLinePositiveTauBaseRay (P := P) 0 = 0 := by
    ext <;> simp [analyticFourLinePositiveTauBaseRay]
  change Tendsto (analyticFourLinePositiveTauBaseRay (P := P))
    (nhds 0) (nhds (analyticFourLinePositiveTauBaseRay (P := P) 0)) at h
  simpa only [hzero] using h

theorem analyticFourLineNonpositiveTauBaseRay_tendsto :
    Tendsto (analyticFourLineNonpositiveTauBaseRay (P := P))
      (nhds 0) (nhds 0) := by
  have h : ContinuousAt
      (analyticFourLineNonpositiveTauBaseRay (P := P)) 0 := by
    unfold analyticFourLineNonpositiveTauBaseRay
    fun_prop
  have hzero : analyticFourLineNonpositiveTauBaseRay (P := P) 0 = 0 := by
    ext <;> simp [analyticFourLineNonpositiveTauBaseRay]
  change Tendsto (analyticFourLineNonpositiveTauBaseRay (P := P))
    (nhds 0) (nhds (analyticFourLineNonpositiveTauBaseRay (P := P) 0)) at h
  simpa only [hzero] using h

theorem analyticFourLineConstantQuadraticDiscriminant_positiveTauBaseRay
    {tau s : ℝ} (htau : 0 < tau) (hs : 0 < s) :
    0 < analyticFourLineConstantQuadraticDiscriminant tau
      (analyticFourLinePositiveTauBaseRay (P := P) s) := by
  unfold analyticFourLineConstantQuadraticDiscriminant
  unfold analyticFourLinePositiveTauBaseRay
  simp only [Prod.fst, Prod.snd]
  nlinarith [sq_pos_of_pos hs]

theorem analyticFourLineConstantQuadraticDiscriminant_nonpositiveTauBaseRay
    {tau s : ℝ} (htau : tau ≤ 0) (hs : 0 < s) :
    0 < analyticFourLineConstantQuadraticDiscriminant tau
      (analyticFourLineNonpositiveTauBaseRay (P := P) s) := by
  unfold analyticFourLineConstantQuadraticDiscriminant
  unfold analyticFourLineNonpositiveTauBaseRay
  simp only [Prod.fst, Prod.snd]
  nlinarith [sq_pos_of_pos hs]

/-- A positive-discriminant ray supplies arbitrarily close base points at
which both coefficients of an affine remainder vanish on a neighbourhood.
This is the explicit two-real-sheet calculation. -/
theorem exists_arbitrarily_close_local_affine_remainder_zero_of_discriminant_ray
    (tau : ℝ)
    (r0 r1 : AnalyticFourLineHorizontalFaceBase P → ℝ)
    (hzero : ∀ᶠ x in nhds
        (0 : AnalyticFourLineHorizontalFaceBase P × ℝ),
      analyticFourLineConstantQuadratic tau x = 0 →
        r0 x.1 + x.2 * r1 x.1 = 0)
    (ray : ℝ → AnalyticFourLineHorizontalFaceBase P)
    (hray : Tendsto ray (nhds 0) (nhds 0))
    (hdiscRay : ∀ s : ℝ, 0 < s →
      0 < analyticFourLineConstantQuadraticDiscriminant tau (ray s)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ u : AnalyticFourLineHorizontalFaceBase P,
        dist u 0 < ε ∧ r0 =ᶠ[nhds u] 0 ∧ r1 =ᶠ[nhds u] 0 := by
  intro ε hε
  rcases Metric.mem_nhds_iff.mp hzero with ⟨δ, hδ, hball⟩
  let rootPlus := analyticFourLineConstantQuadraticRootPlus (P := P) tau
  let rootMinus := analyticFourLineConstantQuadraticRootMinus (P := P) tau
  have hrootPlus : Continuous rootPlus :=
    continuous_analyticFourLineConstantQuadraticRootPlus tau
  have hrootMinus : Continuous rootMinus :=
    continuous_analyticFourLineConstantQuadraticRootMinus tau
  have hplusT : Tendsto (fun s ↦ (ray s, rootPlus (ray s)))
      (nhds 0) (nhds 0) := by
    have hrp : Tendsto (fun s ↦ rootPlus (ray s)) (nhds 0) (nhds 0) := by
      have hcomp := hrootPlus.continuousAt.tendsto.comp hray
      have hroot0 : rootPlus 0 = 0 := by
        simp [rootPlus]
      rw [hroot0] at hcomp
      change Tendsto (rootPlus ∘ ray) (nhds 0) (nhds 0)
      exact hcomp
    change Tendsto (fun s ↦ (ray s, rootPlus (ray s)))
      (nhds 0) (nhds ((0, 0) : AnalyticFourLineHorizontalFaceBase P × ℝ))
    exact hray.prodMk_nhds hrp
  have hminusT : Tendsto (fun s ↦ (ray s, rootMinus (ray s)))
      (nhds 0) (nhds 0) := by
    have hrm : Tendsto (fun s ↦ rootMinus (ray s)) (nhds 0) (nhds 0) := by
      have hcomp := hrootMinus.continuousAt.tendsto.comp hray
      have hroot0 : rootMinus 0 = 0 := by
        simp [rootMinus]
      rw [hroot0] at hcomp
      change Tendsto (rootMinus ∘ ray) (nhds 0) (nhds 0)
      exact hcomp
    change Tendsto (fun s ↦ (ray s, rootMinus (ray s)))
      (nhds 0) (nhds ((0, 0) : AnalyticFourLineHorizontalFaceBase P × ℝ))
    exact hray.prodMk_nhds hrm
  have hclose : ∀ᶠ s in nhds (0 : ℝ), dist (ray s) 0 < ε :=
    hray.eventually (Metric.ball_mem_nhds 0 hε)
  have hplusBall : ∀ᶠ s in nhds (0 : ℝ),
      (ray s, rootPlus (ray s)) ∈
        Metric.ball (0 : AnalyticFourLineHorizontalFaceBase P × ℝ) δ :=
    hplusT.eventually (Metric.ball_mem_nhds 0 hδ)
  have hminusBall : ∀ᶠ s in nhds (0 : ℝ),
      (ray s, rootMinus (ray s)) ∈
        Metric.ball (0 : AnalyticFourLineHorizontalFaceBase P × ℝ) δ :=
    hminusT.eventually (Metric.ball_mem_nhds 0 hδ)
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hall : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dist (ray s) 0 < ε ∧
        (ray s, rootPlus (ray s)) ∈
          Metric.ball (0 : AnalyticFourLineHorizontalFaceBase P × ℝ) δ ∧
        (ray s, rootMinus (ray s)) ∈
          Metric.ball (0 : AnalyticFourLineHorizontalFaceBase P × ℝ) δ ∧
        0 < s := by
    filter_upwards [hclose.filter_mono hwithin,
      hplusBall.filter_mono hwithin, hminusBall.filter_mono hwithin,
      self_mem_nhdsWithin] with s hsClose hsPlus hsMinus hsPos
    exact ⟨hsClose, hsPlus, hsMinus, hsPos⟩
  obtain ⟨s, hsClose, hsPlus, hsMinus, hsPos⟩ := hall.exists
  let u := ray s
  have hdisc : 0 < analyticFourLineConstantQuadraticDiscriminant tau u :=
    hdiscRay s hsPos
  have hdiscNear : ∀ᶠ v in nhds u,
      0 < analyticFourLineConstantQuadraticDiscriminant tau v :=
    (continuous_analyticFourLineConstantQuadraticDiscriminant
      (P := P) tau).continuousAt.tendsto.eventually (Ioi_mem_nhds hdisc)
  have hplusMap : Continuous
      (fun v : AnalyticFourLineHorizontalFaceBase P ↦
        (v, rootPlus v)) := continuous_id.prodMk hrootPlus
  have hminusMap : Continuous
      (fun v : AnalyticFourLineHorizontalFaceBase P ↦
        (v, rootMinus v)) := continuous_id.prodMk hrootMinus
  have hplusNear : ∀ᶠ v in nhds u,
      (v, rootPlus v) ∈
        Metric.ball (0 : AnalyticFourLineHorizontalFaceBase P × ℝ) δ :=
    hplusMap.continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hsPlus)
  have hminusNear : ∀ᶠ v in nhds u,
      (v, rootMinus v) ∈
        Metric.ball (0 : AnalyticFourLineHorizontalFaceBase P × ℝ) δ :=
    hminusMap.continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hsMinus)
  have hcoeff : ∀ᶠ v in nhds u, r0 v = 0 ∧ r1 v = 0 := by
    filter_upwards [hdiscNear, hplusNear, hminusNear] with
      v hvDisc hvPlus hvMinus
    have hplusEq : r0 v + rootPlus v * r1 v = 0 := by
      apply hball hvPlus
      exact analyticFourLineConstantQuadratic_rootPlus_eq_zero
        tau v hvDisc.le
    have hminusEq : r0 v + rootMinus v * r1 v = 0 := by
      apply hball hvMinus
      exact analyticFourLineConstantQuadratic_rootMinus_eq_zero
        tau v hvDisc.le
    have hsqrt : 0 < Real.sqrt
        (analyticFourLineConstantQuadraticDiscriminant tau v) :=
      Real.sqrt_pos.2 hvDisc
    have hrootDiff : rootPlus v - rootMinus v ≠ 0 := by
      rw [show rootPlus v - rootMinus v = Real.sqrt
          (analyticFourLineConstantQuadraticDiscriminant tau v) by
        exact analyticFourLineConstantQuadratic_rootPlus_sub_rootMinus tau v]
      exact ne_of_gt hsqrt
    have hr1 : r1 v = 0 := by
      have hmul : (rootPlus v - rootMinus v) * r1 v = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hrootDiff
    have hr0 : r0 v = 0 := by
      rw [hr1, mul_zero, add_zero] at hplusEq
      exact hplusEq
    exact ⟨hr0, hr1⟩
  refine ⟨u, hsClose, ?_, ?_⟩
  · filter_upwards [hcoeff] with v hv
    exact hv.1
  · filter_upwards [hcoeff] with v hv
    exact hv.2

/-- The frozen quadratic has enough real smooth points near the singular
origin to kill every analytic affine remainder. -/
theorem eventually_affine_remainder_coefficients_zero_of_constantQuadratic_zero
    (tau : ℝ)
    (r0 r1 : AnalyticFourLineHorizontalFaceBase P → ℝ)
    (hr0 : AnalyticAt ℝ r0 0) (hr1 : AnalyticAt ℝ r1 0)
    (hzero : ∀ᶠ x in nhds
        (0 : AnalyticFourLineHorizontalFaceBase P × ℝ),
      analyticFourLineConstantQuadratic tau x = 0 →
        r0 x.1 + x.2 * r1 x.1 = 0) :
    r0 =ᶠ[nhds 0] 0 ∧ r1 =ᶠ[nhds 0] 0 := by
  have hnear : ∀ ε : ℝ, 0 < ε →
      ∃ u : AnalyticFourLineHorizontalFaceBase P,
        dist u 0 < ε ∧ r0 =ᶠ[nhds u] 0 ∧ r1 =ᶠ[nhds u] 0 := by
    intro ε hε
    by_cases htau : 0 < tau
    · exact exists_arbitrarily_close_local_affine_remainder_zero_of_discriminant_ray
        tau r0 r1 hzero
          (analyticFourLinePositiveTauBaseRay (P := P))
          analyticFourLinePositiveTauBaseRay_tendsto
          (fun _s hs ↦
            analyticFourLineConstantQuadraticDiscriminant_positiveTauBaseRay
              htau hs) ε hε
    · have htau' : tau ≤ 0 := le_of_not_gt htau
      exact exists_arbitrarily_close_local_affine_remainder_zero_of_discriminant_ray
        tau r0 r1 hzero
          (analyticFourLineNonpositiveTauBaseRay (P := P))
          analyticFourLineNonpositiveTauBaseRay_tendsto
          (fun _s hs ↦
            analyticFourLineConstantQuadraticDiscriminant_nonpositiveTauBaseRay
              htau' hs) ε hε
  constructor
  · apply AnalyticAt.eventuallyEq_zero_of_arbitrarily_close_local_zero hr0
    intro ε hε
    obtain ⟨u, hu, h0, _h1⟩ := hnear ε hε
    exact ⟨u, hu, h0⟩
  · apply AnalyticAt.eventuallyEq_zero_of_arbitrarily_close_local_zero hr1
    intro ε hε
    obtain ⟨u, hu, _h0, h1⟩ := hnear ε hε
    exact ⟨u, hu, h1⟩

end

end ProofProject
