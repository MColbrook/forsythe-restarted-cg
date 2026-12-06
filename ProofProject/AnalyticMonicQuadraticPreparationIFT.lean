module

public import ProofProject.AnalyticMonicQuadraticPreparation

@[expose] public section


/-!
# Analytic implicit selection of a prepared monic quadratic

The joint companion remainder constructed in
`AnalyticMonicQuadraticPreparation` has two candidate coefficients.  This
module proves the local uniqueness calculation on the real smooth locus of
the candidate quadratic and uses it to identify the candidate-coordinate
Jacobian.  The resulting invertibility is the input for analytic implicit
selection of the prepared coefficients.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

set_option maxHeartbeats 2000000

/-! ## Affine-remainder uniqueness for a free monic quadratic -/

/-- Discriminant of `b^2 - A b + B`. -/
def monicQuadraticCandidateDiscriminant (z : ℝ × ℝ) : ℝ :=
  z.1 ^ 2 - 4 * z.2

/-- Larger real root on the nonnegative-discriminant locus. -/
def monicQuadraticCandidateRootPlus (z : ℝ × ℝ) : ℝ :=
  (z.1 + Real.sqrt (monicQuadraticCandidateDiscriminant z)) / 2

/-- Smaller real root on the nonnegative-discriminant locus. -/
def monicQuadraticCandidateRootMinus (z : ℝ × ℝ) : ℝ :=
  (z.1 - Real.sqrt (monicQuadraticCandidateDiscriminant z)) / 2

theorem continuous_monicQuadraticCandidateDiscriminant :
    Continuous monicQuadraticCandidateDiscriminant := by
  unfold monicQuadraticCandidateDiscriminant
  fun_prop

theorem continuous_monicQuadraticCandidateRootPlus :
    Continuous monicQuadraticCandidateRootPlus := by
  unfold monicQuadraticCandidateRootPlus
  exact (continuous_fst.add
    (Real.continuous_sqrt.comp
      continuous_monicQuadraticCandidateDiscriminant)).div_const 2

theorem continuous_monicQuadraticCandidateRootMinus :
    Continuous monicQuadraticCandidateRootMinus := by
  unfold monicQuadraticCandidateRootMinus
  exact (continuous_fst.sub
    (Real.continuous_sqrt.comp
      continuous_monicQuadraticCandidateDiscriminant)).div_const 2

theorem monicQuadraticCandidateRootPlus_isRoot
    (z : ℝ × ℝ) (hdisc : 0 ≤ monicQuadraticCandidateDiscriminant z) :
    monicQuadraticCandidateRootPlus z ^ 2 -
        z.1 * monicQuadraticCandidateRootPlus z + z.2 = 0 := by
  calc
    monicQuadraticCandidateRootPlus z ^ 2 -
          z.1 * monicQuadraticCandidateRootPlus z + z.2 =
        ((Real.sqrt (monicQuadraticCandidateDiscriminant z)) ^ 2 -
          monicQuadraticCandidateDiscriminant z) / 4 := by
            unfold monicQuadraticCandidateRootPlus
            unfold monicQuadraticCandidateDiscriminant
            ring
    _ = 0 := by rw [Real.sq_sqrt hdisc]; norm_num

theorem monicQuadraticCandidateRootMinus_isRoot
    (z : ℝ × ℝ) (hdisc : 0 ≤ monicQuadraticCandidateDiscriminant z) :
    monicQuadraticCandidateRootMinus z ^ 2 -
        z.1 * monicQuadraticCandidateRootMinus z + z.2 = 0 := by
  calc
    monicQuadraticCandidateRootMinus z ^ 2 -
          z.1 * monicQuadraticCandidateRootMinus z + z.2 =
        ((Real.sqrt (monicQuadraticCandidateDiscriminant z)) ^ 2 -
          monicQuadraticCandidateDiscriminant z) / 4 := by
            unfold monicQuadraticCandidateRootMinus
            unfold monicQuadraticCandidateDiscriminant
            ring
    _ = 0 := by rw [Real.sq_sqrt hdisc]; norm_num

theorem monicQuadraticCandidateRootPlus_sub_rootMinus (z : ℝ × ℝ) :
    monicQuadraticCandidateRootPlus z - monicQuadraticCandidateRootMinus z =
      Real.sqrt (monicQuadraticCandidateDiscriminant z) := by
  unfold monicQuadraticCandidateRootPlus monicQuadraticCandidateRootMinus
  ring

/-- Candidate quadratics with roots `0` and `s`, approaching the double
root at the origin. -/
def monicQuadraticCandidateRay (s : ℝ) : ℝ × ℝ := (s, 0)

theorem monicQuadraticCandidateRay_tendsto :
    Tendsto monicQuadraticCandidateRay (nhds 0) (nhds 0) := by
  have h : ContinuousAt monicQuadraticCandidateRay 0 := by
    unfold monicQuadraticCandidateRay
    fun_prop
  change Tendsto monicQuadraticCandidateRay (nhds (0 : ℝ))
    (nhds ((0, 0) : ℝ × ℝ))
  exact h.tendsto

theorem monicQuadraticCandidateDiscriminant_ray_pos
    {s : ℝ} (hs : 0 < s) :
    0 < monicQuadraticCandidateDiscriminant
      (monicQuadraticCandidateRay s) := by
  unfold monicQuadraticCandidateDiscriminant monicQuadraticCandidateRay
  simp only [Prod.fst, Prod.snd, mul_zero, sub_zero]
  exact sq_pos_of_pos hs

/-- A positive-discriminant candidate point has two distinct real root
graphs.  Hence an affine remainder which vanishes on the quadratic zero set
vanishes locally in both coefficients. -/
theorem exists_arbitrarily_close_local_affine_remainder_zero_of_monicQuadratic
    (r0 r1 : ℝ × ℝ → ℝ)
    (hzero : ∀ᶠ x in nhds (((0, 0), 0) : (ℝ × ℝ) × ℝ),
      x.2 ^ 2 - x.1.1 * x.2 + x.1.2 = 0 →
        r0 x.1 + x.2 * r1 x.1 = 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ u : ℝ × ℝ,
        dist u 0 < ε ∧ r0 =ᶠ[nhds u] 0 ∧ r1 =ᶠ[nhds u] 0 := by
  intro ε hε
  rcases Metric.mem_nhds_iff.mp hzero with ⟨δ, hδ, hball⟩
  let rootPlus := monicQuadraticCandidateRootPlus
  let rootMinus := monicQuadraticCandidateRootMinus
  have hrootPlus : Continuous rootPlus :=
    continuous_monicQuadraticCandidateRootPlus
  have hrootMinus : Continuous rootMinus :=
    continuous_monicQuadraticCandidateRootMinus
  have hplusT : Tendsto
      (fun s ↦ (monicQuadraticCandidateRay s,
        rootPlus (monicQuadraticCandidateRay s)))
      (nhds 0) (nhds 0) := by
    have hrp : Tendsto
        (fun s ↦ rootPlus (monicQuadraticCandidateRay s))
        (nhds 0) (nhds 0) := by
      have hcomp := hrootPlus.continuousAt.tendsto.comp
        monicQuadraticCandidateRay_tendsto
      have hroot0 : rootPlus 0 = 0 := by
        simp [rootPlus, monicQuadraticCandidateRootPlus,
          monicQuadraticCandidateDiscriminant]
      rw [hroot0] at hcomp
      exact hcomp
    exact monicQuadraticCandidateRay_tendsto.prodMk_nhds hrp
  have hminusT : Tendsto
      (fun s ↦ (monicQuadraticCandidateRay s,
        rootMinus (monicQuadraticCandidateRay s)))
      (nhds 0) (nhds 0) := by
    have hrm : Tendsto
        (fun s ↦ rootMinus (monicQuadraticCandidateRay s))
        (nhds 0) (nhds 0) := by
      have hcomp := hrootMinus.continuousAt.tendsto.comp
        monicQuadraticCandidateRay_tendsto
      have hroot0 : rootMinus 0 = 0 := by
        simp [rootMinus, monicQuadraticCandidateRootMinus,
          monicQuadraticCandidateDiscriminant]
      rw [hroot0] at hcomp
      exact hcomp
    exact monicQuadraticCandidateRay_tendsto.prodMk_nhds hrm
  have hclose : ∀ᶠ s in nhds (0 : ℝ),
      dist (monicQuadraticCandidateRay s) 0 < ε :=
    monicQuadraticCandidateRay_tendsto.eventually
      (Metric.ball_mem_nhds 0 hε)
  have hplusBall : ∀ᶠ s in nhds (0 : ℝ),
      (monicQuadraticCandidateRay s,
          rootPlus (monicQuadraticCandidateRay s)) ∈
        Metric.ball (((0, 0), 0) : (ℝ × ℝ) × ℝ) δ :=
    hplusT.eventually (Metric.ball_mem_nhds 0 hδ)
  have hminusBall : ∀ᶠ s in nhds (0 : ℝ),
      (monicQuadraticCandidateRay s,
          rootMinus (monicQuadraticCandidateRay s)) ∈
        Metric.ball (((0, 0), 0) : (ℝ × ℝ) × ℝ) δ :=
    hminusT.eventually (Metric.ball_mem_nhds 0 hδ)
  have hwithin : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 := inf_le_left
  have hall : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      dist (monicQuadraticCandidateRay s) 0 < ε ∧
        (monicQuadraticCandidateRay s,
            rootPlus (monicQuadraticCandidateRay s)) ∈
          Metric.ball (((0, 0), 0) : (ℝ × ℝ) × ℝ) δ ∧
        (monicQuadraticCandidateRay s,
            rootMinus (monicQuadraticCandidateRay s)) ∈
          Metric.ball (((0, 0), 0) : (ℝ × ℝ) × ℝ) δ ∧
        0 < s := by
    filter_upwards [hclose.filter_mono hwithin,
      hplusBall.filter_mono hwithin, hminusBall.filter_mono hwithin,
      self_mem_nhdsWithin] with s hsClose hsPlus hsMinus hsPos
    exact ⟨hsClose, hsPlus, hsMinus, hsPos⟩
  obtain ⟨s, hsClose, hsPlus, hsMinus, hsPos⟩ := hall.exists
  let u := monicQuadraticCandidateRay s
  have hdisc : 0 < monicQuadraticCandidateDiscriminant u :=
    monicQuadraticCandidateDiscriminant_ray_pos hsPos
  have hdiscNear : ∀ᶠ v in nhds u,
      0 < monicQuadraticCandidateDiscriminant v :=
    continuous_monicQuadraticCandidateDiscriminant.continuousAt.tendsto.eventually
      (Ioi_mem_nhds hdisc)
  have hplusMap : Continuous
      (fun v : ℝ × ℝ ↦ (v, rootPlus v)) :=
    continuous_id.prodMk hrootPlus
  have hminusMap : Continuous
      (fun v : ℝ × ℝ ↦ (v, rootMinus v)) :=
    continuous_id.prodMk hrootMinus
  have hplusNear : ∀ᶠ v in nhds u,
      (v, rootPlus v) ∈
        Metric.ball (((0, 0), 0) : (ℝ × ℝ) × ℝ) δ :=
    hplusMap.continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hsPlus)
  have hminusNear : ∀ᶠ v in nhds u,
      (v, rootMinus v) ∈
        Metric.ball (((0, 0), 0) : (ℝ × ℝ) × ℝ) δ :=
    hminusMap.continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hsMinus)
  have hcoeff : ∀ᶠ v in nhds u, r0 v = 0 ∧ r1 v = 0 := by
    filter_upwards [hdiscNear, hplusNear, hminusNear] with
      v hvDisc hvPlus hvMinus
    have hplusEq : r0 v + rootPlus v * r1 v = 0 := by
      apply hball hvPlus
      exact monicQuadraticCandidateRootPlus_isRoot v hvDisc.le
    have hminusEq : r0 v + rootMinus v * r1 v = 0 := by
      apply hball hvMinus
      exact monicQuadraticCandidateRootMinus_isRoot v hvDisc.le
    have hsqrt : 0 < Real.sqrt (monicQuadraticCandidateDiscriminant v) :=
      Real.sqrt_pos.2 hvDisc
    have hrootDiff : rootPlus v - rootMinus v ≠ 0 := by
      rw [show rootPlus v - rootMinus v =
          Real.sqrt (monicQuadraticCandidateDiscriminant v) by
        exact monicQuadraticCandidateRootPlus_sub_rootMinus v]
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

/-- The real smooth locus is uniqueness-determining for analytic affine
remainders of a free monic quadratic. -/
theorem eventually_affine_remainder_coefficients_zero_of_monicQuadratic
    (r0 r1 : ℝ × ℝ → ℝ)
    (hr0 : AnalyticAt ℝ r0 0) (hr1 : AnalyticAt ℝ r1 0)
    (hzero : ∀ᶠ x in nhds (((0, 0), 0) : (ℝ × ℝ) × ℝ),
      x.2 ^ 2 - x.1.1 * x.2 + x.1.2 = 0 →
        r0 x.1 + x.2 * r1 x.1 = 0) :
    r0 =ᶠ[nhds 0] 0 ∧ r1 =ᶠ[nhds 0] 0 := by
  have hnear :=
    exists_arbitrarily_close_local_affine_remainder_zero_of_monicQuadratic
      r0 r1 hzero
  constructor
  · apply AnalyticAt.eventuallyEq_zero_of_arbitrarily_close_local_zero hr0
    intro ε hε
    obtain ⟨u, hu, h0, _h1⟩ := hnear ε hε
    exact ⟨u, hu, h0⟩
  · apply AnalyticAt.eventuallyEq_zero_of_arbitrarily_close_local_zero hr1
    intro ε hε
    obtain ⟨u, hu, _h0, h1⟩ := hnear ε hε
    exact ⟨u, hu, h1⟩

/-! ## The candidate-coordinate remainder jet -/

/-- Restrict the joint preparation source to zero passive variables while
retaining the two candidate coefficients and the distinguished variable. -/
def finFourPreparationCandidateSource
    (x : (ℝ × ℝ) × ℝ) : FinFourQuadraticPreparationSource :=
  (((0 : Fin 3 → ℝ), x.1), x.2)

@[simp]
theorem finFourPreparationCandidateSource_zero :
    finFourPreparationCandidateSource 0 = 0 := by
  rfl

theorem analyticAt_finFourPreparationCandidateSource :
    AnalyticAt ℝ finFourPreparationCandidateSource 0 := by
  unfold finFourPreparationCandidateSource
  exact (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd

/-- Uniqueness of analytic monic-quadratic division forces the two
remainders on the zero-passive candidate slice to be exactly `(-B,A)`.
This conclusion uses only the local division identity, so it is independent
of the companion realization chosen to construct the quotient. -/
theorem finFour_monicQuadratic_remainder_candidate_slice_eventuallyEq
    {g q : FinFourQuadraticPreparationSource → ℝ}
    {t0 t1 : FinFourQuadraticPreparationParameter → ℝ}
    (ht0 : AnalyticAt ℝ t0 0) (ht1 : AnalyticAt ℝ t1 0)
    (haxis : ∀ (z : ℝ × ℝ) (b : ℝ),
      g (((0 : Fin 3 → ℝ), z), b) = b ^ 2)
    (hdecomp : ∀ᶠ y in nhds (0 : FinFourQuadraticPreparationSource),
      g y = (y.2 ^ 2 - y.1.2.1 * y.2 + y.1.2.2) * q y +
        t0 y.1 + y.2 * t1 y.1) :
    (fun z : ℝ × ℝ ↦
        (t0 ((0 : Fin 3 → ℝ), z), t1 ((0 : Fin 3 → ℝ), z)))
      =ᶠ[nhds 0] (fun z ↦ (-z.2, z.1)) := by
  let r0 : ℝ × ℝ → ℝ :=
    fun z ↦ t0 ((0 : Fin 3 → ℝ), z) + z.2
  let r1 : ℝ × ℝ → ℝ :=
    fun z ↦ t1 ((0 : Fin 3 → ℝ), z) - z.1
  have hembed : Tendsto finFourPreparationCandidateSource
      (nhds (((0, 0), 0) : (ℝ × ℝ) × ℝ))
      (nhds (0 : FinFourQuadraticPreparationSource)) := by
    have h := analyticAt_finFourPreparationCandidateSource.continuousAt.tendsto
    change Tendsto finFourPreparationCandidateSource
      (nhds (0 : (ℝ × ℝ) × ℝ))
      (nhds (0 : FinFourQuadraticPreparationSource))
    simpa only [finFourPreparationCandidateSource_zero] using h
  have hpull := hembed.eventually hdecomp
  have hzero : ∀ᶠ x in nhds (((0, 0), 0) : (ℝ × ℝ) × ℝ),
      x.2 ^ 2 - x.1.1 * x.2 + x.1.2 = 0 →
        r0 x.1 + x.2 * r1 x.1 = 0 := by
    filter_upwards [hpull] with x hx
    intro hquad
    have hx' : x.2 ^ 2 =
        t0 ((0 : Fin 3 → ℝ), x.1) +
          x.2 * t1 ((0 : Fin 3 → ℝ), x.1) := by
      change g (((0 : Fin 3 → ℝ), x.1), x.2) =
        (x.2 ^ 2 - x.1.1 * x.2 + x.1.2) *
            q (((0 : Fin 3 → ℝ), x.1), x.2) +
          t0 ((0 : Fin 3 → ℝ), x.1) +
            x.2 * t1 ((0 : Fin 3 → ℝ), x.1) at hx
      rw [haxis x.1 x.2, hquad, zero_mul, zero_add] at hx
      exact hx
    dsimp only [r0, r1]
    nlinarith
  have hzeroAt :
      r0 =ᶠ[nhds (0 : ℝ × ℝ)] 0 ∧
        r1 =ᶠ[nhds (0 : ℝ × ℝ)] 0 := by
    apply eventually_affine_remainder_coefficients_zero_of_monicQuadratic
    · dsimp only [r0]
      have hembed0 : AnalyticAt ℝ
          (fun z : ℝ × ℝ ↦ ((0 : Fin 3 → ℝ), z)) 0 := by
        exact analyticAt_const.prod analyticAt_id
      have ht0comp : AnalyticAt ℝ
          (fun z : ℝ × ℝ ↦ t0 ((0 : Fin 3 → ℝ), z)) 0 := by
        change AnalyticAt ℝ
          (t0 ∘ fun z : ℝ × ℝ ↦ ((0 : Fin 3 → ℝ), z)) 0
        exact AnalyticAt.comp_of_eq ht0 hembed0 rfl
      exact ht0comp.add analyticAt_snd
    · dsimp only [r1]
      have hembed0 : AnalyticAt ℝ
          (fun z : ℝ × ℝ ↦ ((0 : Fin 3 → ℝ), z)) 0 := by
        exact analyticAt_const.prod analyticAt_id
      have ht1comp : AnalyticAt ℝ
          (fun z : ℝ × ℝ ↦ t1 ((0 : Fin 3 → ℝ), z)) 0 := by
        change AnalyticAt ℝ
          (t1 ∘ fun z : ℝ × ℝ ↦ ((0 : Fin 3 → ℝ), z)) 0
        exact AnalyticAt.comp_of_eq ht1 hembed0 rfl
      exact ht1comp.sub analyticAt_fst
    · exact hzero
  filter_upwards [hzeroAt.1, hzeroAt.2] with z hz0 hz1
  dsimp only [r0] at hz0
  dsimp only [r1] at hz1
  simp only [Pi.zero_apply] at hz0 hz1
  ext
  · dsimp
    linarith
  · dsimp
    linarith

/-- The candidate-coordinate linearization `(A,B) ↦ (-B,A)`. -/
def monicQuadraticRemainderCandidateLinearization :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp]
theorem monicQuadraticRemainderCandidateLinearization_apply
    (z : ℝ × ℝ) :
    monicQuadraticRemainderCandidateLinearization z = (-z.2, z.1) := by
  rfl

/-- Explicit inverse of the candidate-coordinate linearization. -/
def monicQuadraticRemainderCandidateLinearizationInverse :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(ContinuousLinearMap.fst ℝ ℝ ℝ))

@[simp]
theorem monicQuadraticRemainderCandidateLinearizationInverse_apply
    (z : ℝ × ℝ) :
    monicQuadraticRemainderCandidateLinearizationInverse z = (z.2, -z.1) := by
  rfl

theorem monicQuadraticRemainderCandidateLinearization_isInvertible :
    monicQuadraticRemainderCandidateLinearization.IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := monicQuadraticRemainderCandidateLinearizationInverse)
  · apply ContinuousLinearMap.ext
    intro z
    ext <;> simp
  · apply ContinuousLinearMap.ext
    intro z
    ext <;> simp

/-- Package the two companion remainders as one map for the product-domain
implicit-function theorem. -/
def finFourPreparationRemainderMap
    (t0 t1 : FinFourQuadraticPreparationParameter → ℝ) :
    FinFourQuadraticPreparationParameter → (ℝ × ℝ) :=
  fun z ↦ (t0 z, t1 z)

theorem analyticAt_finFourPreparationRemainderMap
    {t0 t1 : FinFourQuadraticPreparationParameter → ℝ}
    (ht0 : AnalyticAt ℝ t0 0) (ht1 : AnalyticAt ℝ t1 0) :
    AnalyticAt ℝ (finFourPreparationRemainderMap t0 t1) 0 := by
  exact ht0.prod ht1

/-- Once uniqueness identifies the zero-passive slice, the partial
Fréchet derivative in the two candidate coefficients is exactly the fixed
quarter-turn map. -/
theorem finFourPreparationRemainderMap_candidate_fderiv_eq
    {t0 t1 : FinFourQuadraticPreparationParameter → ℝ}
    (ht0 : AnalyticAt ℝ t0 0) (ht1 : AnalyticAt ℝ t1 0)
    (hslice :
      (fun z : ℝ × ℝ ↦
          (t0 ((0 : Fin 3 → ℝ), z), t1 ((0 : Fin 3 → ℝ), z)))
        =ᶠ[nhds 0] (fun z ↦ (-z.2, z.1))) :
    fderiv ℝ (finFourPreparationRemainderMap t0 t1) 0 ∘L
        ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (ℝ × ℝ) =
      monicQuadraticRemainderCandidateLinearization := by
  let rem := finFourPreparationRemainderMap t0 t1
  let embed : ℝ × ℝ → FinFourQuadraticPreparationParameter :=
    fun z ↦ ((0 : Fin 3 → ℝ), z)
  have hrem : AnalyticAt ℝ rem 0 :=
    analyticAt_finFourPreparationRemainderMap ht0 ht1
  have hembed : HasFDerivAt embed
      (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (ℝ × ℝ)) 0 := by
    dsimp only [embed]
    exact (hasFDerivAt_const (x := (0 : ℝ × ℝ))
      (c := (0 : Fin 3 → ℝ))).prodMk
        (hasFDerivAt_id (x := (0 : ℝ × ℝ)))
  have hcomp : HasFDerivAt (rem ∘ embed)
      (fderiv ℝ rem 0 ∘L
        ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (ℝ × ℝ)) 0 := by
    exact hrem.differentiableAt.hasFDerivAt.comp 0 hembed
  have hexplicit : HasFDerivAt (fun z : ℝ × ℝ ↦ (-z.2, z.1))
      monicQuadraticRemainderCandidateLinearization 0 := by
    exact hasFDerivAt_snd.neg.prodMk hasFDerivAt_fst
  calc
    fderiv ℝ (finFourPreparationRemainderMap t0 t1) 0 ∘L
          ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (ℝ × ℝ) =
        fderiv ℝ (rem ∘ embed) 0 := hcomp.fderiv.symm
    _ = fderiv ℝ (fun z : ℝ × ℝ ↦ (-z.2, z.1)) 0 := by
      apply Filter.EventuallyEq.fderiv_eq
      change (fun z : ℝ × ℝ ↦
          (t0 ((0 : Fin 3 → ℝ), z), t1 ((0 : Fin 3 → ℝ), z)))
        =ᶠ[nhds 0] (fun z ↦ (-z.2, z.1))
      exact hslice
    _ = monicQuadraticRemainderCandidateLinearization :=
      hexplicit.fderiv

theorem finFourPreparationRemainderMap_candidate_isInvertible
    {g q : FinFourQuadraticPreparationSource → ℝ}
    {t0 t1 : FinFourQuadraticPreparationParameter → ℝ}
    (ht0 : AnalyticAt ℝ t0 0) (ht1 : AnalyticAt ℝ t1 0)
    (haxis : ∀ (z : ℝ × ℝ) (b : ℝ),
      g (((0 : Fin 3 → ℝ), z), b) = b ^ 2)
    (hdecomp : ∀ᶠ y in nhds (0 : FinFourQuadraticPreparationSource),
      g y = (y.2 ^ 2 - y.1.2.1 * y.2 + y.1.2.2) * q y +
        t0 y.1 + y.2 * t1 y.1) :
    (fderiv ℝ (finFourPreparationRemainderMap t0 t1) 0 ∘L
      ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (ℝ × ℝ)).IsInvertible := by
  rw [finFourPreparationRemainderMap_candidate_fderiv_eq ht0 ht1
    (finFour_monicQuadratic_remainder_candidate_slice_eventuallyEq
      ht0 ht1 haxis hdecomp)]
  exact monicQuadraticRemainderCandidateLinearization_isInvertible

/-! ## Analytic preparation -/

private theorem continuousAt_eq_one_of_eventually_sq_eq_sq_mul
    {u : ℝ → ℝ} (hu : ContinuousAt u 0)
    (h : ∀ᶠ b in nhds (0 : ℝ), b ^ 2 = b ^ 2 * u b) :
    u 0 = 1 := by
  have hpunct : u =ᶠ[nhdsWithin (0 : ℝ) {0}ᶜ] (fun _ ↦ 1) := by
    filter_upwards [h.filter_mono inf_le_left, self_mem_nhdsWithin] with
      b hb hbne
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hbne
    nlinarith
  have huT : Tendsto u (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds (u 0)) :=
    hu.tendsto.mono_left inf_le_left
  have honeT : Tendsto u (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds 1) := by
    exact tendsto_const_nhds.congr' hpunct.symm
  exact tendsto_nhds_unique huT honeT

/-- A real-analytic four-variable germ which restricts to `b^2` on the
distinguished axis admits a prepared monic quadratic.  The quotient is a
unit normalized to one, and the two prepared coefficients are analytic in
the three passive variables and vanish at the origin. -/
theorem exists_analyticAt_finFour_monicQuadratic_preparation
    {g : (Fin 4 → ℝ) → ℝ}
    (hg : AnalyticAt ℝ g 0)
    (haxis : ∀ b : ℝ, g (finFourJoin 0 b) = b ^ 2) :
    ∃ (unit : (Fin 4 → ℝ) → ℝ)
      (a beta : (Fin 3 → ℝ) → ℝ),
      AnalyticAt ℝ unit 0 ∧ AnalyticAt ℝ a 0 ∧
        AnalyticAt ℝ beta 0 ∧ unit 0 = 1 ∧
        a 0 = 0 ∧ beta 0 = 0 ∧
        ∀ᶠ x in nhds (0 : Fin 4 → ℝ),
          g x = (x 3 ^ 2 - a (finFourBase x) * x 3 +
            beta (finFourBase x)) * unit x := by
  let G : FinFourQuadraticPreparationSource → ℝ :=
    fun y ↦ g (finFourPreparationPoint y)
  obtain ⟨q, t0, t1, hq, ht0, ht1, hdecomp⟩ :=
    exists_analyticAt_finFour_monicQuadratic_remainder_family hg
  have hGaxis : ∀ (z : ℝ × ℝ) (b : ℝ),
      G (((0 : Fin 3 → ℝ), z), b) = b ^ 2 := by
    intro z b
    simpa only [G, finFourPreparationPoint] using haxis b
  let rem := finFourPreparationRemainderMap t0 t1
  have hrem : AnalyticAt ℝ rem 0 :=
    analyticAt_finFourPreparationRemainderMap ht0 ht1
  have hslice :=
    finFour_monicQuadratic_remainder_candidate_slice_eventuallyEq
      ht0 ht1 hGaxis hdecomp
  have hinv :
      (fderiv ℝ rem 0 ∘L
        ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (ℝ × ℝ)).IsInvertible := by
    exact finFourPreparationRemainderMap_candidate_isInvertible
      ht0 ht1 hGaxis hdecomp
  let coeff : (Fin 3 → ℝ) → (ℝ × ℝ) :=
    hrem.hasStrictFDerivAt.implicitFunctionOfProdDomain hinv
  have hcoeff : AnalyticAt ℝ coeff 0 := by
    exact AnalyticAt.implicitFunctionOfProdDomain hrem hinv
  have hcoeffT : Tendsto coeff (nhds 0) (nhds (0 : ℝ × ℝ)) := by
    exact hrem.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain hinv
  have hcoeff0 : coeff 0 = 0 := eq_of_tendsto_nhds hcoeffT
  have hrem0 : rem 0 = 0 := by
    have hs := hslice.self_of_nhds
    change
      (t0 ((0 : Fin 3 → ℝ), (0 : ℝ × ℝ)),
        t1 ((0 : Fin 3 → ℝ), (0 : ℝ × ℝ))) = (0, 0)
    simpa using hs
  have hremCoeff : ∀ᶠ u in nhds (0 : Fin 3 → ℝ),
      rem (u, coeff u) = 0 := by
    have h :=
      hrem.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
        hinv
    rw [hrem0] at h
    exact h
  let a : (Fin 3 → ℝ) → ℝ := fun u ↦ (coeff u).1
  let beta : (Fin 3 → ℝ) → ℝ := fun u ↦ (coeff u).2
  have ha : AnalyticAt ℝ a 0 := by
    dsimp only [a]
    exact analyticAt_fst.comp hcoeff
  have hbeta : AnalyticAt ℝ beta 0 := by
    dsimp only [beta]
    exact analyticAt_snd.comp hcoeff
  have ha0 : a 0 = 0 := by simp [a, hcoeff0]
  have hbeta0 : beta 0 = 0 := by simp [beta, hcoeff0]
  let lift : (Fin 4 → ℝ) → FinFourQuadraticPreparationSource :=
    fun x ↦ ((finFourBase x, coeff (finFourBase x)), x 3)
  have hbase : AnalyticAt ℝ finFourBase (0 : Fin 4 → ℝ) :=
    analyticAt_finFourBase 0
  have hcoeffBase : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦
      coeff (finFourBase x)) 0 := by
    have hcomp := AnalyticAt.comp_of_eq hcoeff hbase finFourBase_zero
    simpa only [Function.comp_def] using hcomp
  have hlast : AnalyticAt ℝ (fun x : Fin 4 → ℝ ↦ x 3) 0 :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)).analyticAt 0
  have hlift : AnalyticAt ℝ lift 0 := by
    dsimp only [lift]
    exact (hbase.prod hcoeffBase).prod hlast
  have hlift0 : lift 0 = 0 := by
    simp [lift, hcoeff0]
  let unit : (Fin 4 → ℝ) → ℝ := fun x ↦ q (lift x)
  have hunit : AnalyticAt ℝ unit 0 := by
    change AnalyticAt ℝ (q ∘ lift) 0
    exact AnalyticAt.comp_of_eq hq hlift hlift0
  have hliftT : Tendsto lift (nhds (0 : Fin 4 → ℝ))
      (nhds (0 : FinFourQuadraticPreparationSource)) := by
    simpa only [hlift0] using hlift.continuousAt.tendsto
  have hdecompLift := hliftT.eventually hdecomp
  have hbaseT : Tendsto finFourBase (nhds (0 : Fin 4 → ℝ))
      (nhds (0 : Fin 3 → ℝ)) := by
    simpa only [finFourBase_zero] using hbase.continuousAt.tendsto
  have hremBase := hbaseT.eventually hremCoeff
  have hfactor : ∀ᶠ x in nhds (0 : Fin 4 → ℝ),
      g x = (x 3 ^ 2 - a (finFourBase x) * x 3 +
        beta (finFourBase x)) * unit x := by
    filter_upwards [hdecompLift, hremBase] with x hx hremx
    have ht0x : t0 (finFourBase x, coeff (finFourBase x)) = 0 := by
      have := congrArg Prod.fst hremx
      change t0 (finFourBase x, coeff (finFourBase x)) = 0 at this
      exact this
    have ht1x : t1 (finFourBase x, coeff (finFourBase x)) = 0 := by
      have := congrArg Prod.snd hremx
      change t1 (finFourBase x, coeff (finFourBase x)) = 0 at this
      exact this
    change g (finFourPreparationPoint (lift x)) =
      ((lift x).2 ^ 2 - (lift x).1.2.1 * (lift x).2 +
          (lift x).1.2.2) * q (lift x) +
        t0 (lift x).1 + (lift x).2 * t1 (lift x).1 at hx
    dsimp only [lift, finFourPreparationPoint] at hx
    rw [finFourJoin_base_last, ht0x, ht1x, mul_zero, add_zero,
      add_zero] at hx
    simpa only [a, beta, unit] using hx
  have haxisFactor : ∀ᶠ b in nhds (0 : ℝ),
      b ^ 2 = b ^ 2 * unit (finFourJoin 0 b) := by
    have hjoin : Tendsto (fun b : ℝ ↦ finFourJoin 0 b)
        (nhds 0) (nhds (0 : Fin 4 → ℝ)) := by
      have han : AnalyticAt ℝ (fun b : ℝ ↦ finFourJoin 0 b) 0 := by
        unfold finFourJoin
        apply AnalyticAt.pi
        intro i
        fin_cases i <;> simp <;> fun_prop
      simpa only [finFourJoin_zero] using han.continuousAt.tendsto
    have hpull := hjoin.eventually hfactor
    filter_upwards [hpull] with b hb
    rw [haxis b, finFourBase_join, finFourJoin_apply_last, ha0, hbeta0,
      zero_mul, sub_zero, add_zero] at hb
    exact hb
  have hunitAxis : ContinuousAt (fun b : ℝ ↦ unit (finFourJoin 0 b)) 0 := by
    have hjoin : ContinuousAt (fun b : ℝ ↦ finFourJoin 0 b) 0 := by
      unfold finFourJoin
      fun_prop
    have hcomp : ContinuousAt
        (unit ∘ fun b : ℝ ↦ finFourJoin 0 b) 0 :=
      hunit.continuousAt.comp_of_eq hjoin finFourJoin_zero
    change ContinuousAt (fun b : ℝ ↦ unit (finFourJoin 0 b)) 0 at hcomp
    exact hcomp
  have hunit0 : unit 0 = 1 := by
    have h := continuousAt_eq_one_of_eventually_sq_eq_sq_mul
      hunitAxis haxisFactor
    simpa only [finFourJoin_zero] using h
  exact ⟨unit, a, beta, hunit, ha, hbeta, hunit0, ha0, hbeta0, hfactor⟩

end

end ProofProject
