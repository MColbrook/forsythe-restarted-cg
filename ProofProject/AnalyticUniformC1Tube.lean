module

public import ProofProject.AnalyticFDerivLipschitzTube

@[expose] public section


/-!
# Uniform value and first-derivative bounds on an analytic tube

An analytic germ between finite-dimensional real normed spaces is analytic
on a smaller closed ball. Compactness of that ball gives one bound for the
function and its first derivative, and the derivative bound gives the
corresponding Lipschitz estimate. This is the generic compactness step used
after constructing the joint remainder extension.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A finite-dimensional analytic germ admits one closed ball and one
nonnegative constant controlling its value and full first derivative.  The
same derivative bound controls differences on the convex ball. -/
theorem AnalyticAt.exists_uniform_value_fderiv_closedBall
    [ProperSpace E] {f : E → F} {base : E} (hf : AnalyticAt ℝ f base) :
    ∃ rho C : ℝ, 0 < rho ∧ 0 ≤ C ∧
      (∀ p ∈ Metric.closedBall base rho,
        AnalyticAt ℝ f p ∧ ‖f p‖ ≤ C ∧ ‖fderiv ℝ f p‖ ≤ C) ∧
      ∀ x ∈ Metric.closedBall base rho,
        ∀ y ∈ Metric.closedBall base rho,
          ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  have hevent : ∀ᶠ p in nhds base, AnalyticAt ℝ f p :=
    hf.eventually_analyticAt
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hevent
  let rho := eps / 2
  have hrho : 0 < rho := by
    dsimp [rho]
    linarith
  have hrhoeps : rho < eps := by
    dsimp [rho]
    linarith
  let K : Set E := Metric.closedBall base rho
  have hKcompact : IsCompact K := ProperSpace.isCompact_closedBall base rho
  have hKball : K ⊆ Metric.ball base eps :=
    Metric.closedBall_subset_ball hrhoeps
  have hanalytic (p : E) (hp : p ∈ K) : AnalyticAt ℝ f p :=
    hball (hKball hp)
  have hcontinuous : ContinuousOn f K := by
    intro p hp
    exact (hanalytic p hp).continuousAt.continuousWithinAt
  have hderivContinuous : ContinuousOn (fderiv ℝ f) K := by
    intro p hp
    exact ((hanalytic p hp).contDiffAt (n := 2)).continuousAt_fderiv
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0) |>.continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := hKcompact.exists_bound_of_continuousOn hcontinuous
  obtain ⟨C₁, hC₁⟩ :=
    hKcompact.exists_bound_of_continuousOn hderivContinuous
  let C := max 0 (max C₀ C₁)
  have hC : 0 ≤ C := le_max_left 0 (max C₀ C₁)
  have hvalue (p : E) (hp : p ∈ K) : ‖f p‖ ≤ C := by
    calc
      ‖f p‖ ≤ C₀ := hC₀ p hp
      _ ≤ max C₀ C₁ := le_max_left _ _
      _ ≤ C := le_max_right _ _
  have hderiv (p : E) (hp : p ∈ K) : ‖fderiv ℝ f p‖ ≤ C := by
    calc
      ‖fderiv ℝ f p‖ ≤ C₁ := hC₁ p hp
      _ ≤ max C₀ C₁ := le_max_right _ _
      _ ≤ C := le_max_right _ _
  refine ⟨rho, C, hrho, hC, ?_, ?_⟩
  · intro p hp
    exact ⟨hanalytic p hp, hvalue p hp, hderiv p hp⟩
  · intro x hx y hy
    exact (convex_closedBall base rho).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp ↦ (hanalytic p hp).differentiableAt)
      hderiv hx hy

/-- Restrict a jointly analytic uniformly bounded map to a fixed parameter
slice.  The full derivative bound also bounds the derivative of the slice,
because the canonical inclusion into the product has norm at most one. -/
theorem uniform_c1_on_fixed_slice_of_closedBall
    {f : E × ℝ → F} {base : E × ℝ} {rho C t : ℝ}
    {V : Set E}
    (hC : 0 ≤ C)
    (hbound : ∀ p ∈ Metric.closedBall base rho,
      AnalyticAt ℝ f p ∧ ‖f p‖ ≤ C ∧ ‖fderiv ℝ f p‖ ≤ C)
    (hslice : ∀ x ∈ V, (x, t) ∈ Metric.closedBall base rho) :
    ContDiffOn ℝ 1 (fun x : E ↦ f (x, t)) V ∧
      ∀ x ∈ V,
        ‖f (x, t)‖ ≤ C ∧
          ‖fderiv ℝ (fun y : E ↦ f (y, t)) x‖ ≤ C := by
  have hanalytic (x : E) (hx : x ∈ V) :
      AnalyticAt ℝ (fun y : E ↦ f (y, t)) x := by
    exact (hbound (x, t) (hslice x hx)).1.comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  constructor
  · intro x hx
    exact (hanalytic x hx).contDiffAt.contDiffWithinAt
  · intro x hx
    refine ⟨(hbound (x, t) (hslice x hx)).2.1, ?_⟩
    let inc : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
    have hincEq :
        (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) = inc := by
      ext y <;> simp [inc]
    have hinc : HasFDerivAt (fun y : E ↦ (y, t)) inc x := by
      rw [← hincEq]
      exact (hasFDerivAt_id x).prodMk
        (hasFDerivAt_const (x := x) (c := t))
    have hfull := (hbound (x, t) (hslice x hx)).1.differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (fun y : E ↦ f (y, t))
        ((fderiv ℝ f (x, t)).comp inc) x := by
      simpa only [Function.comp_def] using hfull.comp x hinc
    rw [hcomp.fderiv]
    calc
      ‖(fderiv ℝ f (x, t)).comp inc‖ ≤
          ‖fderiv ℝ f (x, t)‖ * ‖inc‖ :=
        (fderiv ℝ f (x, t)).opNorm_comp_le inc
      _ ≤ C * 1 := by
        exact mul_le_mul (hbound (x, t) (hslice x hx)).2.2
          (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)
          (norm_nonneg _) hC
      _ = C := mul_one C

/-- A joint analytic tube therefore controls every sufficiently large
discrete slice `t = n⁻¹` on one fixed smaller state ball. This is the
quantifier order used by the rescaled remainders. -/
theorem eventually_uniform_c1_on_invNat_slices
    {f : E × ℝ → F} {base : E} {rho C : ℝ}
    (hrho : 0 < rho) (hC : 0 ≤ C)
    (hbound : ∀ p ∈ Metric.closedBall (base, (0 : ℝ)) rho,
      AnalyticAt ℝ f p ∧ ‖f p‖ ≤ C ∧ ‖fderiv ℝ f p‖ ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ContDiffOn ℝ 1 (fun x : E ↦ f (x, (n : ℝ)⁻¹))
          (Metric.closedBall base (rho / 2)) ∧
        ∀ x ∈ Metric.closedBall base (rho / 2),
          ‖f (x, (n : ℝ)⁻¹)‖ ≤ C ∧
            ‖fderiv ℝ (fun y : E ↦ f (y, (n : ℝ)⁻¹)) x‖ ≤ C := by
  have hrhoHalf : 0 < rho / 2 := by linarith
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ ∈ Metric.ball (0 : ℝ) (rho / 2) :=
    ht.eventually (Metric.ball_mem_nhds 0 hrhoHalf)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨N, fun n hn ↦ ?_⟩
  apply uniform_c1_on_fixed_slice_of_closedBall hC hbound
  intro x hx
  rw [← closedBall_prod_same]
  exact ⟨Metric.closedBall_subset_closedBall (by linarith) hx,
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) (hN n hn))⟩

end

end ProofProject
