module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Segment

@[expose] public section


/-!
# Uniform state Taylor remainders in a joint parameter tube

The comparison expands a jointly analytic leading field in its state
variable at moving points of a periodic orbit. These lemmas turn one
Lipschitz bound for the full Frechet derivative into the uniform quadratic
and two-point estimates required by the fixed critical-J shadow theorem.
-/

namespace ProofProject

noncomputable section

open Set

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The state-variable derivative of a jointly parameterized map. -/
def parametricStateFDeriv (f : P × E → F) (p : P) (x : E) :
    E →L[ℝ] F :=
  fderiv ℝ f (p, x) ∘L ContinuousLinearMap.inr ℝ P E

/-- The first-order state Taylor remainder at a moving base point. -/
def parametricQuadraticRemainder
    (f : P × E → F) (p : P) (a x : E) : F :=
  f (p, a + x) - f (p, a) - parametricStateFDeriv f p a x

theorem fderiv_state_slice_eq_parametricStateFDeriv
    {f : P × E → F} {p : P} {x : E}
    (hf : DifferentiableAt ℝ f (p, x)) :
    fderiv ℝ (fun y : E ↦ f (p, y)) x =
      parametricStateFDeriv f p x := by
  have hinsert : HasFDerivAt (fun y : E ↦ (p, y))
      (ContinuousLinearMap.inr ℝ P E) x :=
    (hasFDerivAt_const (x := x) (c := p)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) x)
  exact (hf.hasFDerivAt.comp x hinsert).fderiv

private theorem joint_mem_segment_of_state_mem_segment
    {K : Set (P × E)} {p : P} {a b z : E}
    (hK : Convex ℝ K) (ha : (p, a) ∈ K) (hb : (p, b) ∈ K)
    (hz : z ∈ segment ℝ a b) :
    (p, z) ∈ K := by
  apply hK.segment_subset ha hb
  rw [← Prod.image_mk_segment_right]
  exact ⟨z, hz, rfl⟩

/-- A Lipschitz full derivative gives a quadratic state Taylor bound at
every moving base point whose state segment stays in the convex tube. -/
theorem parametricQuadraticRemainder_norm_le
    {f : P × E → F} {K : Set (P × E)} {C : ℝ}
    (hC : 0 ≤ C) (hK : Convex ℝ K)
    (hanalytic : ∀ z ∈ K, AnalyticAt ℝ f z)
    (hderiv : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * ‖y - x‖)
    {p : P} {a x : E} (ha : (p, a) ∈ K) (hax : (p, a + x) ∈ K) :
    ‖parametricQuadraticRemainder f p a x‖ ≤ C * ‖x‖ ^ 2 := by
  let g : E → F := fun z ↦ f (p, z)
  let D : E →L[ℝ] F := parametricStateFDeriv f p a
  have hdiff : ∀ z ∈ segment ℝ a (a + x), DifferentiableAt ℝ g z := by
    intro z hz
    have hzK : (p, z) ∈ K :=
      joint_mem_segment_of_state_mem_segment hK ha hax hz
    have hinsert : HasFDerivAt (fun y : E ↦ (p, y))
        (ContinuousLinearMap.inr ℝ P E) z :=
      (hasFDerivAt_const (x := z) (c := p)).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) z)
    exact (hanalytic (p, z) hzK).differentiableAt.comp z
      hinsert.differentiableAt
  have hbound : ∀ z ∈ segment ℝ a (a + x),
      ‖fderiv ℝ g z - D‖ ≤ C * ‖x‖ := by
    intro z hz
    have hzK : (p, z) ∈ K :=
      joint_mem_segment_of_state_mem_segment hK ha hax hz
    have hzg : ‖z - a‖ ≤ ‖x‖ := by
      simpa only [add_sub_cancel_left] using
        (norm_sub_le_of_mem_segment hz)
    have hsliceZ : fderiv ℝ g z = parametricStateFDeriv f p z :=
      fderiv_state_slice_eq_parametricStateFDeriv
        (hanalytic (p, z) hzK).differentiableAt
    rw [hsliceZ]
    change ‖parametricStateFDeriv f p z -
      parametricStateFDeriv f p a‖ ≤ C * ‖x‖
    have hcomp :
        parametricStateFDeriv f p z - parametricStateFDeriv f p a =
          (fderiv ℝ f (p, z) - fderiv ℝ f (p, a)) ∘L
            ContinuousLinearMap.inr ℝ P E := by
      ext v
      simp [parametricStateFDeriv]
    rw [hcomp]
    calc
      ‖(fderiv ℝ f (p, z) - fderiv ℝ f (p, a)) ∘L
          ContinuousLinearMap.inr ℝ P E‖ ≤
          ‖fderiv ℝ f (p, z) - fderiv ℝ f (p, a)‖ := by
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (by simpa only [mul_one] using
                (mul_le_mul_of_nonneg_left
                  (ContinuousLinearMap.norm_inr_le_one ℝ P E) (norm_nonneg
                    (fderiv ℝ f (p, z) - fderiv ℝ f (p, a)))))
      _ ≤ C * ‖(p, z) - (p, a)‖ := hderiv (p, a) ha (p, z) hzK
      _ = C * ‖z - a‖ := by simp [Prod.norm_mk]
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left hzg hC
  have hmvt := (convex_segment a (a + x)).norm_image_sub_le_of_norm_fderiv_le'
    (s := segment ℝ a (a + x)) (f := g) (x := a) (y := a + x)
    (C := C * ‖x‖) (φ := D) hdiff hbound
    (left_mem_segment ℝ a (a + x)) (right_mem_segment ℝ a (a + x))
  simpa only [parametricQuadraticRemainder, g, D, add_sub_cancel_left,
    pow_two, mul_assoc] using hmvt

/-- The moving-base Taylor remainder is Lipschitz on every state ball, with
the standard `C * (norm x + norm y)` coefficient. -/
theorem parametricQuadraticRemainder_dist_le
    {f : P × E → F} {K : Set (P × E)} {C : ℝ}
    (hC : 0 ≤ C) (hK : Convex ℝ K)
    (hanalytic : ∀ z ∈ K, AnalyticAt ℝ f z)
    (hderiv : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * ‖y - x‖)
    {p : P} {a x y : E}
    (ha : (p, a) ∈ K) (hax : (p, a + x) ∈ K)
    (hay : (p, a + y) ∈ K) :
    dist (parametricQuadraticRemainder f p a x)
        (parametricQuadraticRemainder f p a y) ≤
      C * (‖x‖ + ‖y‖) * dist x y := by
  let g : E → F := fun z ↦ f (p, z)
  let D : E →L[ℝ] F := parametricStateFDeriv f p a
  have hdiff : ∀ z ∈ segment ℝ (a + y) (a + x),
      DifferentiableAt ℝ g z := by
    intro z hz
    have hzK : (p, z) ∈ K :=
      joint_mem_segment_of_state_mem_segment hK hay hax hz
    have hinsert : HasFDerivAt (fun y : E ↦ (p, y))
        (ContinuousLinearMap.inr ℝ P E) z :=
      (hasFDerivAt_const (x := z) (c := p)).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) z)
    exact (hanalytic (p, z) hzK).differentiableAt.comp z
      hinsert.differentiableAt
  have hbound : ∀ z ∈ segment ℝ (a + y) (a + x),
      ‖fderiv ℝ g z - D‖ ≤ C * (‖x‖ + ‖y‖) := by
    intro z hz
    have hzK : (p, z) ∈ K :=
      joint_mem_segment_of_state_mem_segment hK hay hax hz
    have hzTranslate : z - a ∈ segment ℝ y x := by
      rw [← mem_segment_translate ℝ a]
      simpa only [add_sub_cancel] using hz
    have hyBall : y ∈ Metric.closedBall (0 : E) (max ‖x‖ ‖y‖) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_max_right _ _
    have hxBall : x ∈ Metric.closedBall (0 : E) (max ‖x‖ ‖y‖) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_max_left _ _
    have hzBall := (convex_closedBall (0 : E) (max ‖x‖ ‖y‖)
      ).segment_subset hyBall hxBall hzTranslate
    have hza : ‖z - a‖ ≤ ‖x‖ + ‖y‖ := by
      have hmax : max ‖x‖ ‖y‖ ≤ ‖x‖ + ‖y‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg y))
          (le_add_of_nonneg_left (norm_nonneg x))
      have hnormmax : ‖z - a‖ ≤ max ‖x‖ ‖y‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hzBall
      exact hnormmax.trans hmax
    have hsliceZ : fderiv ℝ g z = parametricStateFDeriv f p z :=
      fderiv_state_slice_eq_parametricStateFDeriv
        (hanalytic (p, z) hzK).differentiableAt
    rw [hsliceZ]
    change ‖parametricStateFDeriv f p z -
      parametricStateFDeriv f p a‖ ≤ C * (‖x‖ + ‖y‖)
    have hcomp :
        parametricStateFDeriv f p z - parametricStateFDeriv f p a =
          (fderiv ℝ f (p, z) - fderiv ℝ f (p, a)) ∘L
            ContinuousLinearMap.inr ℝ P E := by
      ext v
      simp [parametricStateFDeriv]
    rw [hcomp]
    calc
      ‖(fderiv ℝ f (p, z) - fderiv ℝ f (p, a)) ∘L
          ContinuousLinearMap.inr ℝ P E‖ ≤
          ‖fderiv ℝ f (p, z) - fderiv ℝ f (p, a)‖ := by
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (by simpa only [mul_one] using
                (mul_le_mul_of_nonneg_left
                  (ContinuousLinearMap.norm_inr_le_one ℝ P E) (norm_nonneg
                    (fderiv ℝ f (p, z) - fderiv ℝ f (p, a)))))
      _ ≤ C * ‖(p, z) - (p, a)‖ := hderiv (p, a) ha (p, z) hzK
      _ = C * ‖z - a‖ := by simp [Prod.norm_mk]
      _ ≤ C * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left hza hC
  have hmvt := (convex_segment (a + y) (a + x)
    ).norm_image_sub_le_of_norm_fderiv_le'
      (s := segment ℝ (a + y) (a + x)) (f := g)
      (x := a + y) (y := a + x)
      (C := C * (‖x‖ + ‖y‖)) (φ := D) hdiff hbound
      (left_mem_segment ℝ (a + y) (a + x))
      (right_mem_segment ℝ (a + y) (a + x))
  rw [dist_eq_norm, dist_eq_norm]
  have hremainderDiff :
      parametricQuadraticRemainder f p a x -
          parametricQuadraticRemainder f p a y =
        f (p, a + x) - f (p, a + y) - D ((a + x) - (a + y)) := by
    change
      (f (p, a + x) - f (p, a) - D x) -
          (f (p, a + y) - f (p, a) - D y) = _
    rw [map_sub]
    simp only [map_add]
    abel
  rw [hremainderDiff]
  simpa only [g, D, add_sub_add_left_eq_sub] using hmvt

end

end ProofProject
