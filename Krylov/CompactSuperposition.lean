module
public import Mathlib

/-! Smooth substitution in the space of continuous functions on a compact space. -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KrylovAnalysis.CompactSuperposition
universe u
variable {K : Type*} {E F : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composition where the outer function is continuous along the inner map. -/
def post (f : E → F) (u : C(K,E)) : C(K,F) :=
  ContinuousMap.mkD (f ∘ u) 0

omit [CompactSpace K] [T2Space K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem post_apply {f : E → F} {u : C(K,E)} (h : ∀ k, ContinuousAt f (u k)) (k : K) :
    post f u k = f (u k) :=
  ContinuousMap.mkD_apply_of_continuous <| continuous_iff_continuousAt.mpr
    (fun t ↦ (h t).comp u.continuous.continuousAt)

omit [T2Space K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem post_continuousOn {f : E → F} {S : Set E} (h : ContinuousOn f S) :
    ContinuousOn (post (K := K) f) {u | range ⇑u ⊆ S} := by
  apply ContinuousMap.continuousOn_mkD_of_uncurry
  exact h.comp continuous_eval.continuousOn (fun p hp ↦ hp.1 ⟨p.2,rfl⟩)

/-- Pointwise application of continuous fields of linear maps, in the supremum norm. -/
def applyField : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) :=
  let B (a : C(K,E →L[ℝ] F)) (v : C(K,E)) : C(K,F) :=
    ⟨fun k ↦ a k (v k), a.continuous.clm_apply v.continuous⟩
  let M : C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) := LinearMap.mk₂ ℝ B
    (fun a b v ↦ by ext k; rfl) (fun c a v ↦ by ext k; rfl)
    (fun a v w ↦ by ext k; exact (a k).map_add _ _)
    (fun c a v ↦ by ext k; exact (a k).map_smul _ _)
  M.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K,E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F)) 1 (by
      intro a v
      rw [one_mul]
      refine (ContinuousMap.norm_le (B a v) (mul_nonneg (norm_nonneg a) (norm_nonneg v))).2 ?_
      intro k
      exact ((a k).le_opNorm (v k)).trans (mul_le_mul (a.norm_coe_le_norm k)
        (v.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _)))

omit [T2Space K] in
private theorem hasFDerivAt_of_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → C(K,F)} {D : X → X →L[ℝ] C(K,F)} {x : X} (hc : ContinuousAt D x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ k : K, HasFDerivAt (fun z ↦ g z k)
      ((ContinuousMap.evalCLM ℝ k).comp (D y)) y) : HasFDerivAt g (D x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hd.and (hc (ball_mem_nhds _ hε)))
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro k
  let ev : C(K,F) →L[ℝ] F := ContinuousMap.evalCLM ℝ k
  have hnorm : ‖ev‖ ≤ 1 := ev.opNorm_le_bound zero_le_one (by
    intro v; simpa [ev] using v.norm_coe_le_norm k)
  apply (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun z ↦ g z k) (f' := fun z ↦ ev.comp (D z)) (φ := ev.comp (D x))
    (fun z hz ↦ ((hball z hz).1 k).hasFDerivWithinAt) _ (mem_ball_self hr) hy
  intro z hz
  rw [← ContinuousLinearMap.comp_sub]
  calc
    _ ≤ ‖ev‖ * ‖D z - D x‖ := ev.opNorm_comp_le _
    _ ≤ 1 * ‖D z - D x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ ε := by simpa only [one_mul, ← dist_eq_norm] using (hball z hz).2.le

/-- Smoothness of pointwise substitution near a map whose image lies in the smooth locus.
The supremum norm controls all evaluations with the same constant. -/
theorem contDiffAt_post (n : ℕ) {f : E → F} {u : C(K,E)}
    (h : ∀ t : K, ContDiffAt ℝ n f (u t)) : ContDiffAt ℝ n (post (K := K) f) u := by
  induction n generalizing F u with
  | zero =>
    let S := {a : E | ContDiffAt ℝ (0 : ℕ) f a}
    have hS {a : E} (ha : a ∈ S) : ContDiffAt ℝ 0 f a := ha
    have oS : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ ha ↦ (hS ha).eventually (by decide)
    have ho := ContinuousMap.isOpen_setOfPred_range_subset (X := K) oS
    have hu : range ⇑u ⊆ S := by rintro _ ⟨k,rfl⟩; exact h k
    exact contDiffAt_zero.mpr ⟨_,ho.mem_nhds hu,post_continuousOn (K := K)
      (fun _ ha ↦ (hS ha).continuousAt.continuousWithinAt)⟩
  | succ n ih =>
    let S := {a : E | ContDiffAt ℝ (n+1 : ℕ) f a}
    have hS {a : E} (ha : a ∈ S) : ContDiffAt ℝ (n+1 : ℕ) f a := ha
    have oS : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ ha ↦ (hS ha).eventually (by simp)
    let V := {v : C(K,E) | range ⇑v ⊆ S}
    have oV : IsOpen V := ContinuousMap.isOpen_setOfPred_range_subset oS
    have hu : u ∈ V := by rintro _ ⟨k,rfl⟩; exact h k
    let d := fderiv ℝ f
    let A := applyField (K := K) (E := E) (F := F)
    let D := fun v : C(K,E) ↦ A (post d v)
    have hj {a : E} (ha : a ∈ S) : ContDiffAt ℝ n d a := (hS ha).fderiv_right (by norm_num)
    have hDs (v : C(K,E)) (hv : v ∈ V) : ContDiffAt ℝ n D v := by
      have hA : ContDiffAt ℝ n (⇑A) (post d v) := (ContinuousLinearMap.contDiff
        (𝕜 := ℝ) (E := C(K,E →L[ℝ] F)) (F := C(K,E) →L[ℝ] C(K,F)) (n := n) A).contDiffAt
      exact hA.comp v (ih (f := d) (u := v) (fun k ↦ hj (hv ⟨k,rfl⟩)))
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨D, ⟨V,oV.mem_nhds hu,?_⟩, hDs u hu⟩
    intro v hv
    apply hasFDerivAt_of_eval (hDs v hv).continuousAt
    filter_upwards [oV.mem_nhds hv] with w hw
    intro k
    let ev : C(K,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ k
    have hwk : w k ∈ S := hw ⟨k,rfl⟩
    have deriv := ((hS hwk).differentiableAt (by simp)).hasFDerivAt.comp w ev.hasFDerivAt
    have eqFun : (fun y : C(K,E) ↦ f (ev y)) =ᶠ[𝓝 w] fun y ↦ post f y k := by
      filter_upwards [oV.mem_nhds hw] with y hy
      exact (post_apply (fun j ↦ (hS (hy ⟨j,rfl⟩)).continuousAt) k).symm
    have eqMap : (d (w k)).comp ev = (ContinuousMap.evalCLM ℝ k).comp (D w) := by
      ext y
      change d (w k) (y k) = post d w k (y k)
      rw [post_apply (fun j ↦ (hj (hw ⟨j,rfl⟩)).continuousAt)]
    rw [← eqMap]
    exact deriv.congr_of_eventuallyEq eqFun.symm

end KrylovAnalysis.CompactSuperposition
