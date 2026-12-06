module

public import RestartedCG.UniformInverseBranchesStatement

@[expose] public section


open Filter Set Metric
open scoped Topology NNReal

namespace ForsytheCG

private theorem doubleInverseFactor (m : NNReal) :
    (m⁻¹ - m⁻¹ / 2)⁻¹ = 2 * m := by
  have h : m⁻¹ - m⁻¹ / 2 = m⁻¹ / 2 := by
    calc
      m⁻¹ - m⁻¹ / 2 = (m⁻¹ / 2 + m⁻¹ / 2) - m⁻¹ / 2 := by rw [add_halves]
      _ = m⁻¹ / 2 := add_tsub_cancel_right _ _
  rw [h, inv_div, div_eq_mul_inv, inv_inv]

private theorem localBranchWithBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {f : E → E} {p : E} {A : E ≃L[ℝ] E} {M : NNReal}
    (hf : HasStrictFDerivAt f (A : E →L[ℝ] E) p)
    (hM : ‖(A.symm : E →L[ℝ] E)‖₊ ≤ M) :
    ∃ e : OpenPartialHomeomorph E E, (e : E → E) = f ∧ p ∈ e.source ∧
      LipschitzOnWith (2 * M) e.symm e.target := by
  obtain ⟨s, hp, hs, hApprox⟩ := hf.approximates_deriv_on_open_nhds
  let m := ‖(A.symm : E →L[ℝ] E)‖₊
  have hm : 0 < m := A.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton E)
  have hc : Subsingleton E ∨ m⁻¹ / 2 < m⁻¹ :=
    Or.inr (NNReal.half_lt_self (inv_ne_zero hm.ne'))
  let e := hApprox.toOpenPartialHomeomorph f s hc hs
  refine ⟨e, rfl, hp, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hxs : e.symm x ∈ s := e.map_target hx
  have hys : e.symm y ∈ s := e.map_target hy
  have h := (hApprox.antilipschitz hc).le_mul_dist ⟨e.symm x, hxs⟩ ⟨e.symm y, hys⟩
  change dist (e.symm x) (e.symm y) ≤
    ((m⁻¹ - m⁻¹ / 2)⁻¹ : NNReal) * dist (f (e.symm x)) (f (e.symm y)) at h
  have hfx : f (e.symm x) = x := e.right_inv hx
  have hfy : f (e.symm y) = y := e.right_inv hy
  rw [doubleInverseFactor, hfx, hfy] at h
  have hScale : (2 * m : NNReal) ≤ 2 * M :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hScale) dist_nonneg)

theorem uniformLocalInverseBranches : UniformLocalInverseBranches := by
  intro E _ _ _ _ f A K M hK hf
  classical
  choose e hEq hDom hLip using fun p : K ↦
    localBranchWithBound (hf p p.2).1 (hf p p.2).2
  have ht (p : K) : f p ∈ (e p).target := by
    rw [← hEq p]
    exact (e p).map_source (hDom p)
  choose R hR hBall using fun p : K ↦
    Metric.isOpen_iff.1 (e p).open_target (f p) (ht p)
  have hShrink (p : K) : (e p).source ∩ f ⁻¹' ball (f p) (R p / 2) ∈ 𝓝 (p : E) := by
    apply inter_mem ((e p).open_source.mem_nhds (hDom p))
    have hCont := (hf p p.2).1.continuousAt
    exact hCont (ball_mem_nhds (f p) (half_pos (hR p)))
  choose d hd hCentre using fun p : K ↦ Metric.mem_nhds_iff.1 (hShrink p)
  let V : K → Set E := fun p ↦ ball (p : E) (d p)
  obtain ⟨S, hCover⟩ := hK.elim_finite_subcover V (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hd _)⟩)
  have hRadius (s : Finset K) : ∃ r > 0, ∀ p ∈ s, r ≤ R p / 2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert p s _ ih =>
      obtain ⟨r, hr, hrmin⟩ := ih
      refine ⟨min r (R p / 2), lt_min hr (half_pos (hR p)), ?_⟩
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hrmin q hq)
  obtain ⟨r, hr, hrmin⟩ := hRadius S
  refine ⟨⋃ p ∈ S, V p, r, isOpen_iUnion fun p ↦ isOpen_iUnion fun _ ↦ isOpen_ball,
    hCover, hr, ?_⟩
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
  obtain ⟨hxDom, hxImg⟩ := hCentre p hx
  have hTarget : closedBall (f x) r ⊆ (e p).target := by
    intro y hy
    apply hBall p
    have ht := dist_triangle y (f x) (f p)
    have hyDist := mem_closedBall.1 hy
    have hxDist := mem_ball.1 hxImg
    exact mem_ball.2 (by linarith only [ht, hyDist, hxDist, hrmin p hp])
  refine ⟨(e p).symm, ?_, ?_, (hLip p).mono hTarget⟩
  · rw [← hEq p]
    exact (e p).left_inv hxDom
  · intro y hy
    rw [← hEq p]
    exact (e p).right_inv (hTarget hy)

end ForsytheCG
