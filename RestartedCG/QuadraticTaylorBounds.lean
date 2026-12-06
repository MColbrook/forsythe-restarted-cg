module

public import RestartedCG.QuadraticTaylorBoundsStatement

@[expose] public section


open Metric Set

namespace ForsytheCG

theorem quadraticTaylorBounds : QuadraticTaylorBounds := by
  intro E _ _ G G' p r D Q hr hD hDer hVar
  have hQ (v : E) (hv : ‖v‖ ≤ r) : HasFDerivAt Q (G' (p+v)-G' p) v := by
    have hComp : HasFDerivAt (fun s : E ↦ G (p+s)) (G' (p+v)) v := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
        (hDer v hv).comp v ((hasFDerivAt_id v).const_add p)
    exact (hComp.sub_const (G p)).sub (G' p).hasFDerivAt
  have hLip (a : ℝ) (ha : a ≤ r) (v w : E) (hv : ‖v‖ ≤ a) (hw : ‖w‖ ≤ a) :
      ‖Q v-Q w‖ ≤ D * a * ‖v-w‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f' := fun x ↦ G' (p+x)-G' p) ?_ ?_
      (convex_closedBall (0 : E) a) (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hv)
    · exact fun x hx ↦ (hQ x ((mem_closedBall_zero_iff.mp hx).trans ha)).hasFDerivWithinAt
    · intro x hx
      have h := mem_closedBall_zero_iff.mp hx
      exact (hVar x (h.trans ha)).trans (mul_le_mul_of_nonneg_left h hD)
  have hQ₀ : Q 0 = 0 := by simp [Q]
  refine ⟨fun v hv ↦ ?_, fun v w hv hw ↦ ?_⟩
  · have h := hLip ‖v‖ hv v 0 le_rfl (by simpa only [norm_zero] using norm_nonneg v)
    rw [hQ₀, sub_zero, sub_zero, mul_assoc, ← pow_two] at h
    exact h
  · have h := hLip (max ‖v‖ ‖w‖) (max_le hv hw) v w (le_max_left _ _) (le_max_right _ _)
    apply h.trans
    have hm : max ‖v‖ ‖w‖ ≤ ‖v‖+‖w‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hD) (norm_nonneg _)

end ForsytheCG
