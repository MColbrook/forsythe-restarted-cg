module
public import Mathlib

/-! Direction convergence under invertible linear changes of coordinates. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace KrylovAnalysis.DirectionMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def unit (x : E) := ‖x‖⁻¹ • x

theorem norm_unit {x : E} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  simp [unit,norm_smul,norm_ne_zero_iff.mpr hx]

theorem continuousAt_unit {x : E} (hx : x ≠ 0) : ContinuousAt unit x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

theorem unit_pos_smul (x : E) {c : ℝ} (hc : 0 < c) : unit (c • x) = unit x := by
  simp [unit, norm_smul, abs_of_pos hc, smul_smul,hc.ne']

theorem forward (T : E ≃L[ℝ] F) (r : ℕ → E) (hr : ∀ k, r k ≠ 0) {v : E}
    (hv : Tendsto (fun k => unit (r k)) atTop (𝓝 v)) :
    Tendsto (fun k => unit (T (r k))) atTop (𝓝 (unit (T v))) := by
  have hv₁ : ‖v‖=1 := tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hv)
    (by simpa only [Function.comp_def,norm_unit (hr _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
  have htv : T v ≠ 0 := (map_ne_zero_iff _ T.injective).2 fun h => by simpa [h] using hv₁
  have h (k) : unit (T (unit (r k))) = unit (T (r k)) := by
    change unit (T (‖r k‖⁻¹ • r k)) = _
    rw [map_smul,unit_pos_smul _ (inv_pos.mpr (norm_pos_iff.mpr (hr k)))]
  simpa only [Function.comp_def, h] using
    (continuousAt_unit htv).tendsto.comp (T.continuous.continuousAt.tendsto.comp hv)

theorem iff_convergence (T : E ≃L[ℝ] F) (r : ℕ → E) (hr : ∀ k, r k ≠ 0) :
    (∃ v, Tendsto (fun k => unit (T (r k))) atTop (𝓝 v)) ↔
      ∃ v, Tendsto (fun k => unit (r k)) atTop (𝓝 v) := by
  constructor
  · rintro ⟨v,hv⟩
    have h := forward T.symm (fun k => T (r k)) (fun k => (map_ne_zero_iff _ T.injective).2 (hr k)) hv
    exact ⟨_,by simpa using h⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,forward T r hr hv⟩

end KrylovAnalysis.DirectionMap
