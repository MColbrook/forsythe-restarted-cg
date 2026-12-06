module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section


open Filter Asymptotics
open scoped Topology

namespace ForsytheCG

/-- The joint zero-scale derivative follows from the exact quadratic
remainder bound, even if only its size is known there. -/
theorem prescribedWeightedTimeDifferential
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F R : ℝ × Z → Z) (G : Z → Z) (z : Z) (B : ℝ)
    (hB : 0 ≤ B) (hG : ContinuousAt G z)
    (h : ∀ᶠ pt in 𝓝 ((0 : ℝ),z),
      F pt = pt.2 + pt.1 • G pt.2 + pt.1^2 • R pt ∧ ‖R pt‖ ≤ B) :
    HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ Z).smulRight (G z) +
      ContinuousLinearMap.snd ℝ ℝ Z) (0,z) := by
  let Φ := (ContinuousLinearMap.fst ℝ ℝ Z).smulRight (G z) +
    ContinuousLinearMap.snd ℝ ℝ Z
  have h0 : F (0,z) = z := by
    have he := h.self_of_nhds.1
    simpa using he
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  let A := fun pt : ℝ × Z ↦ ‖G pt.2 - G z‖ + B * ‖pt.1‖
  have ha : ContinuousAt A (0,z) :=
    ((hG.comp continuousAt_snd).sub continuousAt_const).norm.add
      (continuousAt_const.mul continuousAt_fst.norm)
  have haz : A (0,z) = 0 := by simp [A]
  have hSmall : ∀ᶠ pt in 𝓝 ((0 : ℝ),z), A pt < c := by
    exact ha.eventually (Iio_mem_nhds (by rw [haz]; exact hc))
  filter_upwards [h,hSmall] with pt hp hs
  have he :
      F pt - F (0,z) - Φ (pt - (0,z)) =
        pt.1 • (G pt.2 - G z) + pt.1^2 • R pt := by
    have hΦ : Φ (pt - (0,z)) = pt.1 • G z + (pt.2-z) := by
      simp [Φ]
    rw [hp.1,h0,hΦ,smul_sub]
    abel
  have ht : ‖pt.1‖ ≤ ‖pt - ((0 : ℝ),z)‖ := by simp [Prod.norm_def]
  rw [he]
  calc
    _ ≤ ‖pt.1 • (G pt.2 - G z)‖ + ‖pt.1^2 • R pt‖ := norm_add_le _ _
    _ ≤ ‖pt.1‖ * A pt := by
      rw [norm_smul, norm_smul, norm_pow]
      calc
        _ ≤ ‖pt.1‖ * ‖G pt.2 - G z‖ + ‖pt.1‖^2 * B :=
          by
            have hR := mul_le_mul_of_nonneg_left hp.2 (sq_nonneg ‖pt.1‖)
            linarith only [hR]
        _ = _ := by unfold A; ring
    _ ≤ ‖pt.1‖ * c := mul_le_mul_of_nonneg_left hs.le (norm_nonneg _)
    _ ≤ c * ‖pt - ((0 : ℝ),z)‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ht hc.le

end ForsytheCG
