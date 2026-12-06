module
public import Mathlib

/-! A fresh minimum residual cycle can always take a real Richardson step.
Strict positivity on the unit sphere gives a common contraction factor. -/
@[expose] public section
noncomputable section
open Filter Metric
open scoped Topology InnerProductSpace
namespace KrylovAnalysis.ResidualDecay
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H]

def scalar (B : H →L[𝕜] H) (v : H) : ℝ := RCLike.re (inner 𝕜 v (B v))/‖B v‖^2
def line (B : H →L[𝕜] H) (c : ℝ) (v : H) := v-(c : 𝕜) • B v

theorem strict_line (B : H →L[𝕜] H) (v : H) (hv : 0 < RCLike.re (inner 𝕜 v (B v))) :
    ‖line B (scalar B v) v‖ < ‖v‖ := by
  have hz : B v ≠ 0 := fun h => by simp [h] at hv
  have hp : 0 < ‖B v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hc : 0 < scalar B v := div_pos hv hp
  have hh : scalar B v * ‖B v‖^2 = RCLike.re (inner 𝕜 v (B v)) := by
    exact div_mul_cancel₀ _ hp.ne'
  have hsq : ‖line B (scalar B v) v‖^2 < ‖v‖^2 := by
    rw [line,@norm_sub_sq 𝕜,inner_smul_right,norm_smul,RCLike.norm_ofReal,
      abs_of_pos hc,RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,zero_mul,sub_zero,mul_pow]
    nlinarith [mul_pos hc hv,congrArg (fun t => scalar B v*t) hh]
  exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 2)) hsq

theorem uniform (B : H →L[𝕜] H) (hB : ∀ v : H, v ≠ 0 → 0 < RCLike.re (inner 𝕜 v (B v))) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ v : H, ∃ c : ℝ, ‖line B c v‖ ≤ ρ*‖v‖ := by
  letI : ProperSpace H := FiniteDimensional.proper 𝕜 H
  let S := Metric.sphere (0:H) 1
  by_cases hS : S.Nonempty
  · have hs (u) (hu : u ∈ S) : ‖u‖=1 := by simpa [S,Metric.mem_sphere,dist_zero_right] using hu
    have hne (u) (hu : u ∈ S) : u ≠ 0 := fun h => by simpa [h] using hs u hu
    have hpos (u) (hu : u ∈ S) : B u ≠ 0 := fun e => by have h := hB _ (hne u hu); simp [e] at h
    have cont : ContinuousOn (fun u => ‖line B (scalar B u) u‖) S := by
      intro u hu
      apply ContinuousAt.continuousWithinAt
      unfold line scalar
      have hc : ContinuousAt (fun w : H => RCLike.re (inner 𝕜 w (B w))/‖B w‖^2) u :=
        (RCLike.continuous_re.continuousAt.comp (continuousAt_id.inner B.continuous.continuousAt)).div
          (B.continuous.continuousAt.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpos u hu)))
      exact (continuousAt_id.sub ((RCLike.continuous_ofReal.continuousAt.comp hc).smul
        B.continuous.continuousAt)).norm
    obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0:H) 1).exists_isMaxOn hS cont
    refine ⟨_,norm_nonneg _,(strict_line B w (hB _ (hne w hw))).trans_eq (hs w hw),fun v => ?_⟩
    by_cases hz : v=0
    · exact ⟨0,by simp [line,hz]⟩
    let u := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr hz
    have hu : u ∈ S := by simp [S,u,mem_sphere,norm_smul,hv.ne']
    let c := scalar B u
    have he : line B c v = ((‖v‖ : ℝ) : 𝕜) • line B c u := by
      have hv' : ((‖v‖ : ℝ) : 𝕜) • u = v := by simp [u,smul_smul,hv.ne']
      simp only [line,smul_sub,hv',smul_comm (‖v‖ : 𝕜) (c : 𝕜),← B.map_smul, hv']
    refine ⟨c,?_⟩
    rw [he,norm_smul,RCLike.norm_ofReal,abs_of_pos hv,mul_comm]
    exact mul_le_mul_of_nonneg_right (hm hu) hv.le
  · refine ⟨0,le_rfl,zero_lt_one,fun v => ⟨0,?_⟩⟩
    have hz : v=0 := by
      by_contra hv
      exact hS ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v,by simp [S,mem_sphere,norm_smul,norm_ne_zero_iff.mpr hv]⟩
    simp [hz,line]

theorem geometric (B : H →L[𝕜] H) (hB : ∀ v : H, v ≠ 0 → 0 < RCLike.re (inner 𝕜 v (B v)))
    (r : ℕ → H) (hr : ∀ k c, ‖r (k+1)‖ ≤ ‖line B c (r k)‖) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ (∀ k, ‖r (k+1)‖ ≤ ρ*‖r k‖) ∧ Tendsto r atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hρ',hb⟩ := uniform B hB
  have step (k : ℕ) : ‖r (k+1)‖ ≤ ρ*‖r k‖ := by
    obtain ⟨c,hc⟩ := hb (r k)
    exact (hr k c).trans hc
  have bound (k : ℕ) : ‖r k‖ ≤ ρ^k * ‖r 0‖ := by
    induction k with
    | zero => simp
    | succ k ih => exact (step _).trans (by simpa [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left ih hρ)
  refine ⟨ρ,hρ,hρ',step,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun k => norm_nonneg _) bound
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').mul_const ‖r 0‖)

end KrylovAnalysis.ResidualDecay
