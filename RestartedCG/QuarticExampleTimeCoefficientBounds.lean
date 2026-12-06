module

public import RestartedCG.QuarticExampleTimeCoefficientBoundsStatement
public import RestartedCG.QuarticExampleTimeTaylor

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

open ProofProject

private theorem integralKernel (n : ℕ) :
    (∫ s in (0 : ℝ)..1, (Nat.factorial n : ℝ)⁻¹ * (1 - s)^n) = (Nat.factorial (n + 1) : ℝ)⁻¹ := by
  let H := fun s : ℝ ↦ -(1 - s) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hD (s : ℝ) : HasDerivAt H ((Nat.factorial n : ℝ)⁻¹ * (1 - s) ^ n) s := by
    have hz := ((((hasDerivAt_id s).const_sub 1).pow (n + 1)).neg).div_const
      (Nat.factorial (n + 1) : ℝ)
    apply hz.congr_deriv
    simp only [id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hf, hn]
    <;> ring
  have hF : IntervalIntegrable (fun s : ℝ ↦ (Nat.factorial n : ℝ)⁻¹ * (1 - s) ^ n) volume 0 1 := by
    have hc : Continuous (fun s : ℝ ↦ (Nat.factorial n : ℝ)⁻¹ * (1 - s) ^ n) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hD s) hF]
  simp [H, Nat.succ_ne_zero, div_eq_mul_inv]

theorem prescribedTimeCoefficient_eq_zeroTimeRemainder
    (d : RestartFourAlgebraicData) (n : ℕ) :
    prescribedTimeTaylorCoefficient d (n + 1) = prescribedTimeTaylorRemainder d n 0 := by
  funext x
  unfold prescribedTimeTaylorCoefficient prescribedTimeTaylorRemainder
  simp only [mul_zero, intervalIntegral.integral_smul_const, integralKernel]

theorem prescribedTimeTaylorCoefficientBounds : PrescribedTimeTaylorCoefficientBounds := by
  intro α c v qStar omega d hd q hq z ha hz n hn
  rw [prescribedTimeCoefficient_eq_zeroTimeRemainder]
  exact (prescribedTimeTaylorRemainderBound α c v qStar omega hd q hq 0 z ha hz
    (by simp [supplementDyadic]) n hn).2

end ForsytheCG
