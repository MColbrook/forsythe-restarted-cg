module

public import RestartedCG.PeriodBlockOrbitRecoveryStatement
public import RestartedCG.TimeIndexedOrbit
public import RestartedCG.IntegerPeriodBoundaries
public import RestartedCG.PeriodicPhaseRounding
public import RestartedCG.GeometricBlockDecay

@[expose] public section


namespace ForsytheCG

theorem periodBlockOrbitRecovery : PeriodBlockOrbitRecovery := by
  intro E _ U γ F u N T ρ φ C K hN hT hNGap hρT hρ1 hC hPer hLip b hBlock hLocal η
  have hN₀ : 0 < N := by omega
  have hρ : 0 < ρ := (Real.exp_pos _).trans hρT
  have hη : 0 < η := div_pos (neg_pos.mpr (Real.log_neg hρ hρ1)) hT
  obtain ⟨hb₀, hb, hCover⟩ := integerPeriodBoundaries N T hT hNGap
  obtain ⟨z, hRec, _, hRecover⟩ := recoverTimeIndexedOrbit E F b u hb hBlock
  refine ⟨hη, z, ?_⟩
  intro n hn
  obtain ⟨j, hj, hj'⟩ := hCover n hn
  have hn₀ : 0 < n := hN₀.trans_le hn
  have hz := hRecover j n hj hj'.le
  obtain ⟨hU, hDist⟩ := hLocal j n hj hj'
  have hbStart : b 0 = N := hb₀
  refine ⟨by simpa only [hz] using hU, hRec n (by simpa only [hbStart] using hn), ?_⟩
  have hPhase := periodicPhaseRounding E γ T φ K N j n hT hN₀ hn₀ hPer hLip
  have hDecay := (geometricBlockDecay N j n T ρ hN hT hρT hρ1 hj hj'.le).2
  let a := γ (Real.log ((n : ℝ) / b j) + φ)
  let q := γ (Real.log ((n : ℝ) / N) + φ)
  have hExtra : 0 ≤ (K : ℝ) * ρ ^ j := mul_nonneg K.coe_nonneg (pow_nonneg hρ.le _)
  calc
    dist (z n) q ≤ dist (z n) a + dist a q := dist_triangle _ _ _
    _ ≤ C * (ρ ^ j + (b j : ℝ)⁻¹) + K * (b j : ℝ)⁻¹ := by
      exact add_le_add (by simpa only [hz] using hDist) hPhase
    _ ≤ (C + K) * (ρ ^ j + (b j : ℝ)⁻¹) := by linarith only [hExtra]
    _ ≤ _ := mul_le_mul_of_nonneg_left hDecay (add_nonneg hC K.coe_nonneg)

end ForsytheCG
