module

public import RestartedCG.BarePureCoreReturnRemaindersStatement
public import RestartedCG.BareAdjacentCoreRemainders
public import RestartedCG.BareCoreFactorChartAnalytic
public import RestartedCG.GenericCoreTwoChartRemainder
public import RestartedCG.BareFullReturnAnalyticAtCore

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem barePureCoreReturnRemainders : BarePureCoreReturnRemainders := by
  intro E _ _ s hs ξ w η p c w₁ z G Δ iU U C₁ hξ hw hInj hMass hc hG hG₁ hProd
  let w₂ (x : E) := generalMonicSquaredWeightMap s (ξ x) (w₁ x)
  let w₃ (x : E) := generalMonicSquaredWeightMap s (ξ x) (w₂ x)
  let z₁ (x : E) := bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x) (w₁ x)
  let z₂ (x : E) := bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x) (w₂ x)
  obtain ⟨hE, hE₁, hCycle⟩ :=
    bareCoreTwoCycle s (ξ p) (w p) c (by omega) hc.ne' hMass hG hG₁ hProd
  have hCycle' : w₂ p = w p := hCycle
  have hNext : w₃ p = w₁ p := by
    change generalMonicSquaredWeightMap s (ξ p) (w₂ p) = _
    rw [hCycle']
  have hG₂ : (finiteMomentGram s (ξ p) (w₂ p)).det ≠ 0 := by rw [hCycle']; exact hG
  have hG₃ : (finiteMomentGram s (ξ p) (w₃ p)).det ≠ 0 := by rw [hNext]; exact hG₁
  have hEpos : 0 < canonicalMonicEnergy s (ξ p) (w p) := by rw [hE]; exact hc
  have hE₁pos : 0 < C₁ p := by change 0 < canonicalMonicEnergy s (ξ p) (w₁ p); rw [hE₁]; exact hc
  have hE₂pos : 0 < canonicalMonicEnergy s (ξ p) (w₂ p) := by rw [hCycle']; exact hEpos
  have hE₃pos : 0 < canonicalMonicEnergy s (ξ p) (w₃ p) := by rw [hNext]; exact hE₁pos
  obtain ⟨_, hW₁⟩ := bareMonicEnergyAndWeightAnalytic s ξ w p hξ hw hG hEpos.ne'
  have hw₁ := analyticAt_pi_iff.mp hW₁
  obtain ⟨hEnergy₁, _⟩ := bareMonicEnergyAndWeightAnalytic s ξ w₁ p hξ hw₁ hG₁ hE₁pos.ne'
  have hz : AnalyticAt ℝ z p := bareCoreFactorChartAnalytic E s (by omega) ξ w p hξ hw hG hG₁ hEpos.ne'
  have hU : AnalyticAt ℝ U p := (analyticAt_pi_iff.mp (analyticAt_snd.comp hz)) iU
  obtain ⟨RA, R₀, hRA, hR₀, hAdj₀⟩ :=
    bareAdjacentCoreRemainders E s hs ξ w p hξ hw hInj hG hG₁ hG₂ hEpos hE₁pos hE₂pos
  obtain ⟨_, R₁, _, hR₁, hAdj₁⟩ :=
    bareAdjacentCoreRemainders E s hs ξ w₁ p hξ hw₁ hInj hG₁ hG₂ hG₃ hE₁pos hE₂pos hE₃pos
  let RB (x : E) := R₀ x + (1 + U x * R₀ x iU)^2 • R₁ x
  have hRB : AnalyticAt ℝ RB p :=
    hR₀.add (((analyticAt_const.add (hU.mul ((analyticAt_pi_iff.mp hR₀) iU))).pow 2).smul hR₁)
  refine ⟨RA, RB, hRA, hRB, ?_⟩
  filter_upwards [hAdj₀, hAdj₁, hEnergy₁.continuousAt.eventually
    (compl_singleton_mem_nhds_iff.mpr hE₁pos.ne')] with x hx₀ hx₁ hxEnergy
  have h₀ : (z₁ x).2 - (z x).2 = (U x)^2 • R₀ x := hx₀.2
  have h₁ : (z₂ x).2 - (z₁ x).2 = ((z₁ x).2 iU)^2 • R₁ x := hx₁.2
  have hu₀ := congrFun h₀ iU
  have hu₁ := congrFun h₁ iU
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu₀ hu₁
  have hTwo := (genericCoreTwoChartRemainder (Fin s → ℝ) (U x) ((z₁ x).2 iU) ((z₂ x).2 iU)
    (R₀ x iU) (R₁ x iU) (z x).2 (z₁ x).2 (z₂ x).2 (R₀ x) (R₁ x) hu₀ hu₁ h₀ h₁).2
  have hReturn : G x = (z₂ x, 0) := bareFullFactorReturn_zero s (by omega) (ξ x) (w x) (η x) hxEnergy
  rw [hReturn]
  refine ⟨?_, sub_eq_iff_eq_add.mp hTwo |>.trans (add_comm _ _), rfl⟩
  have hRoot : (z₂ x).1 - (z x).1 =
      2*U x*(Δ x).eval (z x).1 / C₁ x + (U x)^2 * RA x := hx₀.1
  have h := sub_eq_iff_eq_add.mp hRoot
  linarith only [h]

end RestartedCG
