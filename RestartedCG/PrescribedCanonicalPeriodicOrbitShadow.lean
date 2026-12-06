module

public import RestartedCG.PrescribedCanonicalPeriodicOrbitShadowStatement
public import RestartedCG.PrescribedCanonicalFloquetForRealOrbit
public import RestartedCG.GlobalLinearFundamental
public import RestartedCG.PrescribedFloquetTimeBounds
public import RestartedCG.PrescribedFloquetTrajectoryTime
public import RestartedCG.PrescribedSampledFloquetOrbit

@[expose] public section


open Filter Set NormedSpace
open scoped Topology

namespace ForsytheCG

set_option maxHeartbeats 2100000 in
theorem prescribedCanonicalPeriodicOrbitShadow : PrescribedCanonicalPeriodicOrbitShadow := by
  unfold PrescribedCanonicalPeriodicOrbitShadow
  intro E R Z C I F R₀ G G' G'' γ J Q T ω weight K D δ τ t w Jc A
    hT₁ hT₂ hFreq hSum hProjector hDisjoint hRank hNorm
    hPer hγ hDeriv hField hVar hTube hReturn hRemainder hWeight
  have hT : 0 < T := by linarith only [hT₁]
  let A₁ := fun u ↦ G'' (γ u) (G (γ u))
  obtain ⟨hAPer,hA,hγDefect⟩ := prescribedFloquetTrajectoryTime E G G' G'' γ T
    hPer hγ hDeriv hField
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun u ↦ (hA u).1.continuousAt
  obtain ⟨X,Y,hX0,hY0,hX,hY,hXY⟩ := globalLinearFundamental R A hAc
  obtain ⟨hOnePeriod,B,S,hWitness,hExp,hS,hComm,hB,hBPeriod,hDecay,hGrowth⟩ :=
    prescribedCanonicalFloquetForRealOrbit J A X Y Q T ω hT₁ hT₂ hFreq hSum hProjector hDisjoint hRank hNorm
      hAc.continuousOn hX0 (fun u _ ↦ hX u) (fun u _ ↦ (hXY u).1) (fun u _ ↦ hVar u)
  let P := fun u : ℝ ↦ X u*exp ((-u) • B)
  let Q₀ := fun u : ℝ ↦ exp (u • B)*Y u
  obtain ⟨hPPer,hQPer,hInv,hDer,hPQ,hTime⟩ :=
    prescribedFloquetTimeBounds R X Y A A₁ B T hT hX0 hExp.symm hAPer hXY hX hY
      (fun u ↦ (hA u).1) (fun u hu ↦ (hOnePeriod u hu).le)
      (fun u hu ↦ ⟨(hBPeriod u hu).1.le,(hBPeriod u hu).2.le⟩)
      hB.le (fun u ↦ (hA u).2)
  have hK : supplementDyadic 36300021 ≤ K :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hPQK (u : ℝ) : ‖P u‖ ≤ K ∧ ‖Q₀ u‖ ≤ K ∧ P u*Q₀ u = 1 ∧ Q₀ u*P u = 1 :=
    ⟨(hPQ u).1.le.trans hK,(hPQ u).2.1.le.trans hK,(hInv u).1,(hInv u).2.1⟩
  have hTime' (u v : ℝ) (hv : 0 ≤ v) :
      ‖γ u+v • G (γ u)-γ (u+v)‖ ≤ D^2*v^2 ∧
      ‖P (u+v)-P u‖ ≤ K*v ∧
      ‖P (u+v)-P u-v • (A u*P u-P u*B)‖ ≤ K*v^2 :=
    ⟨hγDefect u v hv,hTime u v hv⟩
  obtain ⟨hUnique,hConverges⟩ := prescribedSampledFloquetOrbit E I F R₀ G G' γ P Q₀ B S weight
    hS hComm hB.le hDecay hGrowth hPQK hTime' hTube hReturn hRemainder hWeight
  refine ⟨X,Y,B,S,hX0,hX,(fun u ↦ ⟨hY u,hXY u⟩),hExp,hS,hComm,hWitness,hUnique,?_⟩
  intro z hz
  refine ⟨?_,hConverges z hz⟩
  intro k
  have hRecover : P (τ k) (Q₀ (τ k) (z k-γ (τ k))) = z k-γ (τ k) := by
    change (P (τ k)*Q₀ (τ k)) (z k-γ (τ k)) = _
    rw [(hPQK (τ k)).2.2.1,ContinuousLinearMap.one_apply]
  rw [← hRecover]
  exact ((P (τ k)).le_opNorm _).trans
    (mul_le_mul (hPQK (τ k)).1 (hz.1 k) (norm_nonneg _) (zpow_pos (by norm_num) _).le)

end ForsytheCG
