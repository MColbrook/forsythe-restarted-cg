module

public import RestartedCG.PrescribedSampledFloquetOrbitStatement
public import RestartedCG.PrescribedFloquetForcing
public import RestartedCG.PrescribedFloquetExactOrbit

@[expose] public section


namespace ForsytheCG

theorem prescribedSampledFloquetOrbit : PrescribedSampledFloquetOrbit := by
  intro E I _ _ _ _ F R G G' γ P Q B S weight K D δ τ t w A error admissible
    hS hComm hB hStable hOther hPQ hTime hG hF hR hPos
  obtain ⟨NL,RM,hStep,hVal,hLip⟩ :=
    prescribedFloquetForcing E F R G G' γ P Q B hB hPQ hTime hG hF hR
  have hCU : Commute B (1-S) := (Commute.one_right B).sub_right hComm
  have hSum : S+(1-S) = 1 := by abel
  have hCross : S*(1-S) = 0 := by rw [mul_sub,mul_one,hS,sub_self]
  have hK : 0 ≤ K := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  exact prescribedFloquetExactOrbit E I (fun k ↦ F (t k)) (γ ∘ τ) (P ∘ τ) (Q ∘ τ)
    B S (1-S) NL RM (fun k ↦ weight (t k)) K hComm hCU hSum hS hCross hB hStable hOther
    hVal hLip hK (fun k ↦ ⟨(hPQ (τ k)).2.2.1,(hPQ (τ k)).2.2.2,(hPQ (τ k)).1⟩) hStep hPos

end ForsytheCG
