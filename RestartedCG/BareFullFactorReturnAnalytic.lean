module

public import RestartedCG.BareFullFactorReturnAnalyticStatement
public import RestartedCG.BareCoreFactorChartAnalytic

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem bareFullFactorReturnAnalytic : BareFullFactorReturnAnalytic := by
  intro E _ _ s hs ξ w η e p nodes W W₁ W₂ V hξ hw hη he hG hH hG₁ hH₁ hMass hVG hVGPlus hVH
  have hNodes (i : BareFullNodes s) : AnalyticAt ℝ (fun x ↦ nodes x i) p := by
    cases i with
    | inl i => exact hξ i
    | inr i => exact hη i
  have hRemaining : AnalyticAt ℝ (fun x ↦ 1 - ∑ h, e x h) p :=
    analyticAt_const.sub (Finset.univ.analyticAt_fun_sum fun h _ ↦ he h)
  have hW (i : BareFullNodes s) : AnalyticAt ℝ (fun x ↦ W x i) p := by
    cases i with
    | inl i => exact hRemaining.mul (hw i)
    | inr i => exact he i
  have hW₁ : AnalyticAt ℝ W₁ p :=
    (bareMonicEnergyAndWeightAnalytic s nodes W p hNodes hW hG hH).2
  have hW₂ : AnalyticAt ℝ W₂ p :=
    (bareMonicEnergyAndWeightAnalytic s nodes W₁ p hNodes
      (analyticAt_pi_iff.mp hW₁) hG₁ hH₁).2
  have hCoreMass : AnalyticAt ℝ (fun x ↦ ∑ j : Fin (s+2), W₂ x (.inl j)) p :=
    Finset.univ.analyticAt_fun_sum (fun j _ ↦ (analyticAt_pi_iff.mp hW₂) (.inl j))
  have hV (i : Fin (s+2)) : AnalyticAt ℝ (fun x ↦ V x i) p :=
    ((analyticAt_pi_iff.mp hW₂) (.inl i)).div hCoreMass hMass
  exact (bareCoreFactorChartAnalytic E s hs ξ V p hξ hV hVG hVGPlus hVH).prod
    (AnalyticAt.pi fun h ↦ (analyticAt_pi_iff.mp hW₂) (.inr h))

end RestartedCG
