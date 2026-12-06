module

public import RestartedCG.RealizedReturnRescalingStatement
public import ProofProject.TwoRestartRealizedCurrentRemainderExtension

@[expose] public section


namespace RestartedCG

open ProofProject Filter

theorem rawWeightedScale : rawWeightedScaleStatement := by
  intro s source q t z
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [twoRestartCurrentScalarToRawPhase, twoRestartCurrentRealPhysicalScaleState]
  · simp [twoRestartCurrentScalarToRawPhase, twoRestartCurrentRealPhysicalScaleState,
      ScalarHopfLeadingGerm.equilibrium,
      twoRestartPhaseIntrinsicBase, twoRestartNormalUIndex]
    exact sub_zero _
  · intro j
    simp only [twoRestartCurrentScalarToRawPhase, twoRestartCurrentRealPhysicalScaleState,
      scalarHopfStateA_stateJoin, twoRestartNormalVector_succ, scalarHopfStateB_stateJoin,
      ScalarHopfLeadingGerm.equilibrium]
    ring
  · intro g
    simp only [twoRestartCurrentRealPhysicalScaleState, scalarHopfStatePhi_stateJoin, mul_assoc]

theorem realizedLogReturnRescaling : realizedLogReturnRescalingStatement := by
  intro s configuration
  dsimp only
  let E := configuration.concreteCurrentRemainderExtension
  obtain ⟨r, C, hr, hC, hball, _hLipschitz⟩ :=
    AnalyticAt.exists_uniform_value_fderiv_closedBall E.extension_analyticAt
  refine ⟨E.extension, r, C, hr, hC, E.extension_analyticAt, hball, ?_⟩
  filter_upwards [E.eventually_eq_invNat] with x hx
  intro n hn ht
  have hx' : twoRestartCurrentExactLogRescaledRemainder configuration.regular.source
      configuration.regular.phase_coprime x.1.1 n x.1.2 = E.extension x := hx n hn ht
  rw [twoRestartCurrentExactLogRescaledReturn_decomposition _ _ hn, hx']

end RestartedCG

#print axioms RestartedCG.rawWeightedScale
#print axioms RestartedCG.realizedLogReturnRescaling
