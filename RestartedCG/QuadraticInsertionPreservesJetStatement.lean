module

public import RestartedCG.AnalyticInsertionJetStatement

@[expose] public section


namespace RestartedCG

/-- A second-order change of the insertion parameter does not alter the
first derivative of an analytic two-parameter multiplier. -/
def QuadraticInsertionPreservesJet : Prop :=
  ∀ (M : ℝ × ℝ → ℝ) (d : ℝ),
    AnalyticAt ℝ M (0,0) →
    HasDerivAt (fun t ↦ M (t,0)) d 0 →
    HasDerivAt (fun t ↦ M (t,t^2)) d 0

end RestartedCG
