module

public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


namespace ForsytheCG

/-- The first contraction from derivative bounds on the closed balls. The maps Dε, Duu and Duε
represent the indicated derivatives of (S.6.3). -/
def PrescribedHopfDerivativeContraction : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
  ∀ (H : E → ℝ → F) (D₀ : E ≃L[ℝ] F) (Du : E → ℝ → E →L[ℝ] F)
    (Dε : ℝ → ℝ →L[ℝ] F) (Duu : E → E →L[ℝ] (E →L[ℝ] F))
    (Duε : ℝ → ℝ →L[ℝ] (E →L[ℝ] F)),
    let S := Metric.closedBall (0 : E) prescribedHopfRadius
    let I := Set.Icc (0 : ℝ) prescribedAmplitude
    let C := supplementDyadic 70000000
    ‖D₀.symm.toContinuousLinearMap‖ ≤ C → H 0 0 = 0 →
    Du 0 0 = D₀.toContinuousLinearMap →
    (∀ a ∈ I, HasFDerivWithinAt (H 0) (Dε a) I a ∧ ‖Dε a‖ ≤ C) →
    (∀ u ∈ S, HasFDerivWithinAt (fun x ↦ H x prescribedAmplitude)
      (Du u prescribedAmplitude) S u) →
    (∀ u ∈ S, HasFDerivWithinAt (fun x ↦ Du x prescribedAmplitude)
      (Duu u) S u ∧ ‖Duu u‖ ≤ C) →
    (∀ a ∈ I, HasFDerivWithinAt (Du 0) (Duε a) I a ∧ ‖Duε a‖ ≤ C) →
    ∃! u : E, ‖u‖ ≤ prescribedHopfRadius ∧ H u prescribedAmplitude = 0

end ForsytheCG