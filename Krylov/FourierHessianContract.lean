module
public import RestartedCG.CertifiedQuarticExampleStatement

@[expose] public section
noncomputable section
namespace KrylovTheorems
open ProofProject ForsytheCG Set

def FourierOperatorBounds {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (H : E × ℝ → Y) : Prop :=
  let D := fun y : E × ℝ ↦ fderiv ℝ (fun u ↦ H (u,y.2)) y.1
  (∀ y : E × ℝ, ‖y‖ ≤ supplementDyadic (-350000000) → ContDiffAt ℝ 2 H y) ∧
  (∀ ε : ℝ, |ε| ≤ prescribedAmplitude →
    ‖deriv (fun t : ℝ ↦ H (0,t)) ε‖ < supplementDyadic 70000000) ∧
  (∀ u : E, ‖u‖ ≤ supplementDyadic (-350000000) → ∀ ε : ℝ, |ε| ≤ prescribedAmplitude →
    ‖fderiv ℝ (fun w ↦ D (w,ε)) u‖ +
      ‖deriv (fun t : ℝ ↦ D (u,t)) ε‖ < supplementDyadic 70000000) ∧
  (∃ D₀ : E ≃L[ℝ] Y, HasFDerivAt (fun u ↦ H (u,0)) D₀.toContinuousLinearMap 0 ∧
    ‖D₀.symm.toContinuousLinearMap‖ < supplementDyadic 60800001 ∧
    supplementDyadic 60800001 < supplementDyadic 70000000) ∧
  prescribedHopfRadius = supplementDyadic (-359999999) ∧
  ∃! u : E, ‖u‖ ≤ prescribedHopfRadius ∧ H (u,prescribedAmplitude) = 0

/-- Ambient derivatives and the strict estimates for the normalized periodic
H¹-to-L² operator of the selected quartic, with the inverse at zero and
the unique zero in the prescribed closed ball at positive amplitude. -/
def QuarticFourierHessian : Prop :=
  let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
  let G := fun q x ↦ prescribedEuclideanWeightField d (q,x)
  let z := prescribedStateEquiv ∘ prescribedWeightedCenter d
  ∃ (C : PrescribedComplexVectorCoordinates 7) (a : PeriodicComplexVector 7 →L[ℝ] ℂ),
    (∀ x, a x = x.ofLp 0) ∧ (∀ x i, (C.conj x).ofLp i = star (x.ofLp i)) ∧
    let X := (realPeriodicFirstMode C.conj a).ker
    ∃ profiles : PrescribedHopfProfiles X (PeriodicRealVector 7),
      PrescribedConfigurationProfileSelection d C a profiles ∧
      FourierOperatorBounds (fun y : (X × ℝ × ℝ) × ℝ ↦
        prescribedHopfOperator G z d.qStar d.omegaStar profiles y.1 y.2)

end KrylovTheorems
