module

public import RestartedCG.PrescribedRawPolynomialStepStatement
public import RestartedCG.ExactSignedWeightRealizationStatement
public import ProofProject.GeneralSquaredWeightOrbit

@[expose] public section


open ProofProject Filter
open scoped Topology

namespace ForsytheCG

/-- Add the exact odd restart to the specified raw two-step orbit and
realize the same data as a signed diagonal CG trajectory. -/
def PrescribedRawWeightOrbit : Prop :=
  ∀ (q : ℝ) (even : ℕ → Fin 8 → ℝ),
    let lam := fun i ↦ prescribedParametricNode i q
    let step := fun v ↦ prescribedJointRawRestart (q,v)
    let odd := fun k ↦ step (even k)
    let W := interleaveSequences even odd
    let p := fun k ↦ prescribedJointResidualPolynomial q (W k)
    let A := Matrix.diagonal lam
    let b := fun i ↦ Real.sqrt (even 0 i)
    Function.Injective lam → (∀ i, lam i ∈ Set.Ioo 1 10) →
    (∀ k i, 0 < even k i) → (∀ k, ∑ i, even k i = 1) →
    (∀ k i, prescribedJointResidualFactor i (q,even k) ≠ 0) →
    (∀ k, (prescribedJointGram (q,even k)).det ≠ 0 ∧ (prescribedJointGram (q,odd k)).det ≠ 0) →
    (∀ k, 0 < prescribedJointRawNormalization (q,even k) ∧
          0 < prescribedJointRawNormalization (q,odd k)) →
    (∀ k, even (k+1) = step (odd k)) →
    (¬ ∃ limit, Tendsto even atTop (𝓝 limit)) →
    ∃ x : ℕ → RealVector 8,
      A.PosDef ∧ x 0 = 0 ∧ euclideanNorm b = 1 ∧
      IsRestartedCGTrajectory 4 A b 0 x ∧ NeverTerminates A b x ∧
      (∀ k, residual A b (x k) = polynomialResidualOrbit lam (even 0) p k) ∧
      (∀ k i, residual A b (x k) i ≠ 0) ∧
      (∀ k, spectralWeight (normalizedResidual A b (x k)) = W k) ∧
      ¬ ∃ y : RealVector 8, ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) y

end ForsytheCG
