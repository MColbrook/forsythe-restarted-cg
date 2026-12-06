module

public import RestartedCG.PrescribedSeedReconstructionStatement
public import RestartedCG.ChebyshevCGStatement

@[expose] public section


open ProofProject Filter Set
open scoped Topology

namespace ForsytheCG

/-- The Chebyshev lift at every multiple of four uses the same exact
eight-node residuals and retains two distinct signed subsequential limits. -/
def PrescribedChebyshevSeed : Prop :=
  ∀ (q : ℝ) (even : ℕ → Fin 8 → ℝ) (d : ℕ), 0 < d →
  let lam := fun i ↦ prescribedParametricNode i q
  let W := interleaveSequences even (fun k ↦ prescribedJointRawRestart (q,even k))
  let p := fun k ↦ prescribedJointResidualPolynomial q (W k)
  let r := polynomialResidualOrbit lam (even 0) p
  Function.Injective lam → (∀ i, lam i ∈ Ioo 1 10) →
  (∀ k, (prescribedJointGram (q,W k)).det ≠ 0 ∧ 0 < prescribedJointRawNormalization (q,W k)) →
  (∀ k i, r k i ≠ 0) →
  (∀ k, normalizedSquaredWeight (r k) = W k) →
  (¬ ∃ limit, Tendsto even atTop (𝓝 limit)) →
  ∃ x : Fin 8 → Fin d → ℝ, ∃ e : Fin 8 × Fin d ≃ Fin (8*d),
    (∀ i a, x i a ∈ Ioo 0 2) ∧
    (∀ i a, (RestartedCG.chebyshevMap d).eval (x i a) = lam i) ∧
    Function.Injective (fun ia : Fin 8 × Fin d ↦ x ia.1 ia.2) ∧
    let A := Matrix.diagonal (fun j ↦ x (e.symm j).1 (e.symm j).2)
    ∃ (b : RealVector (8*d)) (u : ℕ → RealVector (8*d)),
      A.PosDef ∧ (∀ i a, b (e (i,a)) = Real.sqrt (even 0 i) / Real.sqrt d) ∧ u 0 = 0 ∧
      IsRestartedCGTrajectory (4*d) A b 0 u ∧ NeverTerminates A b u ∧
      (∀ k i a, residual A b (u k) (e (i,a)) = r k i / Real.sqrt d) ∧
      (∀ k j, residual A b (u k) j ≠ 0) ∧
      ∃ y z : RealVector (8*d), y ≠ z ∧ ∃ j₁ j₂ : ℕ → ℕ, StrictMono j₁ ∧ StrictMono j₂ ∧
        ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (u (2*j₁ k))) y ∧
        ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (u (2*j₂ k))) z

end ForsytheCG
