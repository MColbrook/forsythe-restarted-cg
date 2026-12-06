module

public import RestartedCG.PrescribedRawWeightOrbitStatement
public import RestartedCG.PrescribedEvenWeightNonconvergenceStatement
public import RestartedCG.QuarticExampleLiteralScalingStatement

@[expose] public section


open ProofProject Filter
open scoped Topology

namespace ForsytheCG

noncomputable def prescribedSampledStep (k : ℕ) : ℝ :=
  ((prescribedStart + k : ℕ) : ℝ)⁻¹

noncomputable def prescribedExactEvenWeights (d : RestartFourAlgebraicData) (q : ℝ)
    (z : ℕ → Fin 7 → ℝ) (k : ℕ) : Fin 8 → ℝ :=
  prescribedRawChartInv d q (prescribedWeightScale (prescribedSampledStep k) (z k))

/-- The two contractions' exact rescaled trajectory reconstructs the
signed SPD seed at restart length four. -/
def PrescribedSeedReconstruction : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar ω : ℝ),
  let d := restartFourDataOf α c v qStar ω
  IsRestartFourAlgebraicHopfCertificate d →
  ∀ (q T : ℝ) (center : Fin 4 → ℝ) (γ : ℝ → Fin 7 → ℝ) (z : ℕ → Fin 7 → ℝ),
    let even := prescribedExactEvenWeights d q z
    let odd := fun k ↦ prescribedJointRawRestart (q, even k)
    let W := interleaveSequences even odd
    let p := fun k ↦ prescribedJointResidualPolynomial q (W k)
    let lam := fun i ↦ prescribedParametricNode i q
    let A := Matrix.diagonal lam
    let b := fun i ↦ Real.sqrt (even 0 i)
    q ∈ restartFourQInterval → 0 < T → Continuous γ → Function.Periodic γ T →
    (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2*Real.pi), γ (T*θ/(2*Real.pi)) 0 * Real.cos θ) = prescribedAmplitude →
    ‖center‖ + |c q 0| + |c q 1| < supplementDyadic 500001 →
    (∀ k, 0 < prescribedSampledStep k ∧ prescribedSampledStep k ≤ supplementDyadic (-2000000) ∧
      |z k 0 - α q| ≤ supplementDyadic (-24) ∧
      ‖(![z k 1, z k 2, z k 3, z k 4] : Fin 4 → ℝ) - center‖ ≤ 1 ∧
      ∀ g, |z k (prescribedChartExterior g) - c q g| ≤ supplementDyadic (-20)) →
    (∀ k, z (k+1) = prescribedWeightRescaledReturn d (prescribedSampledStep k) q (z k)) →
    Tendsto (fun k ↦ z k - γ (prescribedHarmonicTime k)) atTop (𝓝 0) →
    Function.Injective lam ∧ (∀ i, lam i ∈ Set.Ioo 1 10) ∧
    (¬ ∃ limit, Tendsto even atTop (𝓝 limit)) ∧
    (∀ k, (prescribedJointGram (q,W k)).det ≠ 0 ∧
      0 < prescribedJointRawNormalization (q,W k)) ∧
    ∃ x : ℕ → RealVector 8,
      A.PosDef ∧ x 0 = 0 ∧ euclideanNorm b = 1 ∧
      IsRestartedCGTrajectory 4 A b 0 x ∧ NeverTerminates A b x ∧
      (∀ k, residual A b (x k) = polynomialResidualOrbit lam (even 0) p k) ∧
      (∀ k i, residual A b (x k) i ≠ 0) ∧
      (∀ k, spectralWeight (normalizedResidual A b (x k)) = W k) ∧
      (¬ ∃ y : RealVector 8, ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) y)

end ForsytheCG
