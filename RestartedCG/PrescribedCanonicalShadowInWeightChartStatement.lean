module

public import RestartedCG.PrescribedCanonicalPeriodicOrbitShadowStatement
public import RestartedCG.PrescribedCenterTubeStatement
public import RestartedCG.PrescribedSeedReconstructionStatement
public import RestartedCG.PrescribedPeriodicSourceFromJetStatement
public import RestartedCG.QuarticExampleLeadingFieldJetStatement

@[expose] public section


open ProofProject Filter NormedSpace
open scoped Topology ContDiff

namespace ForsytheCG

/-- Use the actual scaled return for the Floquet contraction and the
same reconstructed weights for the signed restarted-CG orbit. -/
def PrescribedCanonicalShadowInWeightChart : Prop :=
  let E := Fin 7 → ℝ
  let R := E →L[ℝ] E
  let C := (Fin 7 → ℂ) →L[ℂ] (Fin 7 → ℂ)
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ (q T : ℝ) (V : Fin 4 → ℝ) (γ : ℝ → E) (J : R) (Q : Fin 7 → C) (R₀ : ℝ → E → E),
      let center : E := ![α q,V 0,V 1,V 2,V 3,c q 0,c q 1]
      let G := fun u ↦ prescribedLeadingWeightField d (q,u)
      let F := fun t u ↦ prescribedWeightRescaledReturn d t q u
      let Jc := complexifyMaxMatrix 7 J
      let D := supplementDyadic 3000000
      let K := supplementDyadic 80000000
      let τ := prescribedHarmonicTime
      let h := prescribedSampledStep
      let w := fun k ↦ Real.sqrt ((prescribedStart+k : ℕ) : ℝ)
      q ∈ restartFourQInterval → |α q| ≤ 1 → ‖V‖+|c q 0|+|c q 1| < supplementDyadic 500001 →
      3/2 < T → T < 2 → |T*omega-2*Real.pi| ≤ 1/2048 →
      (∑ j, Q j) = 1 →
      (∀ j, Jc*Q j = fourierSpectrumValue omega j • Q j ∧ Q j*Jc = fourierSpectrumValue omega j • Q j) →
      (∀ i j, Q i*Q j = if i = j then Q i else 0) →
      (∀ j, Module.finrank ℂ (Q j).toLinearMap.range = 1) →
      (∀ j, ‖Q j‖ ≤ supplementDyadic 18100000) →
      Function.Periodic γ T → (∀ u, HasDerivAt γ (G (γ u)) u) →
      (∀ u, ‖γ u-center‖ ≤ supplementDyadic (-499969998)) →
      (∀ u, ‖fderiv ℝ G (γ u)-J‖ ≤ supplementDyadic (-300000000)) →
      (2*Real.pi)⁻¹*(∫ θ in (0 : ℝ)..(2*Real.pi),γ (T*θ/(2*Real.pi)) 0*Real.cos θ) = prescribedAmplitude →
      (∀ t u, 0 < t → t ≤ supplementDyadic (-2000000) → ‖u-center‖ ≤ supplementDyadic (-100) →
        F t u = u+t • G u+t^2 • R₀ t u ∧ ‖R₀ t u‖ ≤ D ∧
        ∃ L : E →L[ℝ] E, HasFDerivAt (R₀ t) L u ∧ ‖L‖ ≤ D) →
      ∃ (X Y : ℝ → R) (B S : R) (z : ℕ → E),
        let ψ := fun u : ℝ ↦ exp (u • B)*Y u
        let error := fun k u ↦ ψ (τ k) (u-γ (τ k))
        let admissible := fun z : ℕ → E ↦
          (∀ k, ‖error k (z k)‖ ≤ (w k)⁻¹) ∧ S (error 0 (z 0)) = 0 ∧
          ∀ k, z (k+1) = F (h k) (z k)
        X 0 = 1 ∧ (∀ u, HasDerivAt X (fderiv ℝ G (γ u)*X u) u) ∧
        (∀ u, HasDerivAt Y (-(Y u*fderiv ℝ G (γ u))) u ∧ X u*Y u = 1 ∧ Y u*X u = 1) ∧
        exp (T • B) = X T ∧ S*S = S ∧ Commute B S ∧
        PrescribedCanonicalRealFloquetWitness E (Fin 7 → ℂ) (finiteRealInclusion 7) (finiteRealPart 7)
          (complexifyMaxMatrix 7 (X T)) T B S ∧
        admissible z ∧ (∀ z', admissible z' → z' = z) ∧
        Tendsto (fun k ↦ z k-γ (τ k)) atTop (𝓝 0) ∧
        let even := prescribedExactEvenWeights d q z
        let W := interleaveSequences even (fun k ↦ prescribedJointRawRestart (q,even k))
        let lam := fun i ↦ prescribedParametricNode i q
        let A := Matrix.diagonal lam
        let b := fun i ↦ Real.sqrt (even 0 i)
        Function.Injective lam ∧ (∀ i, lam i ∈ Set.Ioo 1 10) ∧
        (¬ ∃ limit, Tendsto even atTop (𝓝 limit)) ∧
        (∀ k, (prescribedJointGram (q,W k)).det ≠ 0 ∧ 0 < prescribedJointRawNormalization (q,W k)) ∧
        ∃ x : ℕ → RealVector 8,
          A.PosDef ∧ x 0 = 0 ∧ euclideanNorm b = 1 ∧
          IsRestartedCGTrajectory 4 A b 0 x ∧ NeverTerminates A b x ∧
          (∀ k, residual A b (x k) = polynomialResidualOrbit lam (even 0)
            (fun j ↦ prescribedJointResidualPolynomial q (W j)) k) ∧
          (∀ k i, residual A b (x k) i ≠ 0) ∧
          (∀ k, spectralWeight (normalizedResidual A b (x k)) = W k) ∧
          (¬ ∃ y : RealVector 8, ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) y)

end ForsytheCG
