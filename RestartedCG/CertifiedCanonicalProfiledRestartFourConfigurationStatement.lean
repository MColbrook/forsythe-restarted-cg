module

public import RestartedCG.PrescribedEuclideanFieldStatement
public import RestartedCG.PrescribedCanonicalFloquetForRealOrbitStatement
public import RestartedCG.PrescribedChebyshevSeedStatement
public import RestartedCG.PrescribedPeriodicSourceFromJetStatement

@[expose] public section


open ProofProject Filter NormedSpace
open scoped Topology

namespace ForsytheCG

/-- The two contractions determine the eight-dimensional example. Its reconstructed states and
weights give all Chebyshev lifts of the same initial residual. -/
def CertifiedCanonicalProfiledRestartFourConfiguration (d : RestartFourAlgebraicData)
    (center : ℝ → Fin 7 → ℝ)
    (identified : ∀ (C : PrescribedComplexVectorCoordinates 7)
      (a : PeriodicComplexVector 7 →L[ℝ] ℂ),
      PrescribedHopfProfiles (realPeriodicFirstMode C.conj a).ker (EuclideanSpace ℝ (Fin 7)) → Prop) : Prop :=
  let E := Fin 7 → ℝ
  let Z := EuclideanSpace ℝ (Fin 7)
  let R := E →L[ℝ] E
  let T₀ := prescribedStateEquiv
  let ε := prescribedAmplitude
  let h := prescribedSampledStep
  let w := fun k ↦ Real.sqrt ((prescribedStart+k : ℕ) : ℝ)
  ∃ (C : PrescribedComplexVectorCoordinates 7) (a : PeriodicComplexVector 7 →L[ℝ] ℂ),
    (∀ x, a x = x.ofLp 0) ∧
    let X := (realPeriodicFirstMode C.conj a).ker
    ∃ (profiles : PrescribedHopfProfiles X Z) (u : X × ℝ × ℝ),
      let q := d.qStar+u.2.1
      let Ω := d.omegaStar+u.2.2
      let T := 2*Real.pi/Ω
      let Gₑ := fun p z ↦ prescribedEuclideanWeightField d (p,z)
      let G := fun z ↦ prescribedLeadingWeightField d (q,z)
      let H := prescribedHopfOperator Gₑ (T₀ ∘ center) d.qStar d.omegaStar profiles
      let Γ := fun θ ↦ T₀ (center q)+ε • (profiles.mode θ+profiles.perturbation u.1 θ)
      let γ := fun t : ℝ ↦ T₀.symm (Γ ((Ω*t : ℝ) : PrescribedPeriodCircle))
      identified C a profiles ∧ ‖u‖ ≤ prescribedHopfRadius ∧ H u ε = 0 ∧
      (∀ u', ‖u'‖ ≤ prescribedHopfRadius → H u' ε = 0 → u' = u) ∧
      q ∈ restartFourQInterval ∧ 0 < Ω ∧ 3/2 < T ∧ T < 2 ∧
      Function.Periodic γ T ∧ (∀ t, HasDerivAt γ (G (γ t)) t) ∧
      fourierCoeff (fun θ ↦ ((Γ θ).ofLp 0 : ℂ)) 1 = (ε : ℂ) ∧
      ∃ (X₀ Y₀ : ℝ → R) (B S : R) (z : ℕ → E),
        let τ := prescribedHarmonicTime
        let Q := fun s : ℝ ↦ exp (s • B)*Y₀ s
        let error := fun k x ↦ Q (τ k) (x-γ (τ k))
        let admissible := fun z : ℕ → E ↦
          (∀ k, ‖error k (z k)‖ ≤ (w k)⁻¹) ∧ S (error 0 (z 0)) = 0 ∧
          ∀ k, z (k+1) = prescribedWeightRescaledReturn d (h k) q (z k)
        X₀ 0 = 1 ∧ (∀ t, HasDerivAt X₀ (fderiv ℝ G (γ t)*X₀ t) t) ∧
        (∀ t, HasDerivAt Y₀ (-(Y₀ t*fderiv ℝ G (γ t))) t ∧ X₀ t*Y₀ t = 1 ∧ Y₀ t*X₀ t = 1) ∧
        exp (T • B) = X₀ T ∧ S*S = S ∧ Commute B S ∧
        PrescribedCanonicalRealFloquetWitness E (Fin 7 → ℂ) (finiteRealInclusion 7) (finiteRealPart 7)
          (complexifyMaxMatrix 7 (X₀ T)) T B S ∧
        admissible z ∧ (∀ z', admissible z' → z' = z) ∧
        Tendsto (fun k ↦ z k-γ (τ k)) atTop (𝓝 0) ∧
        let even := prescribedExactEvenWeights d q z
        let W := interleaveSequences even (fun k ↦ prescribedJointRawRestart (q,even k))
        let lam := fun i ↦ prescribedParametricNode i q
        let A := Matrix.diagonal lam
        let b := fun i ↦ Real.sqrt (even 0 i)
        let p := fun k ↦ prescribedJointResidualPolynomial q (W k)
        let r := polynomialResidualOrbit lam (even 0) p
        (∀ i, lam i-5 ∈ prescribedSelectedBox i ∧ (prescribedSelectedPolynomial q i).eval (lam i-5) = 0) ∧
        Function.Injective lam ∧ (∀ i, lam i ∈ Set.Ioo 1 10) ∧
        ∃ x : ℕ → RealVector 8,
          A.PosDef ∧ x 0 = 0 ∧ euclideanNorm b = 1 ∧
          IsRestartedCGTrajectory 4 A b 0 x ∧ NeverTerminates A b x ∧
          (∀ k, residual A b (x k) = r k) ∧ (∀ k i, residual A b (x k) i ≠ 0) ∧
          (∀ k, spectralWeight (normalizedResidual A b (x k)) = W k) ∧
          (¬ ∃ y : RealVector 8, ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) y) ∧
          ∀ m : ℕ, 0 < m →
            ∃ ξ : Fin 8 → Fin m → ℝ, ∃ e : Fin 8 × Fin m ≃ Fin (8*m),
              (∀ i a, ξ i a ∈ Set.Ioo 0 2) ∧
              (∀ i a, (RestartedCG.chebyshevMap m).eval (ξ i a) = lam i) ∧
              Function.Injective (fun ia : Fin 8 × Fin m ↦ ξ ia.1 ia.2) ∧
              let Aₘ := Matrix.diagonal (fun j ↦ ξ (e.symm j).1 (e.symm j).2)
              ∃ (bₘ : RealVector (8*m)) (xₘ : ℕ → RealVector (8*m)),
                Aₘ.PosDef ∧ (∀ i a, bₘ (e (i,a)) = b i / Real.sqrt m) ∧ xₘ 0 = 0 ∧
                IsRestartedCGTrajectory (4*m) Aₘ bₘ 0 xₘ ∧ NeverTerminates Aₘ bₘ xₘ ∧
                (∀ k i a, residual Aₘ bₘ (xₘ k) (e (i,a)) = r k i / Real.sqrt m) ∧
                (∀ k j, residual Aₘ bₘ (xₘ k) j ≠ 0) ∧
                ∃ y z : RealVector (8*m), y ≠ z ∧ ∃ j₁ j₂ : ℕ → ℕ, StrictMono j₁ ∧ StrictMono j₂ ∧
                  ConvergesInEuclideanNorm (fun k ↦ normalizedResidual Aₘ bₘ (xₘ (2*j₁ k))) y ∧
                  ConvergesInEuclideanNorm (fun k ↦ normalizedResidual Aₘ bₘ (xₘ (2*j₂ k))) z

end ForsytheCG
