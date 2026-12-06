module

public import RestartedCG.CertifiedCanonicalProfiledRestartFourConfigurationStatement
public import RestartedCG.PrescribedShadowInWeightChartStatement
public import RestartedCG.PrescribedParametricDiagonalStatement
public import RestartedCG.QuarticExampleWeightedCenter

@[expose] public section


open ProofProject Filter NormedSpace
open scoped Topology

namespace ForsytheCG

/-- Combine the selected periodic solution and the successful shadow in
weight coordinates with the exact diagonal and all signed Chebyshev lifts. -/
def CertifiedCanonicalProfiledRestartFourConfigurationFromOrbits : Prop :=
  ∀ (d : RestartFourAlgebraicData)
    (identified : ∀ (C : PrescribedComplexVectorCoordinates 7)
      (a : PeriodicComplexVector 7 →L[ℝ] ℂ),
      PrescribedHopfProfiles (realPeriodicFirstMode C.conj a).ker (EuclideanSpace ℝ (Fin 7)) → Prop)
    (C : PrescribedComplexVectorCoordinates 7) (a : PeriodicComplexVector 7 →L[ℝ] ℂ),
  let E := Fin 7 → ℝ
  let Z := EuclideanSpace ℝ (Fin 7)
  let R := E →L[ℝ] E
  let center := prescribedWeightedCenter d
  let T₀ := prescribedStateEquiv
  let ε := prescribedAmplitude
  let X := (realPeriodicFirstMode C.conj a).ker
  (∀ x, a x = x.ofLp 0) →
  ∀ (profiles : PrescribedHopfProfiles X Z) (u : X × ℝ × ℝ),
    let q := d.qStar+u.2.1
    let Ω := d.omegaStar+u.2.2
    let T := 2*Real.pi/Ω
    let Gₑ := fun p z ↦ prescribedEuclideanWeightField d (p,z)
    let G := fun z ↦ prescribedLeadingWeightField d (q,z)
    let H := prescribedHopfOperator Gₑ (T₀ ∘ center) d.qStar d.omegaStar profiles
    let Γ := fun θ ↦ T₀ (center q)+ε • (profiles.mode θ+profiles.perturbation u.1 θ)
    let γ := fun t : ℝ ↦ T₀.symm (Γ ((Ω*t : ℝ) : PrescribedPeriodCircle))
    identified C a profiles → ‖u‖ ≤ prescribedHopfRadius → H u ε = 0 →
    (∀ u', ‖u'‖ ≤ prescribedHopfRadius → H u' ε = 0 → u' = u) →
    q ∈ restartFourQInterval → 0 < Ω → 3/2 < T → T < 2 →
    Function.Periodic γ T → (∀ t, HasDerivAt γ (G (γ t)) t) →
    fourierCoeff (fun θ ↦ ((Γ θ).ofLp 0 : ℂ)) 1 = (ε : ℂ) →
    (∃ (X₀ Y₀ : ℝ → R) (B S : R) (z : ℕ → E),
      let τ := prescribedHarmonicTime
      let Q := fun s : ℝ ↦ exp (s • B)*Y₀ s
      let err := fun k x ↦ Q (τ k) (x-γ (τ k))
      let admissible := fun z : ℕ → E ↦
        (∀ k, ‖err k (z k)‖ ≤ (Real.sqrt ((prescribedStart+k : ℕ) : ℝ))⁻¹) ∧ S (err 0 (z 0)) = 0 ∧
        ∀ k, z (k+1) = prescribedWeightRescaledReturn d (prescribedSampledStep k) q (z k)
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
        (¬ ∃ y : RealVector 8, ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) y)) →
    CertifiedCanonicalProfiledRestartFourConfiguration d center identified

end ForsytheCG
