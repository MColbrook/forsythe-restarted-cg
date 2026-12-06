module
public import RestartedCG.CertifiedQuarticExampleStatement
public import RestartedCG.QuarticExampleBarycentricJetStatement
public import Krylov.ShadowObservables

@[expose] public section
noncomputable section
open Set Filter ProofProject NormedSpace ForsytheCG
open scoped Topology

namespace KrylovAnalysis.PrescribedWeightIntervals

/-- The even spectral weights of the prescribed matrix and initial residual. -/
def WeightLimits (d : RestartFourAlgebraicData) (q T : ℝ) (γ : ℝ → Fin 7 → ℝ)
    (W : ℕ → Fin 8 → ℝ) : Prop :=
  (∀ i : Fin 6,
    let f := fun t ↦ restartFourWeightP d q (γ t 0) i
    limitSet (fun k ↦ W k (rawCoreIndex i)) = range f ∧
    (∃ l u : ℝ, l < u ∧ range f = Icc l u) ∧
    (1/Real.pi) * (∫ θ in (0:ℝ)..(2*Real.pi), f (T*θ/(2*Real.pi))*Real.cos θ) =
      2*prescribedAmplitude*prescribedCoreWeightSlope d i q) ∧
  (∀ g : Fin 2, Tendsto (fun k ↦ W k (prescribedWeightExterior g)) atTop (𝓝 0)) ∧
  0 < 2*prescribedAmplitude*prescribedCoreWeightSlope d 0 q ∧
  2*prescribedAmplitude*prescribedCoreWeightSlope d 4 q < 0

/-- Both fixed-point conditions specify the orbit. The initial residual uses
the positive square roots of its reconstructed weights. -/
def SelectedQuarticWeights : Prop :=
  let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
  let E := Fin 7 → ℝ
  let Z := EuclideanSpace ℝ (Fin 7)
  let R := E →L[ℝ] E
  let center := prescribedWeightedCenter d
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
      PrescribedConfigurationProfileSelection d C a profiles ∧ ‖u‖ ≤ prescribedHopfRadius ∧ H u ε = 0 ∧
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
          WeightLimits d q T γ (fun k ↦ spectralWeight (normalizedResidual A b (x (2*k))))

end KrylovAnalysis.PrescribedWeightIntervals
