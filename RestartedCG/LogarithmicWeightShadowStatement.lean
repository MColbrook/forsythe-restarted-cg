module

public import ProofProject.TwoRestartAffineCoordinateReconstruction
public import ProofProject.TwoRestartRealizedCompatibilityPackaging
public import ProofProject.SpectralDisplacedShadowRealization
public import RestartedCG.PhysicalReturnChartStatement

@[expose] public section


namespace RestartedCG

open Filter ProofProject
open scoped Topology BigOperators

/-- The orbit of weights under logarithmic-time shadowing. Each iterate uses the displaced
spectrum of the selected periodic solution, and the intermediate restart has the same active
nodes. -/
structure LogarithmicWeightOrbit {s : ℕ}
    {source : SpectralElevatableHopfConfiguration s}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) where
  chart : TwoRestartLocalCoordinateReconstruction source periodic.orbitParameter
  start : ℕ
  start_pos : 1 ≤ start
  state : ℕ → Fin (s + 3) → ℝ
  exact_return : ∀ k, state (k + 1) = chart.rescaledReturn (start + k) (state k)
  log_shadow : Tendsto
    (fun k : ℕ ↦ state k - periodic.physicalOrbitProfile
      (Real.log (((start + k : ℕ) : ℝ) / start))) atTop (𝓝 0)
  weight : ℕ → Fin (s + 4) → ℝ
  weight_eq : ∀ k, weight k = chart.reconstruct (start + k) (state k)
  weight_pos : ∀ k i, 0 < weight k i
  weight_sum : ∀ k, ∑ i, weight k i = 1
  even_monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial s (source.spectrumAt periodic.orbitParameter) (weight k)).eval 0 ≠ 0
  even_factor_ne : ∀ k i,
    (canonicalResidualPolynomial s (source.spectrumAt periodic.orbitParameter) (weight k)).eval
      (source.spectrumAt periodic.orbitParameter i) ≠ 0
  odd_monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial s (source.spectrumAt periodic.orbitParameter)
      (generalSquaredWeightMap s (source.spectrumAt periodic.orbitParameter) (weight k))).eval 0 ≠ 0
  odd_factor_ne : ∀ k i,
    (canonicalResidualPolynomial s (source.spectrumAt periodic.orbitParameter)
      (generalSquaredWeightMap s (source.spectrumAt periodic.orbitParameter) (weight k))).eval
      (source.spectrumAt periodic.orbitParameter i) ≠ 0
  weight_return : ∀ k, weight (k + 1) = generalSquaredWeightMap s (source.spectrumAt periodic.orbitParameter)
    (generalSquaredWeightMap s (source.spectrumAt periodic.orbitParameter) (weight k))
  visible_limits : ∀ t : ℝ, ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
    Tendsto (fun k ↦ weight (index k) (spectralCoreSpectrumIndex (0 : Fin (s + 2)))) atTop
      (𝓝 (periodic.phasePPhysicalWeightProfile 0 t))

/-- The signed CG trajectory on an integer translation of exactly the
shadow's nodes, with `b_i = √W₀,i`. The normalised squared weights agree at
every restart, including the intermediate odd phase. -/
def SignedCGShadowRealization {s : ℕ}
    {source : SpectralElevatableHopfConfiguration s}
    {periodic : SpectralNonconstantCenteredPeriodicProfile source}
    (orbit : LogarithmicWeightOrbit periodic) : Prop :=
  let nodes := source.spectrumAt periodic.orbitParameter
  let W := interleaveSequences orbit.weight
    (fun k ↦ generalSquaredWeightMap s nodes (orbit.weight k))
  ∃ (L : ℤ) (x : ℕ → RealVector (s + 4)),
    let positiveNodes := fun i ↦ nodes i + (L : ℝ)
    let A := Matrix.diagonal positiveNodes
    let b := fun i ↦ Real.sqrt (orbit.weight 0 i)
    let p := fun k ↦ canonicalResidualPolynomial s positiveNodes (W k)
    Function.Injective positiveNodes ∧ (∀ i, 0 < positiveNodes i) ∧ A.PosDef ∧
    x 0 = 0 ∧ euclideanNorm b = 1 ∧ IsRestartedCGTrajectory s A b 0 x ∧
    NeverTerminates A b x ∧
    (∀ k, residual A b (x k) = polynomialResidualOrbit positiveNodes (orbit.weight 0) p k) ∧
    (∀ k i, residual A b (x k) i ≠ 0) ∧
    (∀ k, spectralWeight (normalizedResidual A b (x k)) = W k) ∧
    ¬ ∃ y : RealVector (s + 4),
      ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2 * k))) y

/-- The exact return orbit and its signed CG realisation at a Hopf configuration. -/
def logarithmicWeightShadowStatement : Prop :=
  ∀ (s : ℕ) (configuration : TwoRestartRealizedRegularHopfConfiguration s),
    ∃ (periodic : SpectralNonconstantCenteredPeriodicProfile configuration.regular.source),
      periodic.orbitParameter ∈ configuration.regular.regularParameterSet ∧
      0 < periodic.orbitTimeScale ∧ HasDiagonalForsytheCounterexample s ∧
      ∃ orbit : LogarithmicWeightOrbit periodic,
        let toPhysical := twoRestartLogExternalToPhysical configuration.regular.source
          periodic.orbitParameter
        ∀ k, toPhysical (orbit.state (k + 1)) = realizedPhysicalReturn configuration
          periodic.orbitParameter (orbit.start + k) (toPhysical (orbit.state k))

/-- The signed CG trajectory and its orbit of weights under the physical return. -/
def exactSignedCGShadowStatement : Prop :=
  ∀ (s : ℕ) (configuration : TwoRestartRealizedRegularHopfConfiguration s),
    ∃ (periodic : SpectralNonconstantCenteredPeriodicProfile configuration.regular.source)
      (orbit : LogarithmicWeightOrbit periodic),
      periodic.orbitParameter ∈ configuration.regular.regularParameterSet ∧
      0 < periodic.orbitTimeScale ∧ SignedCGShadowRealization orbit ∧
      let toPhysical := twoRestartLogExternalToPhysical configuration.regular.source
        periodic.orbitParameter
      ∀ k, toPhysical (orbit.state (k + 1)) = realizedPhysicalReturn configuration
        periodic.orbitParameter (orbit.start + k) (toPhysical (orbit.state k))

end RestartedCG
