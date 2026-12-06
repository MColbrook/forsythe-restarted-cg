module

public import ProofProject.TwoRestartCurrentIntrinsicWeightChart
public import ProofProject.TwoRestartQuadraticJetRealization
public import ProofProject.TwoRestartRegularConfiguration

@[expose] public section


/-!
# Concrete source-fixed physical return and realizable carrier

The return below is not an existential interface: it is the
current nonlinear factor chart, the exact two-block squared-weight map, and
the current chart decoder. The strengthened carrier records that the
stored quadratic leading coefficients are the jet of this very map.
-/

namespace ProofProject

noncomputable section

/-- The unscaled two-block return in current physical scalar
coordinates. -/
def twoRestartCurrentIntrinsicPhysicalReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  twoRestartCurrentIntrinsicWeightToChart source q
    (spectralExactSquaredWeightReturn source q
      (twoRestartCurrentIntrinsicChartToWeight
        source hcoprime q z))

/-- Parameter-bundled form of the same physical return. -/
def twoRestartCurrentIntrinsicPhysicalJointReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    TwoRestartParameterState r → (Fin (r + 3) → ℝ) :=
  fun qz ↦ twoRestartCurrentIntrinsicPhysicalReturn
    source hcoprime qz.1 qz.2

/-- A regular source whose stored `beta/qTwo` are locally the jet
of its own current exact physical return. -/
structure TwoRestartRealizedRegularHopfConfiguration (r : ℕ) where
  regular : TwoRestartRegularHopfConfiguration r
  quadraticJet : TwoRestartQuadraticJetRealization regular.source
    (twoRestartCurrentIntrinsicPhysicalJointReturn
      regular.source regular.phase_coprime)

namespace TwoRestartRealizedRegularHopfConfiguration

/-- Forget only the exact jet realization. -/
def toRegular {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    TwoRestartRegularHopfConfiguration r :=
  configuration.regular

/-- The underlying scalar configuration. -/
def source {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    SpectralElevatableHopfConfiguration r :=
  configuration.regular.source

/-- Constructor spelling out the exact source-fixed jet obligation. -/
def ofRegular {r : ℕ}
    (regular : TwoRestartRegularHopfConfiguration r)
    (quadraticJet : TwoRestartQuadraticJetRealization regular.source
      (twoRestartCurrentIntrinsicPhysicalJointReturn
        regular.source regular.phase_coprime)) :
    TwoRestartRealizedRegularHopfConfiguration r :=
  ⟨regular, quadraticJet⟩

end TwoRestartRealizedRegularHopfConfiguration

/-- A one-step elevation together with exact realization of
the target's quadratic jet. -/
structure TwoRestartRealizedRegularHopfOneStep {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) where
  regularStep : TwoRestartRegularHopfOneStep configuration.regular
  targetQuadraticJet :
    TwoRestartQuadraticJetRealization regularStep.target.source
      (twoRestartCurrentIntrinsicPhysicalJointReturn
        regularStep.target.source regularStep.target.phase_coprime)

/-- The realized target of one elevation step. -/
def TwoRestartRealizedRegularHopfOneStep.target
    {r : ℕ}
    {configuration : TwoRestartRealizedRegularHopfConfiguration r}
    (step : TwoRestartRealizedRegularHopfOneStep configuration) :
    TwoRestartRealizedRegularHopfConfiguration (r + 1) :=
  ⟨step.regularStep.target, step.targetQuadraticJet⟩

/-- Exact realized one-step persistence interface for the repaired
configuration-chain assembly. -/
abbrev TwoRestartRealizedRegularHopfOneStepPersistence : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) →
      Nonempty (TwoRestartRealizedRegularHopfOneStep configuration)

end

end ProofProject
