module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import RestartedCG.QuarticExampleRealFourierSpaceStatement
public import RestartedCG.QuarticExampleSobolevBoundStatement

@[expose] public section


namespace ForsytheCG

/-- One harmonic of the exact H¹ decoding of the coefficient space. -/
noncomputable def prescribedH1Harmonic {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] (f : PeriodicCoefficientSpace E) (k : ℤ) :
    C(PrescribedPeriodCircle, E) :=
  ⟨fun t ↦ fourier k t • periodicDecodedCoefficient periodicH1Weight f k,
    (map_continuous (fourier k)).smul continuous_const⟩

/-- Fourier synthesis is a bounded real-linear map on the coefficient
model of the unnormalized periodic H¹ space. -/
def PrescribedPeriodicContinuousSynthesis : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E] [CompleteSpace E],
    ∃ U : PeriodicCoefficientSpace E →L[ℝ] C(PrescribedPeriodCircle, E),
      ‖U‖ ≤ 1 ∧ ∀ f, HasSum (prescribedH1Harmonic f) (U f)

/-- Restriction to the normalized real Fourier coefficients and projection
onto the actual real state gives the continuous profile map in (S.6.3). -/
def PrescribedRealPeriodicEvaluation : Prop :=
  ∀ (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ∀ (κ : E →L[ℝ] E) (a : E →L[ℝ] ℂ) (re : E →L[ℝ] Z),
    ‖re‖ ≤ 1 →
    let X := (realPeriodicFirstMode κ a).ker
    ∃ (E₀ : X →L[ℝ] C(PrescribedPeriodCircle, Z))
      (U : X →L[ℝ] C(PrescribedPeriodCircle, E)),
      ‖E₀‖ ≤ 1 ∧ ‖U‖ ≤ 1 ∧
      (∀ f : X, HasSum (prescribedH1Harmonic (f.val.val)) (U f)) ∧
      ∀ (f : X) (θ : PrescribedPeriodCircle), E₀ f θ = re (U f θ)

end ForsytheCG
