module

public import ProofProject.TwoRestartCurrentExactLogRescaledReturn

@[expose] public section


/-!
# Local reconstruction for the arbitrary-restart current chart

The domain below is the regular locus of the two inverse chart
directions. It is intentionally local: neither inverse is extended across a
zero normalization denominator or the zero-energy squared-weight return.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "TwoRestartState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "TwoRestartWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))

/-- Regularity needed for encoder followed by decoder at one physical
current-chart point. -/
structure TwoRestartCurrentInputRegularData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : TwoRestartState r) : Prop where
  phase_target :
    (q, twoRestartCurrentScalarToRawPhase source q z) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).target
  remaining_ne : twoRestartPhysicalRemainingMass z ≠ 0
  incoming_eval_ne :
    let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
      (twoRestartCurrentScalarToRawPhase source q z)
    ∀ i : Fin (r + 2), (generalMonicPolynomial r c.2).eval
      (source.germ.coreRoot q i) ≠ 0
  raw_sum_ne :
    let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
      (twoRestartCurrentScalarToRawPhase source q z)
    (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q c.1
        (generalMonicPolynomial r c.2) i) ≠ 0
  gram_det_ne :
    let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
      (twoRestartCurrentScalarToRawPhase source q z)
    (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0

/-- The output-side hypotheses which persist at the zero-external fixed
sheet.  External positivity is omitted: the two external
weights vanish on that sheet and become positive only for nonzero rescaling
parameter. -/
structure TwoRestartCurrentOutputCoreRegularData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (w : TwoRestartWeight r) : Prop where
  remaining_ne :
    1 - ∑ g : Fin 2, twoRestartUncastExternalWeight
      (w ∘ (twoRestartWeightIndexEquiv r).symm) g ≠ 0
  gram_det_ne :
    (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartCurrentNormalizeCoreWeight w)).det ≠ 0
  recovered_scale_ne :
    twoRestartRecoveredCoefficientScale source q
      (twoRestartCurrentNormalizeCoreWeight w)
      (canonicalMonicPolynomial r (source.germ.coreRoot q)
        (twoRestartCurrentNormalizeCoreWeight w)) ≠ 0
  recovered_eval_ne : ∀ i : Fin (r + 2),
    (canonicalMonicPolynomial r (source.germ.coreRoot q)
        (twoRestartCurrentNormalizeCoreWeight w)).eval
      (source.germ.coreRoot q i) ≠ 0
  phase_source :
    (q, twoRestartPhaseWeightToCoefficientChart source q
        (twoRestartCurrentNormalizeCoreWeight w)) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source

/-- Regularity needed for decoder followed by encoder at one returned
fixed-index weight. -/
structure TwoRestartCurrentOutputRegularData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (w : TwoRestartWeight r) : Prop
    extends TwoRestartCurrentOutputCoreRegularData
      source hcoprime q w where
  weight_sum : ∑ i, w i = 1
  decoded_external_pos : ∀ g : Fin 2, 0 < scalarHopfStatePhi
    (twoRestartCurrentIntrinsicWeightToChart source q w) g

/-- Physical point represented by one logarithmically rescaled state. -/
def twoRestartCurrentRescaledPhysicalState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (n : ℕ) (z : TwoRestartState r) :
    TwoRestartState r :=
  twoRestartLogExternalToPhysical source q
    (twoRestartLogScaleState source q n z)

/-- Returned weight represented by one logarithmically rescaled state. -/
def twoRestartCurrentRescaledReturnedWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (n : ℕ) (z : TwoRestartState r) :
    TwoRestartWeight r :=
  spectralExactSquaredWeightReturn source q
    (twoRestartCurrentIntrinsicLogChartToWeight source hcoprime q
      (twoRestartLogScaleState source q n z))

/-- The exact regular domain of the local reconstruction. -/
def twoRestartCurrentLocalRegularDomain
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (n : ℕ) : Set (TwoRestartState r) :=
  {z | 1 ≤ n ∧
    TwoRestartCurrentInputRegularData source hcoprime q
      (twoRestartCurrentRescaledPhysicalState source q n z) ∧
    TwoRestartCurrentOutputRegularData source hcoprime q
      (twoRestartCurrentRescaledReturnedWeight
        source hcoprime q n z)}

/-- The localized nonlinear reconstruction. -/
def twoRestartCurrentLocalReconstruction
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (hamp : ∀ g : Fin 2, 0 < source.germ.amplitude q g) :
    TwoRestartLocalCoordinateReconstruction source q where
  reconstruct := fun n z ↦
    twoRestartCurrentIntrinsicLogChartToWeight source hcoprime q
      (twoRestartLogScaleState source q n z)
  coordinates := fun n w ↦
    twoRestartLogUnscaleState source q n
      (twoRestartCurrentIntrinsicLogWeightToChart source q w)
  domain := twoRestartCurrentLocalRegularDomain source hcoprime q
  index_pos := by
    intro n z hz
    exact hz.1
  coordinates_reconstruct := by
    intro n z hz
    rcases hz with ⟨hn, hinput, _houtput⟩
    change twoRestartLogUnscaleState source q n
      (twoRestartCurrentIntrinsicLogWeightToChart source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))) = z
    rw [twoRestartCurrentIntrinsicLogWeightToChart_chartToWeight
      source hcoprime hq hamp hinput.phase_target hinput.remaining_ne
        hinput.incoming_eval_ne hinput.raw_sum_ne hinput.gram_det_ne]
    exact twoRestartLogUnscaleState_scaleState source hn z
  return_reconstruct_coordinates := by
    intro n z hz
    rcases hz with ⟨hn, _hinput, houtput⟩
    let w := twoRestartCurrentRescaledReturnedWeight
      source hcoprime q n z
    change twoRestartCurrentIntrinsicLogChartToWeight
      source hcoprime q
        (twoRestartLogScaleState source q (n + 1)
          (twoRestartLogUnscaleState source q (n + 1)
            (twoRestartCurrentIntrinsicLogWeightToChart source q w))) = w
    rw [twoRestartLogScaleState_unscaleState source (by omega)]
    exact twoRestartCurrentIntrinsicLogChartToWeight_weightToChart
      source hcoprime hq hamp houtput.weight_sum
        houtput.decoded_external_pos houtput.remaining_ne houtput.gram_det_ne
        houtput.recovered_scale_ne houtput.recovered_eval_ne
        houtput.phase_source

/-- The abstract rescaled return of the local reconstruction is definitionally
the current logarithmic rescaled return. -/
theorem twoRestartCurrentLocalReconstruction_rescaledReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (hamp : ∀ g : Fin 2, 0 < source.germ.amplitude q g)
    (n : ℕ) (z : TwoRestartState r) :
    (twoRestartCurrentLocalReconstruction
        source hcoprime hq hamp).rescaledReturn n z =
      twoRestartCurrentExactLogRescaledReturn
        source hcoprime q n z := by
  rfl

/-- The abstract remainder of the local reconstruction is definitionally the
exact current remainder. -/
theorem twoRestartCurrentLocalReconstruction_remainder
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (hamp : ∀ g : Fin 2, 0 < source.germ.amplitude q g)
    (n : ℕ) (z : TwoRestartState r) :
    (twoRestartCurrentLocalReconstruction
        source hcoprime hq hamp).remainder n z =
      twoRestartCurrentExactLogRescaledRemainder
        source hcoprime q n z := by
  rfl

end

end ProofProject
