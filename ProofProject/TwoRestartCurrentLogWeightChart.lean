module

public import ProofProject.TwoRestartCurrentIntrinsicWeightChart

@[expose] public section


/-!
# The arbitrary-restart current chart in logarithmic external coordinates

The intrinsic nonlinear chart uses the final two scalar entries as physical
masses. two-restart expansion instead evolves logarithmic amplitudes. This module gives the
exact change of coordinates and its regular-locus inverse for the specified
`r + 4` weight indexing.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "TwoRestartState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "TwoRestartWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))

/-- Current intrinsic encoder with logarithmic external amplitudes. -/
def twoRestartCurrentIntrinsicLogChartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (z : TwoRestartState r) : TwoRestartWeight r :=
  twoRestartCurrentIntrinsicChartToWeight source hcoprime q
    (twoRestartLogExternalToPhysical source q z)

/-- Current intrinsic decoder followed by physical-to-log conversion. -/
def twoRestartCurrentIntrinsicLogWeightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartWeight r) : TwoRestartState r :=
  twoRestartPhysicalExternalToLog source q
    (twoRestartCurrentIntrinsicWeightToChart source q w)

/-- Fixed-index decoder-to-encoder identity for the physical current chart. -/
theorem twoRestartCurrentIntrinsicChartToWeight_weightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {w : TwoRestartWeight r} (hw : ∑ i, w i = 1)
    (hremaining :
      1 - ∑ g : Fin 2, twoRestartUncastExternalWeight
        (w ∘ (twoRestartWeightIndexEquiv r).symm) g ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartCurrentNormalizeCoreWeight w)).det ≠ 0)
    (hscale :
      twoRestartRecoveredCoefficientScale source q
        (twoRestartCurrentNormalizeCoreWeight w)
        (canonicalMonicPolynomial r (source.germ.coreRoot q)
          (twoRestartCurrentNormalizeCoreWeight w)) ≠ 0)
    (hAeval : ∀ i : Fin (r + 2),
      (canonicalMonicPolynomial r (source.germ.coreRoot q)
          (twoRestartCurrentNormalizeCoreWeight w)).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hc : (q, twoRestartPhaseWeightToCoefficientChart source q
        (twoRestartCurrentNormalizeCoreWeight w)) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source) :
    twoRestartCurrentIntrinsicChartToWeight source hcoprime q
        (twoRestartCurrentIntrinsicWeightToChart source q w) = w := by
  let e := twoRestartWeightIndexEquiv r
  let wu : TwoRestartUncastWeight r := w ∘ e.symm
  have hwu : ∑ i, wu i = 1 := by
    rw [show (∑ i, wu i) = ∑ i, w i by exact e.symm.sum_comp w]
    exact hw
  have hinv := twoRestartCurrentIntrinsicChartToUncastWeight_weightToChart
    source hcoprime hq hwu hremaining hdet hscale hAeval hc
  funext i
  change twoRestartCurrentIntrinsicChartToUncastWeight
      source hcoprime q
        (twoRestartCurrentIntrinsicUncastWeightToChart source q wu)
        (e i) = w i
  rw [hinv]
  simp [wu, e]

/-- Fixed-index encoder-to-decoder identity for the physical current chart. -/
theorem twoRestartCurrentIntrinsicWeightToChart_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {z : TwoRestartState r}
    (hy : (q, twoRestartCurrentScalarToRawPhase source q z) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).target)
    (hremaining : twoRestartPhysicalRemainingMass z ≠ 0)
    (hAeval :
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)
      ∀ i : Fin (r + 2), (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hraw :
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q c.1
          (generalMonicPolynomial r c.2) i) ≠ 0)
    (hdet :
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0) :
    twoRestartCurrentIntrinsicWeightToChart source q
        (twoRestartCurrentIntrinsicChartToWeight
          source hcoprime q z) = z := by
  unfold twoRestartCurrentIntrinsicWeightToChart
    twoRestartCurrentIntrinsicChartToWeight
  have hcancel :
      (twoRestartCurrentIntrinsicChartToUncastWeight
          source hcoprime q z ∘ twoRestartWeightIndexEquiv r) ∘
          (twoRestartWeightIndexEquiv r).symm =
        twoRestartCurrentIntrinsicChartToUncastWeight
          source hcoprime q z := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hcancel]
  exact twoRestartCurrentIntrinsicUncastWeightToChart_chartToWeight
    source hcoprime hq hy hremaining hAeval hraw hdet

/-- The logarithmic decoder is a left inverse of the logarithmic encoder on
the ordinary physical chart locus. -/
theorem twoRestartCurrentIntrinsicLogWeightToChart_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (hamp : ∀ g : Fin 2, 0 < source.germ.amplitude q g)
    {z : TwoRestartState r}
    (hy : (q, twoRestartCurrentScalarToRawPhase source q
        (twoRestartLogExternalToPhysical source q z)) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).target)
    (hremaining : twoRestartPhysicalRemainingMass
      (twoRestartLogExternalToPhysical source q z) ≠ 0)
    (hAeval :
      let physical := twoRestartLogExternalToPhysical source q z
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q physical)
      ∀ i : Fin (r + 2), (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hraw :
      let physical := twoRestartLogExternalToPhysical source q z
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q physical)
      (∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientRawWeight source q c.1
          (generalMonicPolynomial r c.2) i) ≠ 0)
    (hdet :
      let physical := twoRestartLogExternalToPhysical source q z
      let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q physical)
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0) :
    twoRestartCurrentIntrinsicLogWeightToChart source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q z) = z := by
  unfold twoRestartCurrentIntrinsicLogWeightToChart
    twoRestartCurrentIntrinsicLogChartToWeight
  rw [twoRestartCurrentIntrinsicWeightToChart_chartToWeight
    source hcoprime hq hy hremaining hAeval hraw hdet]
  exact twoRestartPhysicalExternalToLog_logExternalToPhysical
    source hamp z

/-- The logarithmic encoder applied after scaling is the physical
encoder applied to the centered physical scaling. -/
theorem twoRestartCurrentIntrinsicLogChartToWeight_logScaleState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} {n : ℕ} (hn : 1 ≤ n) (z : TwoRestartState r) :
    twoRestartCurrentIntrinsicLogChartToWeight source hcoprime q
        (twoRestartLogScaleState source q n z) =
      twoRestartCurrentIntrinsicChartToWeight source hcoprime q
        (twoRestartPhysicalScaleState source q n z) := by
  unfold twoRestartCurrentIntrinsicLogChartToWeight
  rw [twoRestartLogExternalToPhysical_logScaleState source hn]

/-- Decoder-to-encoder identity for the logarithmic current chart on the
positive regular locus. -/
theorem twoRestartCurrentIntrinsicLogChartToWeight_weightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (hamp : ∀ g : Fin 2, 0 < source.germ.amplitude q g)
    {w : TwoRestartWeight r} (hw : ∑ i, w i = 1)
    (hext : ∀ g : Fin 2, 0 < scalarHopfStatePhi
      (twoRestartCurrentIntrinsicWeightToChart source q w) g)
    (hremaining :
      1 - ∑ g : Fin 2, twoRestartUncastExternalWeight
        (w ∘ (twoRestartWeightIndexEquiv r).symm) g ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartCurrentNormalizeCoreWeight w)).det ≠ 0)
    (hscale :
      twoRestartRecoveredCoefficientScale source q
        (twoRestartCurrentNormalizeCoreWeight w)
        (canonicalMonicPolynomial r (source.germ.coreRoot q)
          (twoRestartCurrentNormalizeCoreWeight w)) ≠ 0)
    (hAeval : ∀ i : Fin (r + 2),
      (canonicalMonicPolynomial r (source.germ.coreRoot q)
          (twoRestartCurrentNormalizeCoreWeight w)).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hc : (q, twoRestartPhaseWeightToCoefficientChart source q
        (twoRestartCurrentNormalizeCoreWeight w)) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source) :
    twoRestartCurrentIntrinsicLogChartToWeight source hcoprime q
        (twoRestartCurrentIntrinsicLogWeightToChart source q w) = w := by
  have hphysical :
      twoRestartLogExternalToPhysical source q
          (twoRestartPhysicalExternalToLog source q
            (twoRestartCurrentIntrinsicWeightToChart source q w)) =
        twoRestartCurrentIntrinsicWeightToChart source q w :=
    twoRestartLogExternalToPhysical_physicalExternalToLog
      source hamp hext
  unfold twoRestartCurrentIntrinsicLogChartToWeight
    twoRestartCurrentIntrinsicLogWeightToChart
  rw [hphysical]
  exact twoRestartCurrentIntrinsicChartToWeight_weightToChart
    source hcoprime hq hw hremaining hdet hscale hAeval hc

end

end ProofProject
