module

public import ProofProject.RestartFourCurrentIntrinsicScalarChart
public import ProofProject.RestartFourLogChartTaylor

@[expose] public section


/-!
# The current intrinsic chart in logarithmic external coordinates

The analytic current chart uses the two external masses themselves, whereas
the leading field and its uniform rescaling use logarithms of the external
amplitudes. This module gives the exact change of coordinates between those
two conventions. It also supplies the local (regular-locus) direction of the
current chart inverse which is needed for exact return covariance.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- Decoding and then encoding in the current intrinsic chart recovers a
mass-one weight on the joint regular locus. -/
theorem restartFourCurrentIntrinsicChartToWeight_weightToChart
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hcore : Function.Injective (restartFourCoreRoot d q))
    {w : RestartFourWeight} (hw : ∑ i, w i = 1)
    (hremaining : 1 - w 6 - w 7 ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourIntrinsicNormalizeCoreWeight w)).det ≠ 0)
    (hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q)
        (restartFourIntrinsicNormalizeCoreWeight w) ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q)
          (restartFourIntrinsicNormalizeCoreWeight w)).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hc : (q, restartFourPhaseWeightToCoefficientChart d q
        (restartFourIntrinsicNormalizeCoreWeight w)) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source) :
    restartFourCurrentIntrinsicChartToWeight hd q
        (restartFourCurrentIntrinsicWeightToChart d q w) = w := by
  let wn := restartFourIntrinsicNormalizeCoreWeight w
  let c := restartFourPhaseWeightToCoefficientChart d q wn
  let y := restartFourPhaseCoordinateMap d q c
  have hsum : ∑ i : Fin 6, wn i = 1 :=
    restartFourIntrinsicNormalizeCoreWeight_sum hw hremaining
  have hcoefficient :
      restartFourPhaseCoefficientChartToWeight d q c = wn := by
    exact restartFourPhaseCoefficientChartToWeight_toChart
      hcore hdet hscale hAeval hsum
  have hinverse : restartFourCurrentPhaseCoordinateInverse hd q y = c := by
    let e := restartFourPhaseCoordinateJointHomeomorph hd
    have hleft := e.left_inv hc
    rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at hleft
    have hsnd := congrArg Prod.snd hleft
    simpa only [e, c, y, restartFourPhaseCoordinateJointMap,
      restartFourCurrentPhaseCoordinateInverse] using hsnd
  have hphase : restartFourIntrinsicPhaseState
      (restartFourCurrentIntrinsicWeightToChart d q w) = y := by
    simp [restartFourCurrentIntrinsicWeightToChart,
      restartFourCurrentIntrinsicCoreWeightToChart, wn, c, y]
  have hcoreChart :
      restartFourCurrentIntrinsicCoreChartToWeight hd q y = wn := by
    change restartFourPhaseCoefficientChartToWeight d q
      (restartFourCurrentPhaseCoordinateInverse hd q y) = wn
    rw [hinverse]
    exact hcoefficient
  unfold restartFourCurrentIntrinsicChartToWeight
  rw [hphase, hcoreChart]
  funext i
  fin_cases i <;>
    simp [restartFourCurrentIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourIntrinsicNormalizeCoreWeight, wn] <;>
    field_simp [hremaining]

/-- Scalar-coordinate form of the current regular-locus chart inverse. -/
theorem restartFourCurrentIntrinsicScalarChartToWeight_weightToChart
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hcore : Function.Injective (restartFourCoreRoot d q))
    {w : RestartFourWeight} (hw : ∑ i, w i = 1)
    (hremaining : 1 - w 6 - w 7 ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourIntrinsicNormalizeCoreWeight w)).det ≠ 0)
    (hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q)
        (restartFourIntrinsicNormalizeCoreWeight w) ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q)
          (restartFourIntrinsicNormalizeCoreWeight w)).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hc : (q, restartFourPhaseWeightToCoefficientChart d q
        (restartFourIntrinsicNormalizeCoreWeight w)) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source) :
    restartFourCurrentIntrinsicScalarChartToWeight hd q
        (restartFourCurrentIntrinsicScalarWeightToChart d q w) = w := by
  unfold restartFourCurrentIntrinsicScalarChartToWeight
  rw [restartFourCurrentIntrinsicScalarWeightToChart,
    restartFourCurrentIntrinsicScalarToRawState_rawToScalarState]
  exact restartFourCurrentIntrinsicChartToWeight_weightToChart
    hd hcore hw hremaining hdet hscale hAeval hc

/-- Replace the two logarithmic external coordinates by physical masses. -/
def restartFourLogExternalToPhysical
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourState) : RestartFourState :=
  ![c 0, c 1, c 2, c 3, c 4,
    d.amplitude q 0 * Real.exp (c 5),
    d.amplitude q 1 * Real.exp (c 6)]

/-- Replace two positive physical external masses by logarithmic amplitudes. -/
def restartFourPhysicalExternalToLog
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourState) : RestartFourState :=
  ![c 0, c 1, c 2, c 3, c 4,
    Real.log (c 5 / d.amplitude q 0),
    Real.log (c 6 / d.amplitude q 1)]

/-- The physical-to-logarithmic map is a left inverse when the selected
amplitudes are positive. -/
@[simp]
theorem restartFourPhysicalExternalToLog_logExternalToPhysical
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (c : RestartFourState) :
    restartFourPhysicalExternalToLog d q
        (restartFourLogExternalToPhysical d q c) = c := by
  have ha0 : d.amplitude q 0 ≠ 0 := (hamp 0).ne'
  have ha1 : d.amplitude q 1 ≠ 0 := (hamp 1).ne'
  funext i
  fin_cases i <;>
    simp [restartFourPhysicalExternalToLog,
      restartFourLogExternalToPhysical, ha0, ha1]

/-- The logarithmic-to-physical map is a left inverse on the positive
external-mass locus. -/
@[simp]
theorem restartFourLogExternalToPhysical_physicalExternalToLog
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    {c : RestartFourState} (hext : 0 < c 5 ∧ 0 < c 6) :
    restartFourLogExternalToPhysical d q
        (restartFourPhysicalExternalToLog d q c) = c := by
  have ha0 : 0 < d.amplitude q 0 := hamp 0
  have ha1 : 0 < d.amplitude q 1 := hamp 1
  have hr0 : 0 < c 5 / d.amplitude q 0 := div_pos hext.1 ha0
  have hr1 : 0 < c 6 / d.amplitude q 1 := div_pos hext.2 ha1
  funext i
  fin_cases i <;>
    simp [restartFourPhysicalExternalToLog,
      restartFourLogExternalToPhysical,
      Real.exp_log hr0, Real.exp_log hr1] <;>
    field_simp

/-- Current intrinsic chart with logarithmic external coordinates. -/
def restartFourCurrentIntrinsicLogChartToWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) : RestartFourWeight :=
  restartFourCurrentIntrinsicScalarChartToWeight hd q
    (restartFourLogExternalToPhysical d q c)

/-- Current intrinsic decoder followed by the physical-to-logarithmic
external change of coordinates. -/
def restartFourCurrentIntrinsicLogWeightToChart
    (d : RestartFourAlgebraicData) (q : ℝ)
    (w : RestartFourWeight) : RestartFourState :=
  restartFourPhysicalExternalToLog d q
    (restartFourCurrentIntrinsicScalarWeightToChart d q w)

/-- The logarithmic scaling followed by physical realization is exactly
the physical scaling. -/
theorem restartFourLogExternalToPhysical_logChartScale
    {d : RestartFourAlgebraicData} {q : ℝ}
    {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourLogExternalToPhysical d q
        (restartFourLogChartScale d q n z) =
      restartFourChartScale d q n z := by
  have hnpos : 0 < (n : ℝ) := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hexp (x : ℝ) :
      Real.exp (x - 2 * Real.log (n : ℝ)) =
        Real.exp x / (n : ℝ) ^ 2 := by
    rw [Real.exp_sub]
    rw [show 2 * Real.log (n : ℝ) =
      Real.log (n : ℝ) + Real.log (n : ℝ) by ring,
      Real.exp_add, Real.exp_log hnpos]
    ring
  funext i
  fin_cases i <;>
    simp [restartFourLogExternalToPhysical, restartFourLogChartScale,
      restartFourChartScale, hexp] <;>
    field_simp

/-- Exact input-side compatibility of the two current chart
conventions. -/
theorem restartFourCurrentIntrinsicLogChartToWeight_logChartScale
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourCurrentIntrinsicLogChartToWeight hd q
        (restartFourLogChartScale d q n z) =
      restartFourCurrentIntrinsicScalarChartToWeight hd q
        (restartFourChartScale d q n z) := by
  unfold restartFourCurrentIntrinsicLogChartToWeight
  rw [restartFourLogExternalToPhysical_logChartScale hn]

/-- Decoder-to-encoder identity for the logarithmic current chart on the
positive regular locus. -/
theorem restartFourCurrentIntrinsicLogChartToWeight_weightToChart
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    {w : RestartFourWeight} (hw : ∑ i, w i = 1)
    (hwext : 0 < w 6 ∧ 0 < w 7)
    (hremaining : 1 - w 6 - w 7 ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourIntrinsicNormalizeCoreWeight w)).det ≠ 0)
    (hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q)
        (restartFourIntrinsicNormalizeCoreWeight w) ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q)
          (restartFourIntrinsicNormalizeCoreWeight w)).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hc : (q, restartFourPhaseWeightToCoefficientChart d q
        (restartFourIntrinsicNormalizeCoreWeight w)) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source) :
    restartFourCurrentIntrinsicLogChartToWeight hd q
        (restartFourCurrentIntrinsicLogWeightToChart d q w) = w := by
  have hext :
      0 < (restartFourCurrentIntrinsicScalarWeightToChart d q w) 5 ∧
        0 < (restartFourCurrentIntrinsicScalarWeightToChart d q w) 6 := by
    simpa [restartFourCurrentIntrinsicScalarWeightToChart,
      restartFourCurrentIntrinsicRawToScalarState,
      restartFourCurrentIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal] using hwext
  unfold restartFourCurrentIntrinsicLogChartToWeight
  rw [restartFourCurrentIntrinsicLogWeightToChart,
    restartFourLogExternalToPhysical_physicalExternalToLog hamp hext]
  exact restartFourCurrentIntrinsicScalarChartToWeight_weightToChart
    hd hcore hw hremaining hdet hscale hAeval hc

end

end ProofProject
