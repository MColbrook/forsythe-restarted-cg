module

public import ProofProject.RestartFourIntrinsicWeightChartInverse

@[expose] public section


/-!
# The intrinsic chart in the scalar `B` coordinate convention

The factor coordinates are `(a,U,C,H₀,H₁)`, whereas the certified
leading field uses `(a,u,B_C,B_0,B_1)`. For a fixed phase chart at `q₀` and
the current spectral parameter `q`, the affine translation below identifies

`(C,H₀,H₁) = (restartFourC,H(q₀)₀,H(q₀)₁)
 + (B - restartFourCriticalB(d,q))`.

Consequently the existing scaling sends `B` to the factor
coordinate `b_* + B/n`, while the critical scalar state maps to the displayed
fixed-sheet factor point.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- Translate scalar leading-field coordinates to the raw intrinsic factor
coordinate convention used by `restartFourIntrinsicChartToWeight`. -/
def restartFourIntrinsicScalarToRawState
    (d : RestartFourAlgebraicData) (q₀ q : ℝ)
    (z : RestartFourState) : RestartFourState :=
  ![z 0, z 1,
    restartFourC + z 2 - restartFourCriticalB d q 0,
    (restartFourH d q₀).coeff 0 + z 3 - restartFourCriticalB d q 1,
    (restartFourH d q₀).coeff 1 + z 4 - restartFourCriticalB d q 2,
    z 5, z 6]

/-- The inverse affine translation from raw factor coordinates to the scalar
leading-field convention. -/
def restartFourIntrinsicRawToScalarState
    (d : RestartFourAlgebraicData) (q₀ q : ℝ)
    (z : RestartFourState) : RestartFourState :=
  ![z 0, z 1,
    restartFourCriticalB d q 0 + z 2 - restartFourC,
    restartFourCriticalB d q 1 + z 3 - (restartFourH d q₀).coeff 0,
    restartFourCriticalB d q 2 + z 4 - (restartFourH d q₀).coeff 1,
    z 5, z 6]

@[simp]
theorem restartFourIntrinsicRawToScalarState_scalarToRawState
    (d : RestartFourAlgebraicData) (q₀ q : ℝ)
    (z : RestartFourState) :
    restartFourIntrinsicRawToScalarState d q₀ q
        (restartFourIntrinsicScalarToRawState d q₀ q z) = z := by
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicRawToScalarState,
      restartFourIntrinsicScalarToRawState] <;>
    ring

@[simp]
theorem restartFourIntrinsicScalarToRawState_rawToScalarState
    (d : RestartFourAlgebraicData) (q₀ q : ℝ)
    (z : RestartFourState) :
    restartFourIntrinsicScalarToRawState d q₀ q
        (restartFourIntrinsicRawToScalarState d q₀ q z) = z := by
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicRawToScalarState,
      restartFourIntrinsicScalarToRawState] <;>
    ring

/-- The certified scalar critical state is exactly the raw fixed-sheet factor
state after translation. -/
theorem restartFourIntrinsicScalarToRawState_equilibrium
    (d : RestartFourAlgebraicData) (q₀ q : ℝ) :
    restartFourIntrinsicScalarToRawState d q₀ q
        (restartFourLeadingEquilibrium d q) =
      restartFourIntrinsicLeadingEquilibrium d q₀ (d.alpha q) := by
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicScalarToRawState,
      restartFourLeadingEquilibrium,
      restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourPhaseIntrinsicBase]

/-- The eight-weight chart expressed in scalar leading-field
coordinates. -/
def restartFourIntrinsicScalarChartToWeight
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (q : ℝ) (z : RestartFourState) : RestartFourWeight :=
  restartFourIntrinsicChartToWeight
    hq₀ hfactor₀ hcore₀ hdetQ₀ q
      (restartFourIntrinsicScalarToRawState d q₀ q z)

/-- Decode a weight first into raw factor coordinates and then into the
scalar leading-field convention. -/
def restartFourIntrinsicScalarWeightToChart
    (d : RestartFourAlgebraicData) (q₀ q : ℝ)
    (w : RestartFourWeight) : RestartFourState :=
  restartFourIntrinsicRawToScalarState d q₀ q
    (restartFourIntrinsicWeightToChart d q₀ q w)

/-- At the certified base parameter, the translated intrinsic chart is the
embedded `P`-phase weight. -/
theorem restartFourIntrinsicScalarChartToWeight_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (halpha : d.alpha q₀ = a₀) :
    restartFourIntrinsicScalarChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q₀
          (restartFourLeadingEquilibrium d q₀) =
      restartFourEmbeddedWeightP d q₀ a₀ := by
  rw [restartFourIntrinsicScalarChartToWeight,
    restartFourIntrinsicScalarToRawState_equilibrium, halpha]
  exact restartFourIntrinsicChartToWeight_base
    hq₀ hfactor₀ hcore₀ hdetQ₀

/-- The translated chart still has total mass one on the same regular
coefficient locus. -/
theorem restartFourIntrinsicScalarChartToWeight_sum
    {d : RestartFourAlgebraicData} {q₀ a₀ q : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    {z : RestartFourState}
    (hraw :
      let c := restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState
            (restartFourIntrinsicScalarToRawState d q₀ q z))
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q c.1
          (generalMonicPolynomial 4 c.2) i) ≠ 0) :
    ∑ i, restartFourIntrinsicScalarChartToWeight
      hq₀ hfactor₀ hcore₀ hdetQ₀ q z i = 1 := by
  exact restartFourIntrinsicChartToWeight_sum
    hq₀ hfactor₀ hcore₀ hdetQ₀ hraw

end

end ProofProject
