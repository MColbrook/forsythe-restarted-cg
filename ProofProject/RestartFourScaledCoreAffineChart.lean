module

public import ProofProject.RestartFourFactorCoordinateLinear
public import ProofProject.RestartFourAffineJointReturn

@[expose] public section


/-!
# A probability-insertion affine chart at restart four

The direct affine simplex chart compensates an external coordinate at one
chosen core entry. The factor certificate instead uses the canonical
probability-insertion direction `δ_g - w`. Scaling the whole core by the
remaining mass makes those directions agree exactly. The chart below is
still explicit and analytic, while its two external coordinate curves are
the directions used by the certified Uvarov calculation.
-/

namespace ProofProject

noncomputable section

set_option maxHeartbeats 1000000

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- Remove the external coordinates before applying the affine core chart. -/
def restartFourAffineCoreState (c : RestartFourState) : RestartFourState :=
  ![c 0, c 1, c 2, c 3, c 4, 0, 0]

/-- Explicit chart in which external mass is inserted by scaling the whole
mass-one core. -/
def restartFourScaledCoreAffineChartToWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (b : Fin 3 → ℝ)
    (c : RestartFourState) : RestartFourWeight :=
  let core := restartFourAffineChartToWeight d q b
    (restartFourAffineCoreState c)
  let remaining := 1 - c 5 - c 6
  ![remaining * core 0,
    remaining * core 1,
    remaining * core 2,
    remaining * core 3,
    remaining * core 4,
    remaining * core 5,
    c 5, c 6]

/-- The fixed sheet is unchanged by the core-mass-scaled chart. -/
theorem restartFourScaledCoreAffineChartToWeight_fixedSheet
    (d : RestartFourAlgebraicData) (q : ℝ)
    (b : Fin 3 → ℝ) (a : ℝ) :
    restartFourScaledCoreAffineChartToWeight d q b
        (restartFourAffineFixedSheetState b a) =
      restartFourEmbeddedWeightP d q a := by
  funext i
  fin_cases i <;>
    simp [restartFourScaledCoreAffineChartToWeight,
      restartFourAffineCoreState, restartFourAffineFixedSheetState,
      restartFourAffineChartToWeight, restartFourEmbeddedWeightP]

/-- Vary just one external chart coordinate from the fixed sheet. -/
def restartFourScaledCoreExternalStateCurve
    (b : Fin 3 → ℝ) (a : ℝ) (g : Fin 2) (t : ℝ) : RestartFourState :=
  ![a, 0, b 0, b 1, b 2,
    if g = 0 then t else 0,
    if g = 1 then t else 0]

@[simp]
theorem restartFourScaledCoreExternalStateCurve_zero
    (b : Fin 3 → ℝ) (a : ℝ) (g : Fin 2) :
    restartFourScaledCoreExternalStateCurve b a g 0 =
      restartFourAffineFixedSheetState b a := by
  funext i
  fin_cases g <;> fin_cases i <;>
    simp [restartFourScaledCoreExternalStateCurve,
      restartFourAffineFixedSheetState]

/-- The external coordinate curves are exactly the probability-insertion
lines used in the factor-column certificate. -/
theorem restartFourScaledCoreExternalStateCurve_weight
    (d : RestartFourAlgebraicData) (q : ℝ)
    (b : Fin 3 → ℝ) (a : ℝ) (g : Fin 2) (t : ℝ) :
    restartFourScaledCoreAffineChartToWeight d q b
        (restartFourScaledCoreExternalStateCurve b a g t) =
      restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g) := by
  funext i
  fin_cases g <;> fin_cases i <;>
    simp [restartFourScaledCoreAffineChartToWeight,
      restartFourScaledCoreExternalStateCurve,
      restartFourAffineCoreState, restartFourAffineChartToWeight,
      restartFourEmbeddedWeightP,
      degreeFourExternalInsertionDirection,
      restartFourSelectedExternalIndex] <;>
    ring

/-- Hence the chart derivative in an external coordinate is the
certified insertion direction, with no hidden fixed-sheet tangent. -/
theorem restartFourScaledCoreExternalStateCurve_weight_hasDerivAt
    (d : RestartFourAlgebraicData) (q : ℝ)
    (b : Fin 3 → ℝ) (a : ℝ) (g : Fin 2) :
    HasDerivAt
      (fun t ↦ restartFourScaledCoreAffineChartToWeight d q b
        (restartFourScaledCoreExternalStateCurve b a g t))
      (degreeFourExternalInsertionDirection
        (restartFourEmbeddedWeightP d q a)
        (restartFourSelectedExternalIndex g)) 0 := by
  rw [show
    (fun t ↦ restartFourScaledCoreAffineChartToWeight d q b
      (restartFourScaledCoreExternalStateCurve b a g t)) =
      fun t ↦ restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g) by
    funext t
    exact restartFourScaledCoreExternalStateCurve_weight d q b a g t]
  simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const
      (degreeFourExternalInsertionDirection
        (restartFourEmbeddedWeightP d q a)
        (restartFourSelectedExternalIndex g)))

/-- Normalize the six core entries to mass one and erase the two external
entries. -/
def restartFourScaledCoreNormalizeWeight
    (w : RestartFourWeight) : RestartFourWeight :=
  let remaining := 1 - w 6 - w 7
  ![w 0 / remaining, w 1 / remaining, w 2 / remaining,
    w 3 / remaining, w 4 / remaining, w 5 / remaining, 0, 0]

/-- Explicit inverse of the core-mass-scaled chart on the open set where
the remaining core mass is nonzero. -/
def restartFourScaledCoreAffineWeightToChart
    (d : RestartFourAlgebraicData) (q : ℝ) (b : Fin 3 → ℝ)
    (w : RestartFourWeight) : RestartFourState :=
  let core := restartFourAffineWeightToChart d q b
    (restartFourScaledCoreNormalizeWeight w)
  ![core 0, core 1, core 2, core 3, core 4, w 6, w 7]

theorem restartFourScaledCoreNormalizeWeight_sum
    {w : RestartFourWeight} (hw : ∑ i, w i = 1)
    (hremaining : 1 - w 6 - w 7 ≠ 0) :
    ∑ i, restartFourScaledCoreNormalizeWeight w i = 1 := by
  have hsum := hw
  simp [Fin.sum_univ_succ] at hsum
  simp [restartFourScaledCoreNormalizeWeight, Fin.sum_univ_succ]
  field_simp [hremaining]
  linarith

/-- Decoding and re-encoding recovers every mass-one weight with nonzero
core mass. -/
theorem restartFourScaledCoreAffineChartToWeight_weightToChart
    {d : RestartFourAlgebraicData} {q : ℝ} {b : Fin 3 → ℝ}
    (hQ : (restartFourQ q).eval (restartFourCoreRoot d q 0) ≠ 0)
    (hDelta : (restartFourDelta d q).derivative.eval
      (restartFourCoreRoot d q 0) ≠ 0)
    (hsumP : ∀ a : ℝ, ∑ i : Fin 6, restartFourWeightP d q a i = 1)
    {w : RestartFourWeight} (hw : ∑ i, w i = 1)
    (hremaining : 1 - w 6 - w 7 ≠ 0) :
    restartFourScaledCoreAffineChartToWeight d q b
        (restartFourScaledCoreAffineWeightToChart d q b w) = w := by
  let wn := restartFourScaledCoreNormalizeWeight w
  let coreChart := restartFourAffineWeightToChart d q b wn
  have hwn : ∑ i, wn i = 1 := by
    exact restartFourScaledCoreNormalizeWeight_sum hw hremaining
  have hcore :
      restartFourAffineChartToWeight d q b coreChart = wn :=
    restartFourAffineChartToWeight_weightToChart
    (d := d) (q := q) (b := b) hQ hDelta hsumP hwn
  have hstate : restartFourAffineCoreState
      (restartFourScaledCoreAffineWeightToChart d q b w) = coreChart := by
    funext i
    fin_cases i <;>
      simp [restartFourAffineCoreState,
        restartFourScaledCoreAffineWeightToChart, coreChart, wn,
        restartFourScaledCoreNormalizeWeight,
        restartFourAffineWeightToChart]
  have hscale : 1 -
      (restartFourScaledCoreAffineWeightToChart d q b w) 5 -
      (restartFourScaledCoreAffineWeightToChart d q b w) 6 =
      1 - w 6 - w 7 := by
    rfl
  funext i
  fin_cases i
  all_goals simp only [restartFourScaledCoreAffineChartToWeight]
  · rw [hstate, hcore]
    simp [wn, restartFourScaledCoreNormalizeWeight]
    field_simp [hremaining]
    rw [hscale]
    ring
  · rw [hstate, hcore]
    simp [wn, restartFourScaledCoreNormalizeWeight]
    field_simp [hremaining]
    rw [hscale]
    ring
  · rw [hstate, hcore]
    simp [wn, restartFourScaledCoreNormalizeWeight]
    field_simp [hremaining]
    rw [hscale]
    ring
  · rw [hstate, hcore]
    simp [wn, restartFourScaledCoreNormalizeWeight]
    field_simp [hremaining]
    rw [hscale]
    ring
  · rw [hstate, hcore]
    simp [wn, restartFourScaledCoreNormalizeWeight]
    field_simp [hremaining]
    rw [hscale]
    ring
  · rw [hstate, hcore]
    simp [wn, restartFourScaledCoreNormalizeWeight]
    field_simp [hremaining]
    rw [hscale]
    ring
  · rfl
  · rfl

/-- Encoding and then decoding is the identity whenever the chart core mass
is nonzero. -/
theorem restartFourScaledCoreAffineWeightToChart_toWeight
    {d : RestartFourAlgebraicData} {q : ℝ} {b : Fin 3 → ℝ}
    (hQ : (restartFourQ q).eval (restartFourCoreRoot d q 0) ≠ 0)
    (hDelta : (restartFourDelta d q).derivative.eval
      (restartFourCoreRoot d q 0) ≠ 0)
    {c : RestartFourState} (hremaining : 1 - c 5 - c 6 ≠ 0) :
    restartFourScaledCoreAffineWeightToChart d q b
        (restartFourScaledCoreAffineChartToWeight d q b c) = c := by
  let coreState := restartFourAffineCoreState c
  let coreWeight := restartFourAffineChartToWeight d q b coreState
  have hnormalized :
      restartFourScaledCoreNormalizeWeight
          (restartFourScaledCoreAffineChartToWeight d q b c) =
        coreWeight := by
    funext i
    fin_cases i <;>
      simp [restartFourScaledCoreNormalizeWeight,
        restartFourScaledCoreAffineChartToWeight, coreWeight,
        coreState, hremaining]
    all_goals rfl
  have hcore := restartFourAffineWeightToChart_toWeight
    (d := d) (q := q) (b := b) hQ hDelta coreState
  let decodedCore := restartFourAffineWeightToChart d q b
    (restartFourScaledCoreNormalizeWeight
      (restartFourScaledCoreAffineChartToWeight d q b c))
  have hdecoded : decodedCore = coreState := by
    dsimp only [decodedCore]
    rw [hnormalized]
    exact hcore
  have hform :
      restartFourScaledCoreAffineWeightToChart d q b
          (restartFourScaledCoreAffineChartToWeight d q b c) =
        ![decodedCore 0, decodedCore 1, decodedCore 2,
          decodedCore 3, decodedCore 4, c 5, c 6] := by
    rfl
  rw [hform, hdecoded]
  funext i
  fin_cases i <;>
    simp [coreState, restartFourAffineCoreState]

end

end ProofProject
