module

public import ProofProject.RestartFourPhaseCoordinateLocalInverse
public import ProofProject.RestartFourExactRescaledReturn

@[expose] public section


/-!
# A intrinsic restart-four weight chart

Fix the local inverse of the coefficient-to-factor map at one certified
scalar sheet. It converts the five intrinsic coordinates
`(a,U,C,H₀,H₁)` to the six normalized core weights. The final two state
coordinates insert the two external masses by scaling the whole core, so
their coordinate curves are the probability-insertion directions used by
the algebraic certificate.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- The five intrinsic core coordinates contained in a seven-dimensional
scaled state. -/
def restartFourIntrinsicPhaseState
    (z : RestartFourState) : RestartFourPhaseCoefficientState :=
  (z 0, ![z 1, z 2, z 3, z 4])

/-- Pack five intrinsic core coordinates and two external coordinates into
the state order used by the certified leading field. -/
def restartFourIntrinsicStateOfPhaseExternal
    (y : RestartFourPhaseCoefficientState) (e : Fin 2 → ℝ) :
    RestartFourState :=
  ![y.1, y.2 0, y.2 1, y.2 2, y.2 3, e 0, e 1]

@[simp]
theorem restartFourIntrinsicPhaseState_stateOfPhaseExternal
    (y : RestartFourPhaseCoefficientState) (e : Fin 2 → ℝ) :
    restartFourIntrinsicPhaseState
        (restartFourIntrinsicStateOfPhaseExternal y e) = y := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

/-- Normalize the six core entries of an eight-node weight by their total
remaining mass. -/
def restartFourIntrinsicNormalizeCoreWeight
    (w : RestartFourWeight) : Fin 6 → ℝ :=
  let remaining := 1 - w 6 - w 7
  fun i ↦ w (Fin.castAdd 2 i) / remaining

/-- Encode intrinsic core coordinates as normalized six-node weights using
the local factor-coordinate inverse fixed at `(q₀,a₀)`. -/
def restartFourIntrinsicCoreChartToWeight
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (q : ℝ) (y : RestartFourPhaseCoefficientState) : Fin 6 → ℝ :=
  restartFourPhaseCoefficientChartToWeight d q
    (restartFourPhaseCoordinateInverse
      hq₀ hfactor₀ hcore₀ hdetQ₀ y)

/-- Decode a normalized core weight into the intrinsic coordinates fixed at
the base scalar sheet. -/
def restartFourIntrinsicCoreWeightToChart
    (d : RestartFourAlgebraicData) (q₀ q : ℝ)
    (w : Fin 6 → ℝ) : RestartFourPhaseCoefficientState :=
  restartFourPhaseCoordinateMap d q₀
    (restartFourPhaseWeightToCoefficientChart d q w)

/-- The full eight-weight chart.  External masses are inserted by multiplying
all six normalized core weights by their remaining total mass. -/
def restartFourIntrinsicChartToWeight
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (q : ℝ) (z : RestartFourState) : RestartFourWeight :=
  let core := restartFourIntrinsicCoreChartToWeight
    hq₀ hfactor₀ hcore₀ hdetQ₀ q (restartFourIntrinsicPhaseState z)
  let remaining := 1 - z 5 - z 6
  ![remaining * core 0, remaining * core 1,
    remaining * core 2, remaining * core 3,
    remaining * core 4, remaining * core 5, z 5, z 6]

/-- The corresponding total decoding map.  Its inverse identities are used
only on the local regular locus of the coefficient and intrinsic charts. -/
def restartFourIntrinsicWeightToChart
    (d : RestartFourAlgebraicData) (q₀ q : ℝ)
    (w : RestartFourWeight) : RestartFourState :=
  restartFourIntrinsicStateOfPhaseExternal
    (restartFourIntrinsicCoreWeightToChart d q₀ q
      (restartFourIntrinsicNormalizeCoreWeight w))
    ![w 6, w 7]

/-- The intrinsic base state in the seven-coordinate convention. -/
def restartFourIntrinsicLeadingEquilibrium
    (d : RestartFourAlgebraicData) (q₀ a : ℝ) : RestartFourState :=
  restartFourIntrinsicStateOfPhaseExternal
    (restartFourPhaseIntrinsicBase d q₀ a) 0

/-- At the fixed base sheet, the intrinsic chart reconstructs the
embedded `P`-phase weight. -/
theorem restartFourIntrinsicChartToWeight_base
    {d : RestartFourAlgebraicData} {q₀ a₀ : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0) :
    restartFourIntrinsicChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q₀
        (restartFourIntrinsicLeadingEquilibrium d q₀ a₀) =
      restartFourEmbeddedWeightP d q₀ a₀ := by
  have hinv := restartFourPhaseCoordinateInverse_apply_base
    hq₀ hfactor₀ hcore₀ hdetQ₀
  have hweight :=
    (restartFourPhaseCoefficientWeight_P_eq_weightP
      (a := a₀) hfactor₀ hcore₀).2
  have hcore :
      restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q₀
          (restartFourPhaseIntrinsicBase d q₀ a₀) =
        restartFourWeightP d q₀ a₀ := by
    change restartFourPhaseCoefficientWeight d q₀
        (restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀
            (restartFourPhaseIntrinsicBase d q₀ a₀)).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoordinateInverse
            hq₀ hfactor₀ hcore₀ hdetQ₀
              (restartFourPhaseIntrinsicBase d q₀ a₀)).2) = _
    rw [hinv]
    rw [restartFourPhaseCoefficientBase_polynomial]
    change restartFourPhaseCoefficientWeight d q₀ a₀ restartFourP = _
    exact hweight
  have hphase :
      restartFourIntrinsicPhaseState
          (restartFourIntrinsicLeadingEquilibrium d q₀ a₀) =
        restartFourPhaseIntrinsicBase d q₀ a₀ := by
    rw [restartFourIntrinsicLeadingEquilibrium]
    exact restartFourIntrinsicPhaseState_stateOfPhaseExternal _ _
  unfold restartFourIntrinsicChartToWeight
  rw [hphase, hcore]
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourIntrinsicPhaseState,
      restartFourEmbeddedWeightP]

/-- Every encoded full weight has total mass one whenever its normalized
core coefficient chart is regular. -/
theorem restartFourIntrinsicChartToWeight_sum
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
          (restartFourIntrinsicPhaseState z)
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q c.1
          (generalMonicPolynomial 4 c.2) i) ≠ 0) :
    ∑ i, restartFourIntrinsicChartToWeight
      hq₀ hfactor₀ hcore₀ hdetQ₀ q z i = 1 := by
  let c := restartFourPhaseCoordinateInverse
    hq₀ hfactor₀ hcore₀ hdetQ₀ (restartFourIntrinsicPhaseState z)
  have hcoreSum : ∑ i : Fin 6,
      restartFourIntrinsicCoreChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q
          (restartFourIntrinsicPhaseState z) i = 1 := by
    change ∑ i : Fin 6,
      restartFourPhaseCoefficientWeight d q c.1
        (generalMonicPolynomial 4 c.2) i = 1
    exact restartFourPhaseCoefficientWeight_sum_eq_one hraw
  simp [restartFourIntrinsicChartToWeight, Fin.sum_univ_succ] at hcoreSum ⊢
  linear_combination (1 - z 5 - z 6) * hcoreSum

end

end ProofProject
