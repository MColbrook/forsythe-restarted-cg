module

public import ProofProject.RestartFourIntrinsicWeightChart

@[expose] public section


/-!
# Exact inverse identities for the intrinsic restart-four weight chart

The two inverse identities are stated on their natural regular loci.  This
keeps every denominator and every use of the two local homeomorphisms
explicit, while giving the later exact-return construction a reusable chart
interface.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

@[simp]
theorem restartFourIntrinsicStateOfPhaseExternal_phaseState
    (z : RestartFourState) :
    restartFourIntrinsicStateOfPhaseExternal
        (restartFourIntrinsicPhaseState z) ![z 5, z 6] = z := by
  funext i
  fin_cases i <;> rfl

/-- Normalizing the six core entries of an encoded weight recovers the
normalized core chart exactly. -/
theorem restartFourIntrinsicNormalizeCoreWeight_chartToWeight
    {d : RestartFourAlgebraicData} {q₀ a₀ q : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    {z : RestartFourState} (hremaining : 1 - z 5 - z 6 ≠ 0) :
    restartFourIntrinsicNormalizeCoreWeight
        (restartFourIntrinsicChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q z) =
      restartFourIntrinsicCoreChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q
          (restartFourIntrinsicPhaseState z) := by
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicNormalizeCoreWeight,
      restartFourIntrinsicChartToWeight] <;>
    field_simp [hremaining]

/-- A mass-one eight-weight with nonzero core mass has normalized core mass
one. -/
theorem restartFourIntrinsicNormalizeCoreWeight_sum
    {w : RestartFourWeight} (hw : ∑ i, w i = 1)
    (hremaining : 1 - w 6 - w 7 ≠ 0) :
    ∑ i, restartFourIntrinsicNormalizeCoreWeight w i = 1 := by
  have hsum := hw
  simp [Fin.sum_univ_succ] at hsum
  simp [restartFourIntrinsicNormalizeCoreWeight, Fin.sum_univ_succ]
  field_simp [hremaining]
  linarith

/-- Encoding and then decoding recovers every state in the intrinsic local
phase target for which the current coefficient chart is regular. -/
theorem restartFourIntrinsicWeightToChart_chartToWeight
    {d : RestartFourAlgebraicData} {q₀ a₀ q : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    {z : RestartFourState}
    (hy : restartFourIntrinsicPhaseState z ∈
      (restartFourPhaseCoordinateHomeomorph
        hq₀ hfactor₀ hcore₀ hdetQ₀).target)
    (hremaining : 1 - z 5 - z 6 ≠ 0)
    (hAeval :
      let c := restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState z)
      ∀ i : Fin 6,
        (generalMonicPolynomial 4 c.2).eval
          (restartFourCoreRoot d q i) ≠ 0)
    (hraw :
      let c := restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState z)
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q c.1
          (generalMonicPolynomial 4 c.2) i) ≠ 0)
    (hdet :
      let c := restartFourPhaseCoordinateInverse
        hq₀ hfactor₀ hcore₀ hdetQ₀
          (restartFourIntrinsicPhaseState z)
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c)).det ≠ 0) :
    restartFourIntrinsicWeightToChart d q₀ q
        (restartFourIntrinsicChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q z) = z := by
  let y := restartFourIntrinsicPhaseState z
  let c := restartFourPhaseCoordinateInverse
    hq₀ hfactor₀ hcore₀ hdetQ₀ y
  let core := restartFourIntrinsicCoreChartToWeight
    hq₀ hfactor₀ hcore₀ hdetQ₀ q y
  have hnormalize :
      restartFourIntrinsicNormalizeCoreWeight
          (restartFourIntrinsicChartToWeight
            hq₀ hfactor₀ hcore₀ hdetQ₀ q z) = core := by
    exact restartFourIntrinsicNormalizeCoreWeight_chartToWeight
      hq₀ hfactor₀ hcore₀ hdetQ₀ hremaining
  have hcoefficient :
      restartFourPhaseWeightToCoefficientChart d q core = c := by
    change restartFourPhaseWeightToCoefficientChart d q
        (restartFourPhaseCoefficientChartToWeight d q c) = c
    exact restartFourPhaseWeightToCoefficientChart_toWeight
      hcore hAeval hraw hdet
  have hphase : restartFourIntrinsicCoreWeightToChart d q₀ q core = y := by
    change restartFourPhaseCoordinateMap d q₀
        (restartFourPhaseWeightToCoefficientChart d q core) = y
    rw [hcoefficient]
    exact restartFourPhaseCoordinateInverse_right_inv
      hq₀ hfactor₀ hcore₀ hdetQ₀ hy
  rw [restartFourIntrinsicWeightToChart, hnormalize, hphase]
  exact restartFourIntrinsicStateOfPhaseExternal_phaseState z

/-- Decoding and then encoding recovers every mass-one weight on the joint
regular locus of the coefficient and intrinsic phase charts. -/
theorem restartFourIntrinsicChartToWeight_weightToChart
    {d : RestartFourAlgebraicData} {q₀ a₀ q : ℝ}
    (hq₀ : q₀ ∈ restartFourQInterval)
    (hfactor₀ : restartFourFminus q₀ =
      restartFourH d q₀ * restartFourDelta d q₀)
    (hcore₀ : Function.Injective (restartFourCoreRoot d q₀))
    (hdetQ₀ :
      (finiteMomentGram 4 (restartFourCoreRoot d q₀)
        (restartFourWeightQ d q₀ a₀)).det ≠ 0)
    (hcore : Function.Injective (restartFourCoreRoot d q))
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
    (hc : restartFourPhaseWeightToCoefficientChart d q
        (restartFourIntrinsicNormalizeCoreWeight w) ∈
      (restartFourPhaseCoordinateHomeomorph
        hq₀ hfactor₀ hcore₀ hdetQ₀).source) :
    restartFourIntrinsicChartToWeight
        hq₀ hfactor₀ hcore₀ hdetQ₀ q
        (restartFourIntrinsicWeightToChart d q₀ q w) = w := by
  let wn := restartFourIntrinsicNormalizeCoreWeight w
  let c := restartFourPhaseWeightToCoefficientChart d q wn
  let y := restartFourPhaseCoordinateMap d q₀ c
  have hsum : ∑ i : Fin 6, wn i = 1 :=
    restartFourIntrinsicNormalizeCoreWeight_sum hw hremaining
  have hcoefficient :
      restartFourPhaseCoefficientChartToWeight d q c = wn := by
    exact restartFourPhaseCoefficientChartToWeight_toChart
      hcore hdet hscale hAeval hsum
  have hinverse : restartFourPhaseCoordinateInverse
      hq₀ hfactor₀ hcore₀ hdetQ₀ y = c := by
    exact restartFourPhaseCoordinateInverse_left_inv
      hq₀ hfactor₀ hcore₀ hdetQ₀ hc
  have hphase : restartFourIntrinsicPhaseState
      (restartFourIntrinsicWeightToChart d q₀ q w) = y := by
    simp [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicCoreWeightToChart, wn, c, y]
  have hcoreChart :
      restartFourIntrinsicCoreChartToWeight
          hq₀ hfactor₀ hcore₀ hdetQ₀ q y = wn := by
    change restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseCoordinateInverse
          hq₀ hfactor₀ hcore₀ hdetQ₀ y) = wn
    rw [hinverse]
    exact hcoefficient
  unfold restartFourIntrinsicChartToWeight
  rw [hphase, hcoreChart]
  funext i
  fin_cases i <;>
    simp [restartFourIntrinsicWeightToChart,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourIntrinsicNormalizeCoreWeight, wn] <;>
    field_simp [hremaining]

end

end ProofProject
