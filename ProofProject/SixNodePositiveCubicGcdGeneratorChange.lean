module

public import ProofProject.FourLineCompleteIntersectionFirstOrderDivision
public import ProofProject.SixNodePositiveCubicGcdFourLineActual
public import ProofProject.SixNodePositiveCubicGcdFixedForwardConditional

@[expose] public section


/-!
# Current-normal generator change on the positive cubic-gcd chart

The two pulled-back current moving normals vanish on all four explicit
fixed-factor allocation lines.  First-order four-line division therefore
writes them as a continuous matrix times the complete-intersection
generators `((b-c-d)*b, c*d)`.  A nonzero determinant of this coefficient
matrix gives the reverse generator change used by the fixed-forward
argument.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Continuous coefficient matrix expressing the two current
moving normals in the algebraic four-line generators. -/
structure PositiveFourLineCurrentNormalCoefficientData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) where
  lowerPrimary : SixNodeCubicGcdFourLineSource → ℝ
  lowerOpposite : SixNodeCubicGcdFourLineSource → ℝ
  upperPrimary : SixNodeCubicGcdFourLineSource → ℝ
  upperOpposite : SixNodeCubicGcdFourLineSource → ℝ
  lowerPrimary_contDiffAt_zero : ContDiffAt ℝ 0 lowerPrimary 0
  lowerOpposite_contDiffAt_zero : ContDiffAt ℝ 0 lowerOpposite 0
  upperPrimary_contDiffAt_zero : ContDiffAt ℝ 0 upperPrimary 0
  upperOpposite_contDiffAt_zero : ContDiffAt ℝ 0 upperOpposite 0
  lowerPrimary_continuousAt : ContinuousAt lowerPrimary 0
  lowerOpposite_continuousAt : ContinuousAt lowerOpposite 0
  upperPrimary_continuousAt : ContinuousAt upperPrimary 0
  upperOpposite_continuousAt : ContinuousAt upperOpposite 0
  lower_eq : ∀ᶠ x in nhds 0,
    d.positiveFourLineCurrentLowerNormal
        lam base hlam hbasePos hbaseSum hbaseFixed x =
      sixNodePositiveCubicGcdFourLinePrimaryGenerator x * lowerPrimary x +
        sixNodePositiveCubicGcdFourLineOppositeGenerator x * lowerOpposite x
  upper_eq : ∀ᶠ x in nhds 0,
    d.positiveFourLineCurrentUpperNormal
        lam base hlam hbasePos hbaseSum hbaseFixed x =
      sixNodePositiveCubicGcdFourLinePrimaryGenerator x * upperPrimary x +
        sixNodePositiveCubicGcdFourLineOppositeGenerator x * upperOpposite x

namespace PositiveFourLineCurrentNormalCoefficientData

variable {lam base : Fin 6 → ℝ}
variable {hlam : Function.Injective lam} {hbasePos : ∀ i, 0 < base i}
variable {hbaseSum : ∑ i : Fin 6, base i = 1}
variable {hbaseFixed : sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
    sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
variable {d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂}

/-- Determinant of the current-normal coefficient matrix. -/
def determinant
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  coeff.lowerPrimary x * coeff.upperOpposite x -
    coeff.lowerOpposite x * coeff.upperPrimary x

theorem determinant_continuousAt
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed) :
    ContinuousAt coeff.determinant 0 := by
  exact (coeff.lowerPrimary_continuousAt.mul
    coeff.upperOpposite_continuousAt).sub
      (coeff.lowerOpposite_continuousAt.mul
        coeff.upperPrimary_continuousAt)

theorem determinant_contDiffAt_zero
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed) :
    ContDiffAt ℝ 0 coeff.determinant 0 := by
  exact (coeff.lowerPrimary_contDiffAt_zero.mul
    coeff.upperOpposite_contDiffAt_zero).sub
      (coeff.lowerOpposite_contDiffAt_zero.mul
        coeff.upperPrimary_contDiffAt_zero)

/-- Invert the continuous two-by-two coefficient matrix. -/
noncomputable def generatorChange
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    PositiveFourLineCurrentNormalGeneratorChangeData d
      lam base hlam hbasePos hbaseSum hbaseFixed where
  primaryLower := fun x ↦ coeff.upperOpposite x / coeff.determinant x
  primaryUpper := fun x ↦ -coeff.lowerOpposite x / coeff.determinant x
  oppositeLower := fun x ↦ -coeff.upperPrimary x / coeff.determinant x
  oppositeUpper := fun x ↦ coeff.lowerPrimary x / coeff.determinant x
  primaryLower_continuousAt := by
    exact coeff.upperOpposite_continuousAt.div
      coeff.determinant_continuousAt hcoeff
  primaryUpper_continuousAt := by
    exact coeff.lowerOpposite_continuousAt.neg.div
      coeff.determinant_continuousAt hcoeff
  oppositeLower_continuousAt := by
    exact coeff.upperPrimary_continuousAt.neg.div
      coeff.determinant_continuousAt hcoeff
  oppositeUpper_continuousAt := by
    exact coeff.lowerPrimary_continuousAt.div
      coeff.determinant_continuousAt hcoeff
  primary_eq := by
    have hdetEvent : ∀ᶠ x in nhds 0, coeff.determinant x ≠ 0 :=
      coeff.determinant_continuousAt.tendsto.eventually
        (eventually_ne_nhds hcoeff)
    filter_upwards [coeff.lower_eq, coeff.upper_eq, hdetEvent] with
      x hlower hupper hdetx
    simp only [sixNodePositiveCubicGcdFourLinePrimaryGenerator,
      sixNodePositiveCubicGcdFourLineOppositeGenerator] at hlower hupper ⊢
    have hdetx' :
        coeff.lowerPrimary x * coeff.upperOpposite x -
            coeff.lowerOpposite x * coeff.upperPrimary x ≠ 0 := by
      simpa only [determinant] using hdetx
    have hdetxComm :
        coeff.upperOpposite x * coeff.lowerPrimary x -
            coeff.lowerOpposite x * coeff.upperPrimary x ≠ 0 := by
      rw [mul_comm (coeff.upperOpposite x) (coeff.lowerPrimary x)]
      exact hdetx'
    rw [hlower, hupper]
    rw [show coeff.determinant x =
      coeff.lowerPrimary x * coeff.upperOpposite x -
        coeff.lowerOpposite x * coeff.upperPrimary x by rfl]
    calc
      (x.2 - x.1.1.2 - x.1.2) * x.2 =
          ((x.2 - x.1.1.2 - x.1.2) * x.2) * 1 := by ring
      _ = ((x.2 - x.1.1.2 - x.1.2) * x.2) *
          ((coeff.upperOpposite x * coeff.lowerPrimary x -
              coeff.lowerOpposite x * coeff.upperPrimary x) *
            (coeff.upperOpposite x * coeff.lowerPrimary x -
              coeff.lowerOpposite x * coeff.upperPrimary x)⁻¹) := by
        rw [mul_inv_cancel₀ hdetxComm]
      _ = _ := by ring
  opposite_eq := by
    have hdetEvent : ∀ᶠ x in nhds 0, coeff.determinant x ≠ 0 :=
      coeff.determinant_continuousAt.tendsto.eventually
        (eventually_ne_nhds hcoeff)
    filter_upwards [coeff.lower_eq, coeff.upper_eq, hdetEvent] with
      x hlower hupper hdetx
    simp only [sixNodePositiveCubicGcdFourLinePrimaryGenerator,
      sixNodePositiveCubicGcdFourLineOppositeGenerator] at hlower hupper ⊢
    have hdetx' :
        coeff.lowerPrimary x * coeff.upperOpposite x -
            coeff.lowerOpposite x * coeff.upperPrimary x ≠ 0 := by
      simpa only [determinant] using hdetx
    have hdetxComm :
        -(coeff.upperPrimary x * coeff.lowerOpposite x) +
            coeff.lowerPrimary x * coeff.upperOpposite x ≠ 0 := by
      have heq :
          -(coeff.upperPrimary x * coeff.lowerOpposite x) +
              coeff.lowerPrimary x * coeff.upperOpposite x =
            coeff.lowerPrimary x * coeff.upperOpposite x -
              coeff.lowerOpposite x * coeff.upperPrimary x := by
        ring
      rw [heq]
      exact hdetx'
    rw [hlower, hupper]
    rw [show coeff.determinant x =
      coeff.lowerPrimary x * coeff.upperOpposite x -
        coeff.lowerOpposite x * coeff.upperPrimary x by rfl]
    calc
      x.1.1.2 * x.1.2 = (x.1.1.2 * x.1.2) * 1 := by ring
      _ = (x.1.1.2 * x.1.2) *
          ((-(coeff.upperPrimary x * coeff.lowerOpposite x) +
              coeff.lowerPrimary x * coeff.upperOpposite x) *
            (-(coeff.upperPrimary x * coeff.lowerOpposite x) +
              coeff.lowerPrimary x * coeff.upperOpposite x)⁻¹) := by
        rw [mul_inv_cancel₀ hdetxComm]
      _ = _ := by ring

/-- A nonzero base determinant supplies the exact generator
change package. -/
theorem nonempty_generatorChange_of_determinant_ne
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    Nonempty (PositiveFourLineCurrentNormalGeneratorChangeData d
      lam base hlam hbasePos hbaseSum hbaseFixed) := by
  exact ⟨coeff.generatorChange hcoeff⟩

theorem generatorChange_primaryLower_contDiffAt_zero
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    ContDiffAt ℝ 0 (coeff.generatorChange hcoeff).primaryLower 0 := by
  exact coeff.upperOpposite_contDiffAt_zero.div
    coeff.determinant_contDiffAt_zero hcoeff

theorem generatorChange_primaryUpper_contDiffAt_zero
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    ContDiffAt ℝ 0 (coeff.generatorChange hcoeff).primaryUpper 0 := by
  exact coeff.lowerOpposite_contDiffAt_zero.neg.div
    coeff.determinant_contDiffAt_zero hcoeff

theorem generatorChange_oppositeLower_contDiffAt_zero
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    ContDiffAt ℝ 0 (coeff.generatorChange hcoeff).oppositeLower 0 := by
  exact coeff.upperPrimary_contDiffAt_zero.neg.div
    coeff.determinant_contDiffAt_zero hcoeff

theorem generatorChange_oppositeUpper_contDiffAt_zero
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    ContDiffAt ℝ 0 (coeff.generatorChange hcoeff).oppositeUpper 0 := by
  exact coeff.lowerPrimary_contDiffAt_zero.div
    coeff.determinant_contDiffAt_zero hcoeff

end PositiveFourLineCurrentNormalCoefficientData

theorem positiveFourLineCurrentLowerNormal_contDiffAt_six
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    ContDiffAt ℝ 6
      (d.positiveFourLineCurrentLowerNormal
        lam base hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have hout := (contDiffAt_sixNodePositiveTangentCurrentNormals
    hlam hbasePos hbaseFixed hK hrs).1.of_le
      (show (6 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hinner : ContDiffAt ℝ 6
      (fun x : SixNodeCubicGcdFourLineSource ↦
        d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (sixNodeCubicGcdFourLineToRootK x)) 0 := by
    have htoRoot : ContDiffAt ℝ 6
        sixNodeCubicGcdFourLineToRootK 0 :=
      (contDiff_sixNodeCubicGcdFourLineToRootK 6).contDiffAt
    have hchart : ContDiffAt ℝ 6
        (d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed)
        (sixNodeCubicGcdFourLineToRootK 0) := by
      rw [sixNodeCubicGcdFourLineToRootK_zero]
      exact (d.positiveRootKProbabilityTangentChart_contDiffAt_twelve
        hlam hbasePos hbaseSum hbaseFixed).of_le (by norm_num)
    exact hchart.comp 0 htoRoot
  have hinner0 :
      d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (sixNodeCubicGcdFourLineToRootK 0) = 0 := by
    simp
  have hout' : ContDiffAt ℝ 6
      (sixNodePositiveTangentCurrentLowerNormal lam base)
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK 0)) := by
    rw [hinner0]
    exact hout
  exact hout'.comp 0 hinner

theorem positiveFourLineCurrentUpperNormal_contDiffAt_six
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    ContDiffAt ℝ 6
      (d.positiveFourLineCurrentUpperNormal
        lam base hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have hout := (contDiffAt_sixNodePositiveTangentCurrentNormals
    hlam hbasePos hbaseFixed hK hrs).2.of_le
      (show (6 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hinner : ContDiffAt ℝ 6
      (fun x : SixNodeCubicGcdFourLineSource ↦
        d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (sixNodeCubicGcdFourLineToRootK x)) 0 := by
    have htoRoot : ContDiffAt ℝ 6
        sixNodeCubicGcdFourLineToRootK 0 :=
      (contDiff_sixNodeCubicGcdFourLineToRootK 6).contDiffAt
    have hchart : ContDiffAt ℝ 6
        (d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed)
        (sixNodeCubicGcdFourLineToRootK 0) := by
      rw [sixNodeCubicGcdFourLineToRootK_zero]
      exact (d.positiveRootKProbabilityTangentChart_contDiffAt_twelve
        hlam hbasePos hbaseSum hbaseFixed).of_le (by norm_num)
    exact hchart.comp 0 htoRoot
  have hinner0 :
      d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (sixNodeCubicGcdFourLineToRootK 0) = 0 := by
    simp
  have hout' : ContDiffAt ℝ 6
      (sixNodePositiveTangentCurrentUpperNormal lam base)
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK 0)) := by
    rw [hinner0]
    exact hout
  exact hout'.comp 0 hinner

/-- Actual factor-normal vanishing makes both current moving
normals vanish on the corresponding four-line point. -/
theorem positiveFourLineCurrentNormals_eq_zero_of_actual
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource)
    (hdata : SixNodePositiveCubicGcdRootKActualData d lam base
      hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK x)) :
    d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed x = 0 ∧
      d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed x = 0 := by
  let p := sixNodeCubicGcdFourLineToRootK x
  let z := d.positiveRootKProbabilityTangentChart
    hlam hbasePos hbaseSum hbaseFixed p
  let w := d.positiveRootKWeightChart
    hlam hbasePos hbaseSum hbaseFixed p
  have hnormalCoeff : sixNodeExplicitFactorNormalCoefficients lam w = 0 := by
    funext j
    change (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ) = 0
    have hz := hdata.normal_zero
    change sixNodeExplicitFactorNormal lam w = 0 at hz
    rw [hz]
    simp
  have hlower : sixNodePositiveTangentCurrentLowerNormal lam base z = 0 := by
    change sixNodeCleanFactorCoordinateCurrentLowerNormal
      (sixNodeExplicitFactorCoordinates lam w) = 0
    simp [sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates, hnormalCoeff]
  have hupper : sixNodePositiveTangentCurrentUpperNormal lam base z = 0 := by
    change sixNodeCleanFactorCoordinateCurrentUpperNormal
      (sixNodeExplicitFactorCoordinates lam w) = 0
    simp [sixNodeCleanFactorCoordinateCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates, hnormalCoeff]
  exact ⟨by
    simpa only [positiveFourLineCurrentLowerNormal, p, z] using hlower,
    by
      simpa only [positiveFourLineCurrentUpperNormal, p, z] using hupper⟩

/-- The four explicit fixed-factor allocation lines give a continuous
coefficient matrix for the two current moving normals. -/
theorem exists_positiveFourLineCurrentNormalCoefficientData
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    Nonempty (PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed) := by
  let lower := d.positiveFourLineCurrentLowerNormal
    lam base hlam hbasePos hbaseSum hbaseFixed
  let upper := d.positiveFourLineCurrentUpperNormal
    lam base hlam hbasePos hbaseSum hbaseFixed
  have hlowerSmooth : ContDiffAt ℝ 6 lower 0 := by
    simpa only [lower] using d.positiveFourLineCurrentLowerNormal_contDiffAt_six
      hlam hbasePos hbaseSum hbaseFixed hK hrs
  have hupperSmooth : ContDiffAt ℝ 6 upper 0 := by
    simpa only [upper] using d.positiveFourLineCurrentUpperNormal_contDiffAt_six
      hlam hbasePos hbaseSum hbaseFixed hK hrs
  have hactualAC := d.eventually_fourLineAC_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualAD := d.eventually_fourLineAD_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualBD := d.eventually_fourLineBD_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualBC := d.eventually_fourLineBC_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hlowerAC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, kt.2), 0), kt.2) = 0 := by
    filter_upwards [hactualAC] with kt hkt
    exact (d.positiveFourLineCurrentNormals_eq_zero_of_actual
      hlam hbasePos hbaseSum hbaseFixed _ hkt).1
  have hupperAC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, kt.2), 0), kt.2) = 0 := by
    filter_upwards [hactualAC] with kt hkt
    exact (d.positiveFourLineCurrentNormals_eq_zero_of_actual
      hlam hbasePos hbaseSum hbaseFixed _ hkt).2
  have hlowerAD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, 0), kt.2), kt.2) = 0 := by
    filter_upwards [hactualAD] with kt hkt
    exact (d.positiveFourLineCurrentNormals_eq_zero_of_actual
      hlam hbasePos hbaseSum hbaseFixed _ hkt).1
  have hupperAD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, 0), kt.2), kt.2) = 0 := by
    filter_upwards [hactualAD] with kt hkt
    exact (d.positiveFourLineCurrentNormals_eq_zero_of_actual
      hlam hbasePos hbaseSum hbaseFixed _ hkt).2
  have hlowerBD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, 0), kt.2), 0) = 0 := by
    filter_upwards [hactualBD] with kt hkt
    exact (d.positiveFourLineCurrentNormals_eq_zero_of_actual
      hlam hbasePos hbaseSum hbaseFixed _ hkt).1
  have hupperBD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, 0), kt.2), 0) = 0 := by
    filter_upwards [hactualBD] with kt hkt
    exact (d.positiveFourLineCurrentNormals_eq_zero_of_actual
      hlam hbasePos hbaseSum hbaseFixed _ hkt).2
  have hlowerBC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, kt.2), 0), 0) = 0 := by
    filter_upwards [hactualBC] with kt hkt
    exact (d.positiveFourLineCurrentNormals_eq_zero_of_actual
      hlam hbasePos hbaseSum hbaseFixed _ hkt).1
  have hupperBC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, kt.2), 0), 0) = 0 := by
    filter_upwards [hactualBC] with kt hkt
    exact (d.positiveFourLineCurrentNormals_eq_zero_of_actual
      hlam hbasePos hbaseSum hbaseFixed _ hkt).2
  obtain ⟨lowerPrimary, lowerOpposite, hlowerPrimary,
      hlowerOpposite, hlowerEq⟩ :=
    exists_contDiffAt_fourLine_pair_decomposition_of_all_line_values_contDiff_zero
      (P := Fin 2 → ℝ) hlowerSmooth hlowerAD hlowerAC hlowerBD hlowerBC
  obtain ⟨upperPrimary, upperOpposite, hupperPrimary,
      hupperOpposite, hupperEq⟩ :=
    exists_contDiffAt_fourLine_pair_decomposition_of_all_line_values_contDiff_zero
      (P := Fin 2 → ℝ) hupperSmooth hupperAD hupperAC hupperBD hupperBC
  exact ⟨{
    lowerPrimary := lowerPrimary
    lowerOpposite := lowerOpposite
    upperPrimary := upperPrimary
    upperOpposite := upperOpposite
    lowerPrimary_contDiffAt_zero := hlowerPrimary
    lowerOpposite_contDiffAt_zero := hlowerOpposite
    upperPrimary_contDiffAt_zero := hupperPrimary
    upperOpposite_contDiffAt_zero := hupperOpposite
    lowerPrimary_continuousAt := hlowerPrimary.continuousAt
    lowerOpposite_continuousAt := hlowerOpposite.continuousAt
    upperPrimary_continuousAt := hupperPrimary.continuousAt
    upperOpposite_continuousAt := hupperOpposite.continuousAt
    lower_eq := by
      change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
        nhds (((0, 0), 0), 0), _
      simpa only [lower, sixNodePositiveCubicGcdFourLinePrimaryGenerator,
        sixNodePositiveCubicGcdFourLineOppositeGenerator] using hlowerEq
    upper_eq := by
      change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
        nhds (((0, 0), 0), 0), _
      simpa only [upper, sixNodePositiveCubicGcdFourLinePrimaryGenerator,
        sixNodePositiveCubicGcdFourLineOppositeGenerator] using hupperEq }⟩

end SixNodeCubicGcdSplitRootData

end

end ProofProject
