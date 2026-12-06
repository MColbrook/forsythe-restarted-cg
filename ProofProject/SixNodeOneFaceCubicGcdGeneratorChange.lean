module

public import ProofProject.FourLineCompleteIntersectionFirstOrderDivision
public import ProofProject.SixNodeOneFaceCubicGcdFourLineActual
public import ProofProject.SixNodeOneFaceCubicGcdFixedForwardConditional

@[expose] public section


/-!
# Current-normal generator change on the one-face cubic-gcd chart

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
structure OneFaceFourLineCurrentNormalCoefficientData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) where
  lowerPrimary : SixNodeCubicGcdFourLineSource → ℝ
  lowerOpposite : SixNodeCubicGcdFourLineSource → ℝ
  upperPrimary : SixNodeCubicGcdFourLineSource → ℝ
  upperOpposite : SixNodeCubicGcdFourLineSource → ℝ
  lowerPrimary_continuousAt : ContinuousAt lowerPrimary 0
  lowerOpposite_continuousAt : ContinuousAt lowerOpposite 0
  upperPrimary_continuousAt : ContinuousAt upperPrimary 0
  upperOpposite_continuousAt : ContinuousAt upperOpposite 0
  lower_eq : ∀ᶠ x in nhds 0,
    d.oneFaceFourLineCurrentLowerNormal
        lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed x =
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x * lowerPrimary x +
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator x * lowerOpposite x
  upper_eq : ∀ᶠ x in nhds 0,
    d.oneFaceFourLineCurrentUpperNormal
        lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed x =
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x * upperPrimary x +
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator x * upperOpposite x

namespace OneFaceFourLineCurrentNormalCoefficientData

variable {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
variable {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
variable {hbaseAlpha : base alpha = 0}
variable {hsum : ∑ i : Fin 6, base i = 1}
variable {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
variable {henergy : threeStepWeightEnergy lam base ≠ 0}
variable {hfixed : sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
    sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
variable {d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂}

/-- Determinant of the current-normal coefficient matrix. -/
def determinant
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  coeff.lowerPrimary x * coeff.upperOpposite x -
    coeff.lowerOpposite x * coeff.upperPrimary x

theorem determinant_continuousAt
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    ContinuousAt coeff.determinant 0 := by
  exact (coeff.lowerPrimary_continuousAt.mul
    coeff.upperOpposite_continuousAt).sub
      (coeff.lowerOpposite_continuousAt.mul
        coeff.upperPrimary_continuousAt)

/-- Invert the continuous two-by-two coefficient matrix. -/
noncomputable def generatorChange
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed where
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
    simp only [sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator] at hlower hupper ⊢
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
    simp only [sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator] at hlower hupper ⊢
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
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    Nonempty (OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) := by
  exact ⟨coeff.generatorChange hcoeff⟩

end OneFaceFourLineCurrentNormalCoefficientData

theorem oneFaceFourLineCurrentLowerNormal_contDiffAt_six
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    ContDiffAt ℝ 6
      (d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout := (analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs).1.contDiffAt.of_le
        (show (6 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hinner := d.oneFaceFourLineChart_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed |>.of_le
      (show (6 : WithTop ℕ∞) ≤ 12 by norm_num)
  have hzero := d.oneFaceFourLineChart_zero
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hout' : ContDiffAt ℝ 6
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed 0) := by
    rw [hzero]
    exact hout
  change ContDiffAt ℝ 6
    (fun x ↦ sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed x)) 0
  exact hout'.comp 0 hinner

theorem oneFaceFourLineCurrentUpperNormal_contDiffAt_six
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    ContDiffAt ℝ 6
      (d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout := (analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs).2.contDiffAt.of_le
        (show (6 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hinner := d.oneFaceFourLineChart_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed |>.of_le
      (show (6 : WithTop ℕ∞) ≤ 12 by norm_num)
  have hzero := d.oneFaceFourLineChart_zero
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hout' : ContDiffAt ℝ 6
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed 0) := by
    rw [hzero]
    exact hout
  change ContDiffAt ℝ 6
    (fun x ↦ sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed x)) 0
  exact hout'.comp 0 hinner

/-- The four explicit fixed-factor allocation lines give a continuous
coefficient matrix for the two current moving normals. -/
theorem exists_oneFaceFourLineCurrentNormalCoefficientData
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    Nonempty (OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) := by
  let lower := d.oneFaceFourLineCurrentLowerNormal
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  let upper := d.oneFaceFourLineCurrentUpperNormal
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hlowerSmooth : ContDiffAt ℝ 6 lower 0 := by
    simpa only [lower] using d.oneFaceFourLineCurrentLowerNormal_contDiffAt_six
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed hK hrs
  have hupperSmooth : ContDiffAt ℝ 6 upper 0 := by
    simpa only [upper] using d.oneFaceFourLineCurrentUpperNormal_contDiffAt_six
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed hK hrs
  have hzeroLower
      (hnormal : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
        sixNodeExplicitFactorNormal lam
          (sixNodeOneFaceWeight base alpha pivot
            (d.oneFaceFourLineChart
              hlam hap hbaseAlpha hsum hdet henergy hfixed
                (((kt.1, kt.2), 0), kt.2))) = 0) :
      ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
        lower (((kt.1, kt.2), 0), kt.2) = 0 := by
    filter_upwards [hnormal] with kt hkt
    simp [lower, oneFaceFourLineCurrentLowerNormal,
      sixNodeOneFaceCurrentLowerMovingNormal, hkt]
  have hzeroUpper
      (hnormal : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
        sixNodeExplicitFactorNormal lam
          (sixNodeOneFaceWeight base alpha pivot
            (d.oneFaceFourLineChart
              hlam hap hbaseAlpha hsum hdet henergy hfixed
                (((kt.1, kt.2), 0), kt.2))) = 0) :
      ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
        upper (((kt.1, kt.2), 0), kt.2) = 0 := by
    filter_upwards [hnormal] with kt hkt
    simp [upper, oneFaceFourLineCurrentUpperNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, hkt]
  have hnormalAC := d.eventually_oneFaceFourLineAC_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalAD := d.eventually_oneFaceFourLineAD_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalBD := d.eventually_oneFaceFourLineBD_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalBC := d.eventually_oneFaceFourLineBC_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hlowerAC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, kt.2), 0), kt.2) = 0 := hzeroLower hnormalAC
  have hupperAC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, kt.2), 0), kt.2) = 0 := hzeroUpper hnormalAC
  have hlowerAD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, 0), kt.2), kt.2) = 0 := by
    filter_upwards [hnormalAD] with kt hkt
    simp [lower, oneFaceFourLineCurrentLowerNormal,
      sixNodeOneFaceCurrentLowerMovingNormal, hkt]
  have hupperAD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, 0), kt.2), kt.2) = 0 := by
    filter_upwards [hnormalAD] with kt hkt
    simp [upper, oneFaceFourLineCurrentUpperNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, hkt]
  have hlowerBD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, 0), kt.2), 0) = 0 := by
    filter_upwards [hnormalBD] with kt hkt
    simp [lower, oneFaceFourLineCurrentLowerNormal,
      sixNodeOneFaceCurrentLowerMovingNormal, hkt]
  have hupperBD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, 0), kt.2), 0) = 0 := by
    filter_upwards [hnormalBD] with kt hkt
    simp [upper, oneFaceFourLineCurrentUpperNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, hkt]
  have hlowerBC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, kt.2), 0), 0) = 0 := by
    filter_upwards [hnormalBC] with kt hkt
    simp [lower, oneFaceFourLineCurrentLowerNormal,
      sixNodeOneFaceCurrentLowerMovingNormal, hkt]
  have hupperBC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, kt.2), 0), 0) = 0 := by
    filter_upwards [hnormalBC] with kt hkt
    simp [upper, oneFaceFourLineCurrentUpperNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, hkt]
  obtain ⟨lowerPrimary, lowerOpposite, hlowerPrimary,
      hlowerOpposite, hlowerEq⟩ :=
    exists_contDiffAt_fourLine_pair_decomposition_of_all_line_values
      (P := Fin 2 → ℝ) hlowerSmooth hlowerAD hlowerAC hlowerBD hlowerBC
  obtain ⟨upperPrimary, upperOpposite, hupperPrimary,
      hupperOpposite, hupperEq⟩ :=
    exists_contDiffAt_fourLine_pair_decomposition_of_all_line_values
      (P := Fin 2 → ℝ) hupperSmooth hupperAD hupperAC hupperBD hupperBC
  exact ⟨{
    lowerPrimary := lowerPrimary
    lowerOpposite := lowerOpposite
    upperPrimary := upperPrimary
    upperOpposite := upperOpposite
    lowerPrimary_continuousAt := hlowerPrimary
    lowerOpposite_continuousAt := hlowerOpposite
    upperPrimary_continuousAt := hupperPrimary
    upperOpposite_continuousAt := hupperOpposite
    lower_eq := by
      change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
        nhds (((0, 0), 0), 0), _
      simpa only [lower, sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hlowerEq
    upper_eq := by
      change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
        nhds (((0, 0), 0), 0), _
      simpa only [upper, sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hupperEq }⟩

end SixNodeCubicGcdSplitRootData

end

end ProofProject
