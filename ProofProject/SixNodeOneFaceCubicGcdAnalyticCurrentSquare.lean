module

public import ProofProject.SixNodeOneFaceCubicGcdFourLineAnalyticData
public import ProofProject.AnalyticFourLineHorizontalFaceDivisionReduction

@[expose] public section


/-!
# Analytic current-normal square at a one-face cubic-gcd point

This file changes the canonical analytic square from the algebraic
four-line generators to the two current moving normals. It also
identifies the signed missing amplitude as the distinguished horizontal
coordinate of the generic four-line local-ring model.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

/-- Split the two `Fin 2` passive coordinates into the scalar passive
quadratic coefficient and the distinguished signed endpoint amplitude. -/
noncomputable def sixNodeOneFaceFourLineHorizontalLinearEquiv :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      AnalyticFourLineHorizontalSource (P := ℝ) :=
  ({
    toFun := fun x ↦
      (((((x.1.1.1 0, x.1.1.1 1), x.1.1.2), x.1.2), x.2))
    invFun := fun x ↦
      (((![x.1.1.1.1, x.1.1.1.2], x.1.1.2), x.1.2), x.2)
    left_inv := by
      intro x
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · funext i
            fin_cases i <;> simp
          · rfl
        · rfl
      · rfl
    right_inv := by intro x; rfl
    map_add' := by
      intro x y
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> rfl
          · rfl
        · rfl
      · rfl
    map_smul' := by
      intro t x
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> rfl
          · rfl
        · rfl
      · rfl
  } : SixNodeCubicGcdFourLineSource ≃ₗ[ℝ]
      AnalyticFourLineHorizontalSource (P := ℝ)).toContinuousLinearEquiv

@[simp]
theorem sixNodeOneFaceFourLineHorizontalLinearEquiv_apply
    (x : SixNodeCubicGcdFourLineSource) :
    sixNodeOneFaceFourLineHorizontalLinearEquiv x =
      (((((x.1.1.1 0, x.1.1.1 1), x.1.1.2), x.1.2), x.2)) := rfl

@[simp]
theorem sixNodeOneFaceFourLineHorizontalLinearEquiv_symm_apply
    (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
    sixNodeOneFaceFourLineHorizontalLinearEquiv.symm x =
      (((![x.1.1.1.1, x.1.1.1.2], x.1.1.2), x.1.2), x.2) := rfl

@[simp]
theorem oneFaceHorizontalEquiv_primaryGenerator
    (x : SixNodeCubicGcdFourLineSource) :
    analyticFourLinePrimaryGenerator
        (sixNodeOneFaceFourLineHorizontalLinearEquiv x) =
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x := rfl

@[simp]
theorem oneFaceHorizontalEquiv_oppositeGenerator
    (x : SixNodeCubicGcdFourLineSource) :
    analyticFourLineOppositeGenerator
        (sixNodeOneFaceFourLineHorizontalLinearEquiv x) =
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator x := rfl

@[simp]
theorem oneFaceHorizontalEquiv_horizontalCoordinate
    (x : SixNodeCubicGcdFourLineSource) :
    analyticFourLineHorizontalCoordinate
        (sixNodeOneFaceFourLineHorizontalLinearEquiv x) =
      x.1.1.1 1 := rfl

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The analytic square after changing from the algebraic generators to the
lower and upper current moving normals. -/
structure OneFaceFourLineAnalyticCurrentNormalSquareData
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
  coefficient : d.OneFaceFourLineCurrentNormalCoefficientData
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  determinant_ne : coefficient.determinant 0 ≠ 0
  algebraicSquare : d.OneFaceFourLineReturnedNormalPairSquareData
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  lowerQuad : SixNodeCubicGcdFourLineSource → ℝ
  lowerCross : SixNodeCubicGcdFourLineSource → ℝ
  lowerOpposite : SixNodeCubicGcdFourLineSource → ℝ
  upperQuad : SixNodeCubicGcdFourLineSource → ℝ
  upperCross : SixNodeCubicGcdFourLineSource → ℝ
  upperOpposite : SixNodeCubicGcdFourLineSource → ℝ
  coefficient_lowerPrimary_analyticAt :
    AnalyticAt ℝ coefficient.lowerPrimary 0
  coefficient_lowerOpposite_analyticAt :
    AnalyticAt ℝ coefficient.lowerOpposite 0
  coefficient_upperPrimary_analyticAt :
    AnalyticAt ℝ coefficient.upperPrimary 0
  coefficient_upperOpposite_analyticAt :
    AnalyticAt ℝ coefficient.upperOpposite 0
  lowerQuad_analyticAt : AnalyticAt ℝ lowerQuad 0
  lowerCross_analyticAt : AnalyticAt ℝ lowerCross 0
  lowerOpposite_analyticAt : AnalyticAt ℝ lowerOpposite 0
  upperQuad_analyticAt : AnalyticAt ℝ upperQuad 0
  upperCross_analyticAt : AnalyticAt ℝ upperCross 0
  upperOpposite_analyticAt : AnalyticAt ℝ upperOpposite 0
  lower_square : ∀ᶠ x in nhds 0,
    d.oneFaceFourLineLowerIncrement lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed x =
      d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed x ^ 2 * lowerQuad x +
        d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed x *
          d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed x * lowerCross x +
        d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed x ^ 2 *
          lowerOpposite x
  upper_square : ∀ᶠ x in nhds 0,
    d.oneFaceFourLineUpperIncrement lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed x =
      d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed x ^ 2 * upperQuad x +
        d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed x *
          d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed x * upperCross x +
        d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed x ^ 2 *
          upperOpposite x

/-- The canonical analytic coefficient matrix and canonical analytic
algebraic square give an analytic square in the current normals. -/
theorem nonempty_oneFaceFourLineAnalyticCurrentNormalSquareData
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {r₀ r₁ r₂ : ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base) :
    Nonempty (d.OneFaceFourLineAnalyticCurrentNormalSquareData
      lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
        hdet henergy hfixed) := by
  obtain ⟨analyticCoeff⟩ :=
    d.nonempty_oneFaceFourLineAnalyticCurrentNormalCoefficientData
      hord.injective hap hbaseAlpha hbaseSum hdet henergy hdetNext
        henergyNext hfixed hPzero hself hK hrs
  have hbaseNonnegative : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hia : i = alpha
    · subst i
      rw [hbaseAlpha]
    · exact (hbaseRetained i hia).le
  have henergyNonnegative : 0 ≤ threeStepWeightEnergy lam base := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hbaseNonnegative i) (sq_nonneg _)
  have henergyPos : 0 < threeStepWeightEnergy lam base :=
    lt_of_le_of_ne henergyNonnegative henergy.symm
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hord.injective hdet henergy
  have hphaseNonnegative : ∀ i, 0 ≤ phase.weight i := by
    simpa only [hphase.weight_eq] using hbaseNonnegative
  have hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) := by
    have hs := phase.cubicSigns_of_nonnegative_fixedSheet
      (Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
      hord hphaseNonnegative
      (by simpa only [hphase.energy_eq] using henergyPos)
      henergyPos
      (by simpa only [hphase.cubic_eq] using hfixed)
    simpa only [hphase.cubic_eq] using hs
  obtain ⟨rho', hrho', sigma', hsigma', hphaseK⟩ :=
    phase.exists_secondKind_rootRectangle_of_nonnegative
      hord hphaseNonnegative
        (by simpa only [hphase.energy_eq] using henergyPos)
        (by simpa only [hphase.cubic_eq] using hPsign)
  have hK' : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho') * (X - C sigma') := by
    calc
      sixNodeExplicitRecoveredQuadratic lam base = phase.secondKind :=
        sixNodeExplicitRecoveredQuadratic_eq_secondKind hord.injective hphase
      _ = (X - C rho') * (X - C sigma') := hphaseK
  have hrs' : rho' < sigma' :=
    lt_of_le_of_lt hrho'.2
      (lt_of_lt_of_le hord.2.2.1 hsigma'.1)
  have hrhoRoot :
      (sixNodeExplicitRecoveredQuadratic lam base).eval rho' = 0 := by
    rw [hK']
    simp
  have hsigmaRoot :
      (sixNodeExplicitRecoveredQuadratic lam base).eval sigma' = 0 := by
    rw [hK']
    simp
  have hrhoCases : rho' = rho ∨ rho' = sigma := by
    rw [hK] at hrhoRoot
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hrhoRoot
    rcases mul_eq_zero.mp hrhoRoot with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hsigmaCases : sigma' = rho ∨ sigma' = sigma := by
    rw [hK] at hsigmaRoot
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hsigmaRoot
    rcases mul_eq_zero.mp hsigmaRoot with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hrhoEq : rho' = rho := by
    rcases hrhoCases with h | h
    · exact h
    · exfalso
      rcases hsigmaCases with hs | hs <;> linarith
  have hsigmaEq : sigma' = sigma := by
    rcases hsigmaCases with h | h
    · exfalso
      linarith
    · exact h
  have hrho : rho ∈ Icc (lam 1) (lam 2) := by
    rw [← hrhoEq]
    exact hrho'
  have hsigma : sigma ∈ Icc (lam 3) (lam 4) := by
    rw [← hsigmaEq]
    exact hsigma'
  have hfixedSelf : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam base =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    calc
      sixNodeCanonicalCubic lam base * sixNodeCanonicalCubic lam base =
          sixNodeCanonicalCubic lam base *
            sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
        rw [hself]
      _ = sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base) := hfixed
  have hGne_of_nodal_nonnegative {x : ℝ}
      (hx : 0 ≤ (sixNodeNodalPolynomial lam).eval x) :
      (sixNodeCanonicalCubic lam base).eval x ≠ 0 := by
    intro hzero
    have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hfixedSelf
    simp only [eval_mul, eval_add, eval_C] at heval
    rw [hzero, zero_mul] at heval
    linarith
  have hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0 :=
    hGne_of_nodal_nonnegative
      (sixNodeNodalPolynomial_nonneg_on_one_two hord hrho)
  have hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0 :=
    hGne_of_nodal_nonnegative
      (sixNodeNodalPolynomial_nonneg_on_three_four hord hsigma)
  have hGfactor : sixNodeCanonicalCubic lam base =
      (X - C r₀) * (X - C r₁) * (X - C r₂) := by
    rw [← hPzero]
    exact d.positiveCubic_zero
  have hG₀ : (sixNodeCanonicalCubic lam base).eval r₀ = 0 := by
    simp [hGfactor]
  have hG₁ : (sixNodeCanonicalCubic lam base).eval r₁ = 0 := by
    simp [hGfactor]
  have hG₂ : (sixNodeCanonicalCubic lam base).eval r₂ = 0 := by
    simp [hGfactor]
  have hKne {r : ℝ}
      (hGr : (sixNodeCanonicalCubic lam base).eval r = 0) :
      (sixNodeExplicitRecoveredQuadratic lam base).eval r ≠ 0 := by
    intro hKr
    rw [hK] at hKr
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hKr
    rcases mul_eq_zero.mp hKr with hr | hr
    · have hre : r = rho := sub_eq_zero.mp hr
      rw [hre] at hGr
      exact hGrho hGr
    · have hre : r = sigma := sub_eq_zero.mp hr
      rw [hre] at hGr
      exact hGsigma hGr
  have hK₀ := hKne hG₀
  have hK₁ := hKne hG₁
  have hK₂ := hKne hG₂
  have hcoeff : analyticCoeff.data.determinant 0 ≠ 0 :=
    analyticCoeff.data.determinant_ne_zero_actual
      hdetNext henergyNext hself hPzero hK hrs
        hK₀ hK₁ hK₂ hGrho hGsigma hr₀r₁ hr₀r₂ hr₁r₂
  obtain ⟨analyticSquare⟩ :=
    d.nonempty_oneFaceFourLineAnalyticReturnedNormalPairSquareData
      hord.injective hap hbaseAlpha hbaseRetained hbaseSum hdet henergy
        hdetNext henergyNext hfixed hPzero hself hK hrs
  let change := analyticCoeff.data.generatorChange hcoeff
  let lowerQuad := fun x ↦
    change.primaryLower x ^ 2 * analyticSquare.data.lowerQuad x +
      change.primaryLower x * change.oppositeLower x *
        analyticSquare.data.lowerCross x +
      change.oppositeLower x ^ 2 * analyticSquare.data.lowerOpposite x
  let lowerCross := fun x ↦
    2 * change.primaryLower x * change.primaryUpper x *
        analyticSquare.data.lowerQuad x +
      (change.primaryLower x * change.oppositeUpper x +
          change.primaryUpper x * change.oppositeLower x) *
        analyticSquare.data.lowerCross x +
      2 * change.oppositeLower x * change.oppositeUpper x *
        analyticSquare.data.lowerOpposite x
  let lowerOpposite := change.lowerOppositeCoefficient analyticSquare.data
  let upperQuad := fun x ↦
    change.primaryUpper x ^ 2 * analyticSquare.data.upperQuad x +
      change.primaryUpper x * change.oppositeUpper x *
        analyticSquare.data.upperCross x +
      change.oppositeUpper x ^ 2 * analyticSquare.data.upperOpposite x
  let upperCross := fun x ↦
    2 * change.primaryUpper x * change.primaryLower x *
        analyticSquare.data.upperQuad x +
      (change.primaryUpper x * change.oppositeLower x +
          change.primaryLower x * change.oppositeUpper x) *
        analyticSquare.data.upperCross x +
      2 * change.oppositeUpper x * change.oppositeLower x *
        analyticSquare.data.upperOpposite x
  let upperOpposite := change.upperOppositeCoefficient analyticSquare.data
  have hdetA : AnalyticAt ℝ analyticCoeff.data.determinant 0 := by
    exact (analyticCoeff.lowerPrimary_analyticAt.mul
      analyticCoeff.upperOpposite_analyticAt).sub
        (analyticCoeff.lowerOpposite_analyticAt.mul
          analyticCoeff.upperPrimary_analyticAt)
  have hprimaryLower : AnalyticAt ℝ change.primaryLower 0 := by
    exact analyticCoeff.upperOpposite_analyticAt.div hdetA hcoeff
  have hprimaryUpper : AnalyticAt ℝ change.primaryUpper 0 := by
    exact analyticCoeff.lowerOpposite_analyticAt.neg.div hdetA hcoeff
  have hoppositeLower : AnalyticAt ℝ change.oppositeLower 0 := by
    exact analyticCoeff.upperPrimary_analyticAt.neg.div hdetA hcoeff
  have hoppositeUpper : AnalyticAt ℝ change.oppositeUpper 0 := by
    exact analyticCoeff.lowerPrimary_analyticAt.div hdetA hcoeff
  have hlowerQuad : AnalyticAt ℝ lowerQuad 0 := by
    exact (((hprimaryLower.pow 2).mul analyticSquare.lowerQuad_analyticAt).add
      ((hprimaryLower.mul hoppositeLower).mul
        analyticSquare.lowerCross_analyticAt)).add
      ((hoppositeLower.pow 2).mul analyticSquare.lowerOpposite_analyticAt)
  have hlowerCross : AnalyticAt ℝ lowerCross 0 := by
    exact ((((analyticAt_const.mul hprimaryLower).mul hprimaryUpper).mul
      analyticSquare.lowerQuad_analyticAt).add
      (((hprimaryLower.mul hoppositeUpper).add
        (hprimaryUpper.mul hoppositeLower)).mul
          analyticSquare.lowerCross_analyticAt)).add
      (((analyticAt_const.mul hoppositeLower).mul hoppositeUpper).mul
        analyticSquare.lowerOpposite_analyticAt)
  have hlowerOpposite : AnalyticAt ℝ lowerOpposite 0 := by
    exact (((hprimaryUpper.pow 2).mul analyticSquare.lowerQuad_analyticAt).add
      ((hprimaryUpper.mul hoppositeUpper).mul
        analyticSquare.lowerCross_analyticAt)).add
      ((hoppositeUpper.pow 2).mul analyticSquare.lowerOpposite_analyticAt)
  have hupperQuad : AnalyticAt ℝ upperQuad 0 := by
    exact (((hprimaryUpper.pow 2).mul analyticSquare.upperQuad_analyticAt).add
      ((hprimaryUpper.mul hoppositeUpper).mul
        analyticSquare.upperCross_analyticAt)).add
      ((hoppositeUpper.pow 2).mul analyticSquare.upperOpposite_analyticAt)
  have hupperCross : AnalyticAt ℝ upperCross 0 := by
    exact ((((analyticAt_const.mul hprimaryUpper).mul hprimaryLower).mul
      analyticSquare.upperQuad_analyticAt).add
      (((hprimaryUpper.mul hoppositeLower).add
        (hprimaryLower.mul hoppositeUpper)).mul
          analyticSquare.upperCross_analyticAt)).add
      (((analyticAt_const.mul hoppositeUpper).mul hoppositeLower).mul
        analyticSquare.upperOpposite_analyticAt)
  have hupperOpposite : AnalyticAt ℝ upperOpposite 0 := by
    exact (((hprimaryLower.pow 2).mul analyticSquare.upperQuad_analyticAt).add
      ((hprimaryLower.mul hoppositeLower).mul
        analyticSquare.upperCross_analyticAt)).add
      ((hoppositeLower.pow 2).mul analyticSquare.upperOpposite_analyticAt)
  refine ⟨{
    coefficient := analyticCoeff.data
    determinant_ne := hcoeff
    algebraicSquare := analyticSquare.data
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerOpposite := lowerOpposite
    upperQuad := upperQuad
    upperCross := upperCross
    upperOpposite := upperOpposite
    coefficient_lowerPrimary_analyticAt :=
      analyticCoeff.lowerPrimary_analyticAt
    coefficient_lowerOpposite_analyticAt :=
      analyticCoeff.lowerOpposite_analyticAt
    coefficient_upperPrimary_analyticAt :=
      analyticCoeff.upperPrimary_analyticAt
    coefficient_upperOpposite_analyticAt :=
      analyticCoeff.upperOpposite_analyticAt
    lowerQuad_analyticAt := hlowerQuad
    lowerCross_analyticAt := hlowerCross
    lowerOpposite_analyticAt := hlowerOpposite
    upperQuad_analyticAt := hupperQuad
    upperCross_analyticAt := hupperCross
    upperOpposite_analyticAt := hupperOpposite
    lower_square := by
      filter_upwards [analyticSquare.data.lower_square,
        change.primary_eq, change.opposite_eq] with x hx hg hh
      rw [hg, hh] at hx
      rw [hx]
      simp only [lowerQuad, lowerCross, lowerOpposite,
        OneFaceFourLineCurrentNormalGeneratorChangeData.lowerOppositeCoefficient]
      ring
    upper_square := by
      filter_upwards [analyticSquare.data.upper_square,
        change.primary_eq, change.opposite_eq] with x hx hg hh
      rw [hg, hh] at hx
      rw [hx]
      simp only [upperQuad, upperCross, upperOpposite,
        OneFaceFourLineCurrentNormalGeneratorChangeData.upperOppositeCoefficient]
      ring }⟩

end SixNodeCubicGcdSplitRootData

end

end ProofProject
