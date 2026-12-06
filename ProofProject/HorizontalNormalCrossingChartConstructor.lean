module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNormalCrossing
public import ProofProject.SixNodeQuadraticGcdNormalCrossingCoefficient

@[expose] public section


/-!
# Constructing a horizontal normal-crossing chart from its two axes

Once the horizontal and primary normals have been straightened, the only
remaining geometric input is that the pulled opposite normal vanishes on
the two crossing axes and has a nonzero diagonal quadratic coefficient.
This file performs the two finite-regularity Hadamard divisions and packages
the result as `HorizontalNormalCrossingChartData`.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {E P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

abbrev HorizontalNormalCrossingCore (P : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  ((P × ℝ) × ℝ) × ℝ

abbrev HorizontalNormalCrossingCoord (P : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  HorizontalNormalCrossingCore P × ℝ

/-- A differentiable scalar germ on the crossing core has zero first jet
when it vanishes on both coordinate sheets. -/
theorem fderiv_horizontalNormalCrossingCore_eq_zero_of_axes
    {g : HorizontalNormalCrossingCore P → ℝ}
    (hg : DifferentiableAt ℝ g 0)
    (hvalueV : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      g (pu, 0) = 0)
    (hvalueU : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      g ((pv.1, 0), pv.2) = 0) :
    fderiv ℝ g 0 = 0 := by
  let A := (P × ℝ) × ℝ
  let Core := A × ℝ
  let incV : A →L[ℝ] Core := ContinuousLinearMap.inl ℝ A ℝ
  let incU : ℝ →L[ℝ] Core := ContinuousLinearMap.inr ℝ A ℝ
  have hcompV : HasFDerivAt (fun pu : A ↦ g (incV pu))
      ((fderiv ℝ g 0).comp incV) 0 := by
    have hraw := HasFDerivAt.comp
      (f := fun pu : A ↦ incV pu) (g := g) 0
        hg.hasFDerivAt incV.hasFDerivAt
    change HasFDerivAt (fun pu : A ↦ g (incV pu))
      ((fderiv ℝ g 0).comp incV) 0 at hraw
    exact hraw
  have heventV : (fun pu : A ↦ g (incV pu)) =ᶠ[nhds 0]
      (fun _ : A ↦ (0 : ℝ)) := by
    filter_upwards [hvalueV] with pu hpu
    change g (pu, 0) = 0
    exact hpu
  have hderivV : (fderiv ℝ g 0).comp incV = 0 := by
    rw [← hcompV.fderiv, heventV.fderiv_eq]
    simp
  have hlineT : Tendsto (fun t : ℝ ↦ (((0 : P), (0 : ℝ)), t))
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (((0 : P), (0 : ℝ)), t)) 0 := by
      fun_prop
    have hzero : (((0 : P), (0 : ℝ)), (0 : ℝ)) = 0 := by rfl
    rw [← hzero]
    exact hc
  have hrestrict := hlineT.eventually hvalueU
  have heventU : (fun t : ℝ ↦ g (incU t)) =ᶠ[nhds 0]
      (fun _ : ℝ ↦ (0 : ℝ)) := by
    filter_upwards [hrestrict] with t ht
    change g ((((0 : P), (0 : ℝ)), (0 : ℝ)), t) = 0
    exact ht
  have hcompU : HasFDerivAt (fun t : ℝ ↦ g (incU t))
      ((fderiv ℝ g 0).comp incU) 0 := by
    have hraw := HasFDerivAt.comp
      (f := fun t : ℝ ↦ incU t) (g := g) 0
        hg.hasFDerivAt incU.hasFDerivAt
    change HasFDerivAt (fun t : ℝ ↦ g (incU t))
      ((fderiv ℝ g 0).comp incU) 0 at hraw
    exact hraw
  have hderivU : (fderiv ℝ g 0).comp incU = 0 := by
    rw [← hcompU.fderiv, heventU.fderiv_eq]
    simp
  apply ContinuousLinearMap.ext
  intro q
  have hdecomp : q = incV q.1 + incU q.2 := by
    rcases q with ⟨⟨⟨p, h⟩, u⟩, v⟩
    ext <;> simp [A, Core, incV, incU]
  rw [hdecomp, map_add]
  have hVapply := congrArg (fun L : A →L[ℝ] ℝ ↦ L q.1) hderivV
  have hUapply := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L q.2) hderivU
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hVapply hUapply
  rw [hVapply, hUapply]
  simp

/-- Construct a horizontal normal-crossing package from a chart which has
already straightened the horizontal and primary normals.

The pulled opposite normal is a function of the coordinates
`(((p,h),u),v)` on the primary face.  Its vanishing on `v = 0` and `u = 0`
gives a factor `u*v`.  The exact scaled diagonal identity proves that the
factor is a unit.  A final first-order Hadamard division in the primary
coordinate gives the triangular shear term.
-/
theorem exists_horizontalNormalCrossingChartData_of_straightenedAxes_scaledDiagonal
    {primary opposite horizontal : E → ℝ} {x₀ : E}
    {chart : E → (((P × ℝ) × ℝ) × ℝ) × ℝ}
    {chart' : E ≃L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ}
    {inverse : ((((P × ℝ) × ℝ) × ℝ) × ℝ) → E}
    {scale : ℝ → ℝ} {c : ℝ}
    (hchart : ContDiffAt ℝ 8 chart x₀)
    (hchart' : HasFDerivAt chart
      (chart' : E →L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ) x₀)
    (hchart₀ : chart x₀ = 0)
    (hinverse : ContDiffAt ℝ 8 inverse 0)
    (hinverse₀ : inverse 0 = x₀)
    (hleft : ∀ᶠ x in nhds x₀, inverse (chart x) = x)
    (hopposite : ContDiffAt ℝ 8 opposite x₀)
    (hhorizontal : ∀ᶠ x in nhds x₀,
      horizontal x = (chart x).1.1.1.2)
    (hprimary : ∀ᶠ x in nhds x₀,
      primary x = (chart x).2)
    (hvalueV : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      opposite (inverse ((pu, 0), 0)) = 0)
    (hvalueU : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      opposite (inverse (((pv.1, 0), pv.2), 0)) = 0)
    (hlinear : fderiv ℝ
      (fun q : ((P × ℝ) × ℝ) × ℝ ↦
        opposite (inverse (q, 0))) 0 = 0)
    (hscale : ContDiffAt ℝ 2 scale 0)
    (hscale₀ : scale 0 ≠ 0)
    (hc : c ≠ 0)
    (hdiagonal : ∀ᶠ t in nhds (0 : ℝ),
      scale t * opposite
          (inverse (((((0 : P), 0), t), t), 0)) = c * t ^ 2) :
    ∃ data : HorizontalNormalCrossingChartData
        (P := P) primary opposite horizontal x₀,
      data.chart = chart := by
  let g : HorizontalNormalCrossingCore P → ℝ :=
    fun q ↦ opposite (inverse (q, 0))
  have hinsert : ContDiff ℝ 8
      (fun q : HorizontalNormalCrossingCore P ↦ (q, (0 : ℝ))) := by
    fun_prop
  have hg : ContDiffAt ℝ 7 g 0 := by
    have houter : ContDiffAt ℝ 8 opposite
        (inverse ((0 : HorizontalNormalCrossingCore P), 0)) := by
      change ContDiffAt ℝ 8 opposite
        (inverse (0 : HorizontalNormalCrossingCoord P))
      rw [hinverse₀]
      exact hopposite
    have hinverseInsert : ContDiffAt ℝ 8
        (fun q : HorizontalNormalCrossingCore P ↦ inverse (q, 0)) 0 := by
      have hout : ContDiffAt ℝ 8 inverse
          ((fun q : HorizontalNormalCrossingCore P ↦ (q, (0 : ℝ))) 0) := by
        convert hinverse using 1 <;> simp
      exact ContDiffAt.comp
        (f := fun q : HorizontalNormalCrossingCore P ↦ (q, (0 : ℝ)))
          0 hout hinsert.contDiffAt
    have hcomp : ContDiffAt ℝ 8
        (fun q : HorizontalNormalCrossingCore P ↦
          opposite (inverse (q, 0))) 0 := by
      exact ContDiffAt.comp
        (f := fun q : HorizontalNormalCrossingCore P ↦ inverse (q, 0))
          0 houter hinverseInsert
    exact hcomp.of_le (by norm_num)
  have hvalueV' : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      g (pu, 0) = 0 := by
    simpa only [g] using hvalueV
  have hvalueU' : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      g ((pv.1, 0), pv.2) = 0 := by
    simpa only [g] using hvalueU
  let line : ℝ → HorizontalNormalCrossingCore P :=
    fun t ↦ ((((0 : P), 0), t), t)
  let diagonal : ℝ → ℝ := fun t ↦ g (line t)
  have hline : ContDiff ℝ 7 line := by
    dsimp only [line]
    fun_prop
  have hline₀ : line 0 = (0 : HorizontalNormalCrossingCore P) := by
    rfl
  have hdiagonalSmooth : ContDiffAt ℝ 2 diagonal 0 := by
    have hout : ContDiffAt ℝ 2 g (line 0) := by
      rw [hline₀]
      exact hg.of_le (by norm_num)
    exact hout.comp 0 (hline.of_le (by norm_num)).contDiffAt
  have hdiagonal' : ∀ᶠ t in nhds (0 : ℝ),
      scale t * diagonal t = c * t ^ 2 := by
    simpa only [diagonal, g, line] using hdiagonal
  have hcoefficient :
      secondOrderHadamardCoefficient diagonal 0 1 0 ≠ 0 :=
    secondOrderHadamardCoefficient_ne_zero_of_eventually_scaled_eq_sq
      hdiagonalSmooth hscale hscale₀ hc hdiagonal'
  have hlinear' : fderiv ℝ g
      ((((0 : P), 0), 0), 0) = 0 := by
    convert hlinear using 1 <;> rfl
  have hcoefficient' :
      secondOrderHadamardCoefficient
          (fun t : ℝ ↦ g ((((0 : P), 0), t), t)) 0 1 0 ≠ 0 := by
    convert hcoefficient using 1 <;> rfl
  obtain ⟨unitCore, hunitCore, hunitCore₀, hfactor⟩ :=
    exists_contDiffAt_crossing_factor_unit_of_axis_values_of_nonzero_diagonal
      (P := P × ℝ) (p₀ := (0 : P × ℝ)) (n := 5)
        hg hvalueV' hvalueU' hlinear' hcoefficient'
  let pulled : HorizontalNormalCrossingCoord P → ℝ :=
    fun q ↦ opposite (inverse q)
  let residual : HorizontalNormalCrossingCoord P → ℝ := fun q ↦
    pulled q - unitCore q.1 * (q.1.1.2 * q.1.2)
  have hpulled : ContDiffAt ℝ 8 pulled 0 := by
    have houter : ContDiffAt ℝ 8 opposite
        (inverse (0 : HorizontalNormalCrossingCoord P)) := by
      rw [hinverse₀]
      exact hopposite
    exact houter.comp 0 hinverse
  have hunitCoreFst : ContDiffAt ℝ 5
      (fun q : HorizontalNormalCrossingCoord P ↦ unitCore q.1) 0 := by
    have hfst : ContDiff ℝ 5
        (fun q : HorizontalNormalCrossingCoord P ↦ q.1) := by fun_prop
    have hout : ContDiffAt ℝ 5 unitCore
        ((0 : HorizontalNormalCrossingCoord P).1) := by
      change ContDiffAt ℝ 5 unitCore ((((0 : P), 0), 0), 0)
      exact hunitCore
    exact hout.comp 0 hfst.contDiffAt
  have hresidual : ContDiffAt ℝ 5 residual 0 := by
    dsimp only [residual]
    exact (hpulled.of_le (by norm_num)).sub
      (hunitCoreFst.mul (by fun_prop))
  have hface : ∀ᶠ q : HorizontalNormalCrossingCore P in nhds 0,
      residual (q, 0) = 0 := by
    filter_upwards [hfactor] with q hq
    dsimp only [residual, pulled, g] at hq ⊢
    rw [hq]
    ring
  obtain ⟨shearCoord, hshearCoord, hshearFactor⟩ :=
    exists_contDiffAt_factor_last
      (P := HorizontalNormalCrossingCore P) (F := ℝ) (n := 4)
        hresidual hface
  let unit : E → ℝ := fun x ↦ unitCore (chart x).1
  let shear : E → ℝ := fun x ↦ shearCoord (chart x)
  have hchartFive : ContDiffAt ℝ 5 chart x₀ :=
    hchart.of_le (by norm_num)
  have hchartFour : ContDiffAt ℝ 4 chart x₀ :=
    hchart.of_le (by norm_num)
  have hunit : ContDiffAt ℝ 4 unit x₀ := by
    have hout : ContDiffAt ℝ 5 unitCore (chart x₀).1 := by
      rw [hchart₀]
      change ContDiffAt ℝ 5 unitCore ((((0 : P), 0), 0), 0)
      exact hunitCore
    have hcomp : ContDiffAt ℝ 5 unit x₀ := by
      exact hout.comp x₀ (hchartFive.fst)
    exact hcomp.of_le (by norm_num)
  have hshear : ContDiffAt ℝ 4 shear x₀ := by
    have hout : ContDiffAt ℝ 4 shearCoord (chart x₀) := by
      rw [hchart₀]
      exact hshearCoord
    exact hout.comp x₀ hchartFour
  have hunit₀ : unit x₀ ≠ 0 := by
    dsimp only [unit]
    rw [hchart₀]
    change unitCore ((((0 : P), 0), 0), 0) ≠ 0
    exact hunitCore₀
  have hshearAtChart : ∀ᶠ q in nhds (chart x₀),
      residual q = q.2 * shearCoord q := by
    rw [hchart₀]
    change ∀ᶠ q in nhds
        ((0 : HorizontalNormalCrossingCore P), (0 : ℝ)),
      residual q = q.2 * shearCoord q
    simpa only [smul_eq_mul] using hshearFactor
  have hshearAtChart' :=
    hchart.continuousAt.tendsto.eventually hshearAtChart
  have hoppositeEq : ∀ᶠ x in nhds x₀,
      opposite x = unit x * ((chart x).1.1.2 * (chart x).1.2) +
        primary x * shear x := by
    filter_upwards [hshearAtChart', hleft, hprimary] with x hs hl hp
    change residual (chart x) = (chart x).2 * shearCoord (chart x) at hs
    dsimp only [residual, pulled, unit, shear] at hs ⊢
    rw [hl] at hs
    rw [hp]
    linarith
  exact ⟨{
    chart := chart
    chart' := chart'
    unit := unit
    shear := shear
    chart_contDiffAt := hchart
    chart_hasFDerivAt := hchart'
    chart_base := hchart₀
    unit_contDiffAt := hunit
    shear_contDiffAt := hshear
    unit_ne := hunit₀
    horizontal_eq := hhorizontal
    primary_eq := hprimary
    opposite_eq := hoppositeEq }, rfl⟩

/-- The compatibility wrapper used by callers that only need existence.
The stronger constructor above additionally records that its chart field is
definitionally the supplied straightened chart. -/
theorem horizontalNormalCrossingChartData_of_straightenedAxes_scaledDiagonal
    {primary opposite horizontal : E → ℝ} {x₀ : E}
    {chart : E → (((P × ℝ) × ℝ) × ℝ) × ℝ}
    {chart' : E ≃L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ}
    {inverse : ((((P × ℝ) × ℝ) × ℝ) × ℝ) → E}
    {scale : ℝ → ℝ} {c : ℝ}
    (hchart : ContDiffAt ℝ 8 chart x₀)
    (hchart' : HasFDerivAt chart
      (chart' : E →L[ℝ] (((P × ℝ) × ℝ) × ℝ) × ℝ) x₀)
    (hchart₀ : chart x₀ = 0)
    (hinverse : ContDiffAt ℝ 8 inverse 0)
    (hinverse₀ : inverse 0 = x₀)
    (hleft : ∀ᶠ x in nhds x₀, inverse (chart x) = x)
    (hopposite : ContDiffAt ℝ 8 opposite x₀)
    (hhorizontal : ∀ᶠ x in nhds x₀,
      horizontal x = (chart x).1.1.1.2)
    (hprimary : ∀ᶠ x in nhds x₀,
      primary x = (chart x).2)
    (hvalueV : ∀ᶠ pu : (P × ℝ) × ℝ in nhds 0,
      opposite (inverse ((pu, 0), 0)) = 0)
    (hvalueU : ∀ᶠ pv : (P × ℝ) × ℝ in nhds 0,
      opposite (inverse (((pv.1, 0), pv.2), 0)) = 0)
    (hlinear : fderiv ℝ
      (fun q : ((P × ℝ) × ℝ) × ℝ ↦
        opposite (inverse (q, 0))) 0 = 0)
    (hscale : ContDiffAt ℝ 2 scale 0)
    (hscale₀ : scale 0 ≠ 0)
    (hc : c ≠ 0)
    (hdiagonal : ∀ᶠ t in nhds (0 : ℝ),
      scale t * opposite
          (inverse (((((0 : P), 0), t), t), 0)) = c * t ^ 2) :
    Nonempty (HorizontalNormalCrossingChartData
      (P := P) primary opposite horizontal x₀) := by
  obtain ⟨data, _⟩ :=
    exists_horizontalNormalCrossingChartData_of_straightenedAxes_scaledDiagonal
      hchart hchart' hchart₀ hinverse hinverse₀ hleft hopposite
        hhorizontal hprimary hvalueV hvalueU hlinear hscale hscale₀ hc
        hdiagonal
  exact ⟨data⟩

end

end ProofProject
