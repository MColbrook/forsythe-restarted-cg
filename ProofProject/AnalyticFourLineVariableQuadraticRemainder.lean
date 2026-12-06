module

public import ProofProject.AnalyticFourLineConstantQuadraticRemainder
public import ProofProject.AnalyticImplicitFunction
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section


/-!
# Variable-coefficient four-line quadratic remainder rigidity

This file deforms the two real sheets of the frozen four-line quadratic to
the germ

`b^2 - (c+d)b + t(p,c,d,b) c d`.

All passive variables are scaled together.  At scale zero the coefficient
freezes to `t 0`, and the two explicit simple roots persist by the analytic
implicit-function theorem.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

set_option maxHeartbeats 4000000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- The variable-coefficient four-line quadratic germ. -/
def analyticFourLineVariableQuadratic
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (x : AnalyticFourLineHorizontalFaceBase P × ℝ) : ℝ :=
  x.2 ^ 2 - (x.1.1.2 + x.1.2) * x.2 +
    t x * x.1.1.2 * x.1.2

/-- The blow-up chart `(s,v,k) ↦ (s v, s k)`. -/
def analyticFourLineQuadraticBlowupMap
    (x : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ) :
    AnalyticFourLineHorizontalFaceBase P × ℝ :=
  (x.1.1 • x.1.2, x.1.1 * x.2)

/-- After removing the common factor `s^2`, the blown-up quadratic remains
analytic at `s=0`. -/
def analyticFourLineQuadraticBlowupResidual
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (x : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ) : ℝ :=
  x.2 ^ 2 - (x.1.2.1.2 + x.1.2.2) * x.2 +
    t (analyticFourLineQuadraticBlowupMap x) *
      x.1.2.1.2 * x.1.2.2

@[simp]
theorem analyticFourLineQuadraticBlowupMap_zero_scale
    (v : AnalyticFourLineHorizontalFaceBase P) (k : ℝ) :
    analyticFourLineQuadraticBlowupMap ((0, v), k) = 0 := by
  ext <;> simp [analyticFourLineQuadraticBlowupMap]

theorem analyticFourLineVariableQuadratic_blowup
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (s : ℝ) (v : AnalyticFourLineHorizontalFaceBase P) (k : ℝ) :
    analyticFourLineVariableQuadratic t (s • v, s * k) =
      s ^ 2 * analyticFourLineQuadraticBlowupResidual t ((s, v), k) := by
  simp only [analyticFourLineVariableQuadratic,
    analyticFourLineQuadraticBlowupResidual,
    analyticFourLineQuadraticBlowupMap]
  change
    (s * k) ^ 2 - (s * v.1.2 + s * v.2) * (s * k) +
        t (s • v, s * k) * (s * v.1.2) * (s * v.2) = _
  ring

theorem analyticAt_analyticFourLineQuadraticBlowupMap
    (x : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ) :
    AnalyticAt ℝ (analyticFourLineQuadraticBlowupMap (P := P)) x := by
  unfold analyticFourLineQuadraticBlowupMap
  have hs : AnalyticAt ℝ
      (fun y : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ ↦
        y.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hv : AnalyticAt ℝ
      (fun y : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ ↦
        y.1.2) x := analyticAt_snd.comp analyticAt_fst
  have hk : AnalyticAt ℝ
      (fun y : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ ↦
        y.2) x := analyticAt_snd
  exact (hs.smul hv).prod (hs.mul hk)

theorem analyticAt_analyticFourLineQuadraticBlowupResidual
    {t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ}
    {v : AnalyticFourLineHorizontalFaceBase P} {k : ℝ}
    (ht : AnalyticAt ℝ t 0) :
    AnalyticAt ℝ (analyticFourLineQuadraticBlowupResidual t) ((0, v), k) := by
  unfold analyticFourLineQuadraticBlowupResidual
  have hmap := analyticAt_analyticFourLineQuadraticBlowupMap
    (P := P) ((0, v), k)
  have hmap0 : analyticFourLineQuadraticBlowupMap ((0, v), k) = 0 := by simp
  have htcomp : AnalyticAt ℝ
      (t ∘ analyticFourLineQuadraticBlowupMap (P := P)) ((0, v), k) := by
    have hout : AnalyticAt ℝ t
        (analyticFourLineQuadraticBlowupMap ((0, v), k)) := by
      simpa only [hmap0] using ht
    exact hout.comp hmap
  change AnalyticAt ℝ
    (fun x ↦ x.2 ^ 2 - (x.1.2.1.2 + x.1.2.2) * x.2 +
      (t ∘ analyticFourLineQuadraticBlowupMap (P := P)) x *
        x.1.2.1.2 * x.1.2.2) ((0, v), k)
  have hbase : AnalyticAt ℝ
      (fun x : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ ↦
        x.1.2) ((0, v), k) := analyticAt_snd.comp analyticAt_fst
  have hc : AnalyticAt ℝ
      (fun x : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ ↦
        x.1.2.1.2) ((0, v), k) :=
    analyticAt_snd.comp (analyticAt_fst.comp hbase)
  have hd : AnalyticAt ℝ
      (fun x : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ ↦
        x.1.2.2) ((0, v), k) := analyticAt_snd.comp hbase
  have hk : AnalyticAt ℝ
      (fun x : (ℝ × AnalyticFourLineHorizontalFaceBase P) × ℝ ↦
        x.2) ((0, v), k) := analyticAt_snd
  exact ((hk.pow 2).sub ((hc.add hd).mul hk)).add
    ((htcomp.mul hc).mul hd)

/-- A direction on which the opposite monomial `c*d` vanishes and the
frozen monic quadratic has the two universal roots `0` and `1`. -/
def analyticFourLineQuadraticSimpleSheetDirection :
    AnalyticFourLineHorizontalFaceBase P :=
  ((0, 0), 1)

@[simp]
theorem analyticFourLineQuadraticBlowupResidual_simpleSheetDirection
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ) (k : ℝ) :
    analyticFourLineQuadraticBlowupResidual t
        ((0, analyticFourLineQuadraticSimpleSheetDirection (P := P)), k) =
      k ^ 2 - k := by
  simp [analyticFourLineQuadraticBlowupResidual,
    analyticFourLineQuadraticSimpleSheetDirection]

theorem analyticFourLineQuadraticBlowupResidual_partial_zero_isInvertible
    {t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ}
    (ht : AnalyticAt ℝ t 0) :
    (fderiv ℝ (analyticFourLineQuadraticBlowupResidual t)
        ((0, analyticFourLineQuadraticSimpleSheetDirection (P := P)), 0) ∘L
      ContinuousLinearMap.inr ℝ
        (ℝ × AnalyticFourLineHorizontalFaceBase P) ℝ).IsInvertible := by
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 0) ht
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  have hslice :
      (fun k : ℝ ↦ analyticFourLineQuadraticBlowupResidual t
        ((0, analyticFourLineQuadraticSimpleSheetDirection (P := P)), k)) =
      fun k : ℝ ↦ k ^ 2 - k := by
    funext k
    exact analyticFourLineQuadraticBlowupResidual_simpleSheetDirection t k
  rw [hslice]
  have hd : deriv (fun k : ℝ ↦ k ^ 2 - k) 0 = -1 := by
    have hi : DifferentiableAt ℝ (fun k : ℝ ↦ k) 0 := differentiableAt_id
    have hsq : DifferentiableAt ℝ (fun k : ℝ ↦ k * k) 0 := hi.mul hi
    rw [show (fun k : ℝ ↦ k ^ 2 - k) =
        fun k : ℝ ↦ k * k - k by funext k; ring]
    rw [deriv_fun_sub hsq hi, deriv_fun_mul hi hi]
    norm_num
  rw [hd]
  norm_num

theorem analyticFourLineQuadraticBlowupResidual_partial_one_isInvertible
    {t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ}
    (ht : AnalyticAt ℝ t 0) :
    (fderiv ℝ (analyticFourLineQuadraticBlowupResidual t)
        ((0, analyticFourLineQuadraticSimpleSheetDirection (P := P)), 1) ∘L
      ContinuousLinearMap.inr ℝ
        (ℝ × AnalyticFourLineHorizontalFaceBase P) ℝ).IsInvertible := by
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 1) ht
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  have hslice :
      (fun k : ℝ ↦ analyticFourLineQuadraticBlowupResidual t
        ((0, analyticFourLineQuadraticSimpleSheetDirection (P := P)), k)) =
      fun k : ℝ ↦ k ^ 2 - k := by
    funext k
    exact analyticFourLineQuadraticBlowupResidual_simpleSheetDirection t k
  rw [hslice]
  have hd : deriv (fun k : ℝ ↦ k ^ 2 - k) 1 = 1 := by
    have hi : DifferentiableAt ℝ (fun k : ℝ ↦ k) 1 := differentiableAt_id
    have hsq : DifferentiableAt ℝ (fun k : ℝ ↦ k * k) 1 := hi.mul hi
    rw [show (fun k : ℝ ↦ k ^ 2 - k) =
        fun k : ℝ ↦ k * k - k by funext k; ring]
    rw [deriv_fun_sub hsq hi, deriv_fun_mul hi hi]
    norm_num
  rw [hd]
  norm_num

/-- The implicit sheet which equals `0` at zero scale. -/
def analyticFourLineQuadraticBlowupRootZero
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    ℝ × AnalyticFourLineHorizontalFaceBase P → ℝ :=
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 0) ht
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (analyticFourLineQuadraticBlowupResidual_partial_zero_isInvertible ht)

/-- The implicit sheet which equals `1` at zero scale. -/
def analyticFourLineQuadraticBlowupRootOne
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    ℝ × AnalyticFourLineHorizontalFaceBase P → ℝ :=
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 1) ht
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (analyticFourLineQuadraticBlowupResidual_partial_one_isInvertible ht)

theorem analyticFourLineQuadraticBlowupRootZero_analyticAt
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    AnalyticAt ℝ (analyticFourLineQuadraticBlowupRootZero t ht)
      (0, analyticFourLineQuadraticSimpleSheetDirection) := by
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 0) ht
  simpa [analyticFourLineQuadraticBlowupRootZero, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (analyticFourLineQuadraticBlowupResidual_partial_zero_isInvertible ht)

theorem analyticFourLineQuadraticBlowupRootOne_analyticAt
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    AnalyticAt ℝ (analyticFourLineQuadraticBlowupRootOne t ht)
      (0, analyticFourLineQuadraticSimpleSheetDirection) := by
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 1) ht
  simpa [analyticFourLineQuadraticBlowupRootOne, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (analyticFourLineQuadraticBlowupResidual_partial_one_isInvertible ht)

theorem analyticFourLineQuadraticBlowupRootZero_tendsto
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    Tendsto (analyticFourLineQuadraticBlowupRootZero t ht)
      (nhds (0, analyticFourLineQuadraticSimpleSheetDirection)) (nhds 0) := by
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 0) ht
  simpa [analyticFourLineQuadraticBlowupRootZero, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (analyticFourLineQuadraticBlowupResidual_partial_zero_isInvertible ht)

theorem analyticFourLineQuadraticBlowupRootOne_tendsto
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    Tendsto (analyticFourLineQuadraticBlowupRootOne t ht)
      (nhds (0, analyticFourLineQuadraticSimpleSheetDirection)) (nhds 1) := by
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 1) ht
  simpa [analyticFourLineQuadraticBlowupRootOne, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (analyticFourLineQuadraticBlowupResidual_partial_one_isInvertible ht)

@[simp]
theorem analyticFourLineQuadraticBlowupRootZero_base
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    analyticFourLineQuadraticBlowupRootZero t ht
        (0, analyticFourLineQuadraticSimpleSheetDirection) = 0 := by
  exact eq_of_tendsto_nhds
    (analyticFourLineQuadraticBlowupRootZero_tendsto t ht)

@[simp]
theorem analyticFourLineQuadraticBlowupRootOne_base
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    analyticFourLineQuadraticBlowupRootOne t ht
        (0, analyticFourLineQuadraticSimpleSheetDirection) = 1 := by
  exact eq_of_tendsto_nhds
    (analyticFourLineQuadraticBlowupRootOne_tendsto t ht)

theorem analyticFourLineQuadraticBlowupRootZero_eventually_residual_zero
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    ∀ᶠ u in nhds (0, analyticFourLineQuadraticSimpleSheetDirection),
      analyticFourLineQuadraticBlowupResidual t
        (u, analyticFourLineQuadraticBlowupRootZero t ht u) = 0 := by
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 0) ht
  have heq :=
    hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      (analyticFourLineQuadraticBlowupResidual_partial_zero_isInvertible ht)
  have hbase : analyticFourLineQuadraticBlowupResidual t
      ((0, analyticFourLineQuadraticSimpleSheetDirection (P := P)), 0) = 0 := by
    simp
  rw [hbase] at heq
  simpa [analyticFourLineQuadraticBlowupRootZero, hf] using heq

theorem analyticFourLineQuadraticBlowupRootOne_eventually_residual_zero
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (ht : AnalyticAt ℝ t 0) :
    ∀ᶠ u in nhds (0, analyticFourLineQuadraticSimpleSheetDirection),
      analyticFourLineQuadraticBlowupResidual t
        (u, analyticFourLineQuadraticBlowupRootOne t ht u) = 0 := by
  let hf := analyticAt_analyticFourLineQuadraticBlowupResidual
    (P := P) (v := analyticFourLineQuadraticSimpleSheetDirection) (k := 1) ht
  have heq :=
    hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      (analyticFourLineQuadraticBlowupResidual_partial_one_isInvertible ht)
  have hbase : analyticFourLineQuadraticBlowupResidual t
      ((0, analyticFourLineQuadraticSimpleSheetDirection (P := P)), 1) = 0 := by
    simp
  rw [hbase] at heq
  simpa [analyticFourLineQuadraticBlowupRootOne, hf] using heq

/-- The variable coefficient does not create an extra affine remainder.
The two universal sheets are obtained by blowing up toward `c=0, d=1`;
their separation is `1` at zero scale. -/
theorem eventually_affine_remainder_coefficients_zero_of_variableQuadratic_zero
    (t : AnalyticFourLineHorizontalFaceBase P × ℝ → ℝ)
    (r0 r1 : AnalyticFourLineHorizontalFaceBase P → ℝ)
    (ht : AnalyticAt ℝ t 0)
    (hr0 : AnalyticAt ℝ r0 0) (hr1 : AnalyticAt ℝ r1 0)
    (hzero : ∀ᶠ x in nhds
        (0 : AnalyticFourLineHorizontalFaceBase P × ℝ),
      analyticFourLineVariableQuadratic t x = 0 →
        r0 x.1 + x.2 * r1 x.1 = 0) :
    r0 =ᶠ[nhds 0] 0 ∧ r1 =ᶠ[nhds 0] 0 := by
  let v0 : AnalyticFourLineHorizontalFaceBase P :=
    analyticFourLineQuadraticSimpleSheetDirection
  let k0 := analyticFourLineQuadraticBlowupRootZero t ht
  let k1 := analyticFourLineQuadraticBlowupRootOne t ht
  have hk0T : Tendsto k0 (nhds (0, v0)) (nhds 0) := by
    simpa only [v0, k0] using
      analyticFourLineQuadraticBlowupRootZero_tendsto t ht
  have hk1T : Tendsto k1 (nhds (0, v0)) (nhds 1) := by
    simpa only [v0, k1] using
      analyticFourLineQuadraticBlowupRootOne_tendsto t ht
  have hpair0T : Tendsto (fun u ↦ (u, k0 u))
      (nhds (0, v0)) (nhds ((0, v0), 0)) :=
    tendsto_id.prodMk_nhds hk0T
  have hpair1T : Tendsto (fun u ↦ (u, k1 u))
      (nhds (0, v0)) (nhds ((0, v0), 1)) :=
    tendsto_id.prodMk_nhds hk1T
  have hblow0T : Tendsto
      (fun u ↦ analyticFourLineQuadraticBlowupMap (P := P) (u, k0 u))
      (nhds (0, v0)) (nhds 0) := by
    have hmap := (analyticAt_analyticFourLineQuadraticBlowupMap
      (P := P) ((0, v0), 0)).continuousAt.tendsto.comp hpair0T
    have hmap0 : analyticFourLineQuadraticBlowupMap
        ((0, v0), (0 : ℝ)) = 0 := by simp
    change Tendsto
      (fun u ↦ analyticFourLineQuadraticBlowupMap (P := P) (u, k0 u))
      (nhds (0, v0))
      (nhds (analyticFourLineQuadraticBlowupMap ((0, v0), (0 : ℝ)))) at hmap
    rw [hmap0] at hmap
    exact hmap
  have hblow1T : Tendsto
      (fun u ↦ analyticFourLineQuadraticBlowupMap (P := P) (u, k1 u))
      (nhds (0, v0)) (nhds 0) := by
    have hmap := (analyticAt_analyticFourLineQuadraticBlowupMap
      (P := P) ((0, v0), 1)).continuousAt.tendsto.comp hpair1T
    have hmap0 : analyticFourLineQuadraticBlowupMap
        ((0, v0), (1 : ℝ)) = 0 := by simp
    change Tendsto
      (fun u ↦ analyticFourLineQuadraticBlowupMap (P := P) (u, k1 u))
      (nhds (0, v0))
      (nhds (analyticFourLineQuadraticBlowupMap ((0, v0), (1 : ℝ)))) at hmap
    rw [hmap0] at hmap
    exact hmap
  have hz0 := hblow0T.eventually hzero
  have hz1 := hblow1T.eventually hzero
  have hres0 : ∀ᶠ u in nhds (0, v0),
      analyticFourLineQuadraticBlowupResidual t (u, k0 u) = 0 := by
    simpa only [v0, k0] using
      analyticFourLineQuadraticBlowupRootZero_eventually_residual_zero t ht
  have hres1 : ∀ᶠ u in nhds (0, v0),
      analyticFourLineQuadraticBlowupResidual t (u, k1 u) = 0 := by
    simpa only [v0, k1] using
      analyticFourLineQuadraticBlowupRootOne_eventually_residual_zero t ht
  have hsep : ∀ᶠ u in nhds (0, v0), k1 u - k0 u ≠ 0 := by
    have hdiffT : Tendsto (fun u ↦ k1 u - k0 u)
        (nhds (0, v0)) (nhds (1 - 0)) := hk1T.sub hk0T
    have hone : (1 - 0 : ℝ) ≠ 0 := by norm_num
    simpa only [sub_zero] using
      hdiffT.eventually (eventually_ne_nhds hone)
  have hjoint : ∀ᶠ u in nhds ((0 : ℝ), v0), u.1 ≠ 0 →
      r0 (u.1 • u.2) = 0 ∧ r1 (u.1 • u.2) = 0 := by
    have hallEvent := ((((hz0.and hz1).and hres0).and hres1).and hsep)
    filter_upwards [hallEvent] with u hu
    rcases hu with ⟨⟨⟨⟨hu0, hu1⟩, hru0⟩, hru1⟩, hseparated⟩
    intro hs
    have hquad0 : analyticFourLineVariableQuadratic t
        (u.1 • u.2, u.1 * k0 u) = 0 := by
      rw [analyticFourLineVariableQuadratic_blowup, hru0, mul_zero]
    have hquad1 : analyticFourLineVariableQuadratic t
        (u.1 • u.2, u.1 * k1 u) = 0 := by
      rw [analyticFourLineVariableQuadratic_blowup, hru1, mul_zero]
    have heq0 : r0 (u.1 • u.2) +
        (u.1 * k0 u) * r1 (u.1 • u.2) = 0 := hu0 hquad0
    have heq1 : r0 (u.1 • u.2) +
        (u.1 * k1 u) * r1 (u.1 • u.2) = 0 := hu1 hquad1
    have hmul : (u.1 * (k1 u - k0 u)) * r1 (u.1 • u.2) = 0 := by
      linear_combination heq1 - heq0
    have hfactor : u.1 * (k1 u - k0 u) ≠ 0 := mul_ne_zero hs hseparated
    have hr1zero : r1 (u.1 • u.2) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hfactor
    have hr0zero : r0 (u.1 • u.2) = 0 := by
      rw [hr1zero, mul_zero, add_zero] at heq0
      exact heq0
    exact ⟨hr0zero, hr1zero⟩
  rcases mem_nhds_iff.mp hjoint with ⟨U, hUSub, hUOpen, hbaseU⟩
  have hnear : ∀ epsilon : ℝ, 0 < epsilon →
      ∃ u : AnalyticFourLineHorizontalFaceBase P,
        dist u 0 < epsilon ∧ r0 =ᶠ[nhds u] 0 ∧ r1 =ᶠ[nhds u] 0 := by
    intro epsilon hepsilon
    have hpairT : Tendsto (fun s : ℝ ↦ (s, v0))
        (nhds 0) (nhds (0, v0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hpairU : ∀ᶠ s in nhds (0 : ℝ), (s, v0) ∈ U :=
      hpairT.eventually (hUOpen.mem_nhds hbaseU)
    have hscaleT : Tendsto (fun s : ℝ ↦ s • v0)
        (nhds 0) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ s • v0) 0 := by fun_prop
      simpa using hc.tendsto
    have hclose : ∀ᶠ s in nhds (0 : ℝ),
        dist (s • v0) 0 < epsilon :=
      hscaleT.eventually (Metric.ball_mem_nhds 0 hepsilon)
    have hwithin : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 := inf_le_left
    have hall : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
        (s, v0) ∈ U ∧ dist (s • v0) 0 < epsilon ∧ 0 < s := by
      filter_upwards [hpairU.filter_mono hwithin,
        hclose.filter_mono hwithin, self_mem_nhdsWithin] with
        s hsU hsClose hsPos
      exact ⟨hsU, hsClose, hsPos⟩
    obtain ⟨s, hsU, hsClose, hsPos⟩ := hall.exists
    have hs : s ≠ 0 := ne_of_gt hsPos
    have hfixedPair : Tendsto (fun v : AnalyticFourLineHorizontalFaceBase P ↦
        (s, v)) (nhds v0) (nhds (s, v0)) := by
      exact tendsto_const_nhds.prodMk_nhds tendsto_id
    have hUNear : ∀ᶠ v in nhds v0, (s, v) ∈ U :=
      hfixedPair.eventually (hUOpen.mem_nhds hsU)
    have hcoeffScaled : ∀ᶠ v in nhds v0,
        r0 (s • v) = 0 ∧ r1 (s • v) = 0 := by
      filter_upwards [hUNear] with v hv
      have hinside := hUSub hv
      exact hinside hs
    let u := s • v0
    have hinvValue : s⁻¹ • u = v0 := by
      dsimp only [u]
      rw [smul_smul]
      simp [hs]
    have hinvT : Tendsto
        (fun w : AnalyticFourLineHorizontalFaceBase P ↦ s⁻¹ • w)
        (nhds u) (nhds v0) := by
      have hcontinuous : Continuous
          (fun w : AnalyticFourLineHorizontalFaceBase P ↦ s⁻¹ • w) :=
        continuous_const_smul s⁻¹
      have hc : Tendsto
          (fun w : AnalyticFourLineHorizontalFaceBase P ↦ s⁻¹ • w)
          (nhds u) (nhds (s⁻¹ • u)) :=
        hcontinuous.continuousAt
      simpa only [hinvValue] using hc
    have hpull := hinvT.eventually hcoeffScaled
    refine ⟨u, hsClose, ?_, ?_⟩
    · filter_upwards [hpull] with w hw
      have := hw.1
      simpa [smul_smul, hs] using this
    · filter_upwards [hpull] with w hw
      have := hw.2
      simpa [smul_smul, hs] using this
  constructor
  · apply AnalyticAt.eventuallyEq_zero_of_arbitrarily_close_local_zero hr0
    intro epsilon hepsilon
    obtain ⟨u, hu, h0, _h1⟩ := hnear epsilon hepsilon
    exact ⟨u, hu, h0⟩
  · apply AnalyticAt.eventuallyEq_zero_of_arbitrarily_close_local_zero hr1
    intro epsilon hepsilon
    obtain ⟨u, hu, _h0, h1⟩ := hnear epsilon hepsilon
    exact ⟨u, hu, h1⟩

end

end ProofProject
