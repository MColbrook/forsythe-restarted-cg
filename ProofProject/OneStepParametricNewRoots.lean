module

public import ProofProject.AnalyticImplicitFunction
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section


/-!
# Parametric scaled branches for the two new elevation roots

The fixed-polynomial new-root construction proves the scales at one
value of `q`. Kernel and Hopf persistence require the pole-free scaled
displacements to vary analytically in `(q, epsilon)`. This file supplies the
joint implicit-function theorem for arbitrary analytic homogenized phase
evaluations.

The homogenized inputs represent
`epsilon^r P_q(epsilon⁻¹+z)` and
`epsilon^r Q_q(epsilon⁻¹+z)`. Their exact identification with a concrete
polynomial family is a separate, algebraic obligation.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Pole-free left new-root equation with parameter `(q, epsilon)` and
implicit scaled displacement `y`. -/
def oneStepParametricLeftNewRootResidual
    (r : ℕ) (homP homQ : (ℝ × ℝ) × ℝ → ℝ) (C0 sheet : ℝ)
    (qey : (ℝ × ℝ) × ℝ) : ℝ :=
  let q := qey.1.1
  let epsilon := qey.1.2
  let y := qey.2
  let delta := epsilon ^ (2 * r - 2) * y
  y * (delta - 1) * homP ((q, epsilon), delta) *
      homQ ((q, epsilon), delta) - sheet * (1 + epsilon) * C0

/-- Pole-free right new-root equation. -/
def oneStepParametricRightNewRootResidual
    (r : ℕ) (homP homQ : (ℝ × ℝ) × ℝ → ℝ) (C0 sheet : ℝ)
    (qey : (ℝ × ℝ) × ℝ) : ℝ :=
  let q := qey.1.1
  let epsilon := qey.1.2
  let y := qey.2
  let delta := epsilon ^ (2 * r - 2) * y
  y * (1 + delta) * homP ((q, epsilon), 1 + delta) *
      homQ ((q, epsilon), 1 + delta) - sheet * (1 + epsilon) * C0

theorem oneStepParametricLeftNewRootResidual_zero
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q y : ℝ)
    (hP0 : homP ((q, 0), 0) = 1)
    (hQ0 : homQ ((q, 0), 0) = 1) :
    oneStepParametricLeftNewRootResidual r homP homQ C0 sheet
        ((q, 0), y) =
      -y - sheet * C0 := by
  have hexp : 2 * r - 2 ≠ 0 := by omega
  simp [oneStepParametricLeftNewRootResidual, hexp, hP0, hQ0]

theorem oneStepParametricRightNewRootResidual_zero
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q y : ℝ)
    (hP1 : homP ((q, 0), 1) = 1)
    (hQ1 : homQ ((q, 0), 1) = 1) :
    oneStepParametricRightNewRootResidual r homP homQ C0 sheet
        ((q, 0), y) =
      y - sheet * C0 := by
  have hexp : 2 * r - 2 ≠ 0 := by omega
  simp [oneStepParametricRightNewRootResidual, hexp, hP1, hQ1]

theorem oneStepParametricLeftNewRootResidual_analyticAt
    {r : ℕ} (hr : 2 ≤ r) {homP homQ : (ℝ × ℝ) × ℝ → ℝ}
    {C0 sheet q y : ℝ}
    (hP : AnalyticAt ℝ homP ((q, 0), 0))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 0)) :
    AnalyticAt ℝ
      (oneStepParametricLeftNewRootResidual r homP homQ C0 sheet)
      ((q, 0), y) := by
  let base : (ℝ × ℝ) × ℝ := ((q, 0), y)
  have hparameter : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦ qey.1) base := analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦ qey.1.1) base :=
    analyticAt_fst.comp hparameter
  have hepsilon : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦ qey.1.2) base :=
    analyticAt_snd.comp hparameter
  have hy : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦ qey.2) base := analyticAt_snd
  have hdelta : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦
        qey.1.2 ^ (2 * r - 2) * qey.2) base :=
    (hepsilon.pow _).mul hy
  have hhomArg : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦
        ((qey.1.1, qey.1.2), qey.1.2 ^ (2 * r - 2) * qey.2))
      base :=
    (hq.prod hepsilon).prod hdelta
  have hhomArgBase :
      (((q, 0), (0 : ℝ) ^ (2 * r - 2) * y) : (ℝ × ℝ) × ℝ) =
        ((q, 0), 0) := by
    have hexp : 2 * r - 2 ≠ 0 := by omega
    simp [hexp]
  have hP' : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦
        homP ((qey.1.1, qey.1.2),
          qey.1.2 ^ (2 * r - 2) * qey.2)) base := by
    change AnalyticAt ℝ
      (homP ∘ fun qey : (ℝ × ℝ) × ℝ ↦
        ((qey.1.1, qey.1.2), qey.1.2 ^ (2 * r - 2) * qey.2)) base
    exact hP.comp_of_eq hhomArg hhomArgBase
  have hQ' : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦
        homQ ((qey.1.1, qey.1.2),
          qey.1.2 ^ (2 * r - 2) * qey.2)) base := by
    change AnalyticAt ℝ
      (homQ ∘ fun qey : (ℝ × ℝ) × ℝ ↦
        ((qey.1.1, qey.1.2), qey.1.2 ^ (2 * r - 2) * qey.2)) base
    exact hQ.comp_of_eq hhomArg hhomArgBase
  unfold oneStepParametricLeftNewRootResidual
  exact (((hy.mul (hdelta.sub analyticAt_const)).mul hP').mul hQ').sub
    ((analyticAt_const.mul (analyticAt_const.add hepsilon)).mul
      analyticAt_const)

theorem oneStepParametricRightNewRootResidual_analyticAt
    {r : ℕ} (hr : 2 ≤ r) {homP homQ : (ℝ × ℝ) × ℝ → ℝ}
    {C0 sheet q y : ℝ}
    (hP : AnalyticAt ℝ homP ((q, 0), 1))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 1)) :
    AnalyticAt ℝ
      (oneStepParametricRightNewRootResidual r homP homQ C0 sheet)
      ((q, 0), y) := by
  let base : (ℝ × ℝ) × ℝ := ((q, 0), y)
  have hparameter : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦ qey.1) base := analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦ qey.1.1) base :=
    analyticAt_fst.comp hparameter
  have hepsilon : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦ qey.1.2) base :=
    analyticAt_snd.comp hparameter
  have hy : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦ qey.2) base := analyticAt_snd
  have hdelta : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦
        qey.1.2 ^ (2 * r - 2) * qey.2) base :=
    (hepsilon.pow _).mul hy
  have hhomArg : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦
        ((qey.1.1, qey.1.2),
          1 + qey.1.2 ^ (2 * r - 2) * qey.2)) base :=
    (hq.prod hepsilon).prod (analyticAt_const.add hdelta)
  have hhomArgBase :
      (((q, 0), 1 + (0 : ℝ) ^ (2 * r - 2) * y) :
          (ℝ × ℝ) × ℝ) = ((q, 0), 1) := by
    have hexp : 2 * r - 2 ≠ 0 := by omega
    simp [hexp]
  have hP' : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦
        homP ((qey.1.1, qey.1.2),
          1 + qey.1.2 ^ (2 * r - 2) * qey.2)) base := by
    change AnalyticAt ℝ
      (homP ∘ fun qey : (ℝ × ℝ) × ℝ ↦
        ((qey.1.1, qey.1.2),
          1 + qey.1.2 ^ (2 * r - 2) * qey.2)) base
    exact hP.comp_of_eq hhomArg hhomArgBase
  have hQ' : AnalyticAt ℝ
      (fun qey : (ℝ × ℝ) × ℝ ↦
        homQ ((qey.1.1, qey.1.2),
          1 + qey.1.2 ^ (2 * r - 2) * qey.2)) base := by
    change AnalyticAt ℝ
      (homQ ∘ fun qey : (ℝ × ℝ) × ℝ ↦
        ((qey.1.1, qey.1.2),
          1 + qey.1.2 ^ (2 * r - 2) * qey.2)) base
    exact hQ.comp_of_eq hhomArg hhomArgBase
  unfold oneStepParametricRightNewRootResidual
  exact (((hy.mul (analyticAt_const.add hdelta)).mul hP').mul hQ').sub
    ((analyticAt_const.mul (analyticAt_const.add hepsilon)).mul
      analyticAt_const)

theorem oneStepParametricLeftNewRootResidual_partial_isInvertible
    {r : ℕ} (hr : 2 ≤ r) {homP homQ : (ℝ × ℝ) × ℝ → ℝ}
    {C0 sheet q : ℝ}
    (hP : AnalyticAt ℝ homP ((q, 0), 0))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 0))
    (hP0 : homP ((q, 0), 0) = 1)
    (hQ0 : homQ ((q, 0), 0) = 1) :
    (fderiv ℝ
        (oneStepParametricLeftNewRootResidual r homP homQ C0 sheet)
        ((q, 0), -sheet * C0) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  let hf := oneStepParametricLeftNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := -sheet * C0) hr hP hQ
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  have hslice :
      (fun y ↦ oneStepParametricLeftNewRootResidual
        r homP homQ C0 sheet ((q, 0), y)) =
        fun y ↦ -y - sheet * C0 := by
    funext y
    exact oneStepParametricLeftNewRootResidual_zero
      hr homP homQ C0 sheet q y hP0 hQ0
  rw [hslice]
  have hd : HasDerivAt (fun y : ℝ ↦ -y - sheet * C0) (-1)
      (-sheet * C0) := by
    change HasDerivAt (fun y : ℝ ↦ (-id) y - sheet * C0) (-1)
      (-sheet * C0)
    exact (hasDerivAt_id (-sheet * C0)).neg.sub_const (sheet * C0)
  rw [hd.deriv]
  norm_num

theorem oneStepParametricRightNewRootResidual_partial_isInvertible
    {r : ℕ} (hr : 2 ≤ r) {homP homQ : (ℝ × ℝ) × ℝ → ℝ}
    {C0 sheet q : ℝ}
    (hP : AnalyticAt ℝ homP ((q, 0), 1))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 1))
    (hP1 : homP ((q, 0), 1) = 1)
    (hQ1 : homQ ((q, 0), 1) = 1) :
    (fderiv ℝ
        (oneStepParametricRightNewRootResidual r homP homQ C0 sheet)
        ((q, 0), sheet * C0) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  let hf := oneStepParametricRightNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := sheet * C0) hr hP hQ
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  have hslice :
      (fun y ↦ oneStepParametricRightNewRootResidual
        r homP homQ C0 sheet ((q, 0), y)) =
        fun y ↦ y - sheet * C0 := by
    funext y
    exact oneStepParametricRightNewRootResidual_zero
      hr homP homQ C0 sheet q y hP1 hQ1
  rw [hslice]
  have hd : HasDerivAt (fun y : ℝ ↦ y - sheet * C0) 1
      (sheet * C0) := by
    change HasDerivAt (fun y : ℝ ↦ id y - sheet * C0) 1
      (sheet * C0)
    exact (hasDerivAt_id (sheet * C0)).sub_const (sheet * C0)
  rw [hd.deriv]
  norm_num

/-- Joint analytic scaled displacement of the new root next to `R`. -/
def oneStepParametricLeftNewRootDisplacement
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 0))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 0))
    (hP0 : homP ((q, 0), 0) = 1)
    (hQ0 : homQ ((q, 0), 0) = 1) : ℝ × ℝ → ℝ :=
  let hf := oneStepParametricLeftNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := -sheet * C0) hr hP hQ
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (oneStepParametricLeftNewRootResidual_partial_isInvertible
      (C0 := C0) (sheet := sheet) hr hP hQ hP0 hQ0)

/-- Joint analytic scaled displacement of the new root next to `R+1`. -/
def oneStepParametricRightNewRootDisplacement
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 1))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 1))
    (hP1 : homP ((q, 0), 1) = 1)
    (hQ1 : homQ ((q, 0), 1) = 1) : ℝ × ℝ → ℝ :=
  let hf := oneStepParametricRightNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := sheet * C0) hr hP hQ
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (oneStepParametricRightNewRootResidual_partial_isInvertible
      (C0 := C0) (sheet := sheet) hr hP hQ hP1 hQ1)

theorem oneStepParametricLeftNewRootDisplacement_analyticAt
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 0))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 0))
    (hP0 : homP ((q, 0), 0) = 1)
    (hQ0 : homQ ((q, 0), 0) = 1) :
    AnalyticAt ℝ
      (oneStepParametricLeftNewRootDisplacement
        hr homP homQ C0 sheet q hP hQ hP0 hQ0) (q, 0) := by
  let hf := oneStepParametricLeftNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := -sheet * C0) hr hP hQ
  simpa [oneStepParametricLeftNewRootDisplacement, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (oneStepParametricLeftNewRootResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hr hP hQ hP0 hQ0)

theorem oneStepParametricRightNewRootDisplacement_analyticAt
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 1))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 1))
    (hP1 : homP ((q, 0), 1) = 1)
    (hQ1 : homQ ((q, 0), 1) = 1) :
    AnalyticAt ℝ
      (oneStepParametricRightNewRootDisplacement
        hr homP homQ C0 sheet q hP hQ hP1 hQ1) (q, 0) := by
  let hf := oneStepParametricRightNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := sheet * C0) hr hP hQ
  simpa [oneStepParametricRightNewRootDisplacement, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (oneStepParametricRightNewRootResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hr hP hQ hP1 hQ1)

theorem oneStepParametricLeftNewRootDisplacement_tendsto
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 0))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 0))
    (hP0 : homP ((q, 0), 0) = 1)
    (hQ0 : homQ ((q, 0), 0) = 1) :
    Tendsto
      (oneStepParametricLeftNewRootDisplacement
        hr homP homQ C0 sheet q hP hQ hP0 hQ0)
      (nhds (q, 0)) (nhds (-sheet * C0)) := by
  let hf := oneStepParametricLeftNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := -sheet * C0) hr hP hQ
  simpa [oneStepParametricLeftNewRootDisplacement, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (oneStepParametricLeftNewRootResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hr hP hQ hP0 hQ0)

theorem oneStepParametricRightNewRootDisplacement_tendsto
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 1))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 1))
    (hP1 : homP ((q, 0), 1) = 1)
    (hQ1 : homQ ((q, 0), 1) = 1) :
    Tendsto
      (oneStepParametricRightNewRootDisplacement
        hr homP homQ C0 sheet q hP hQ hP1 hQ1)
      (nhds (q, 0)) (nhds (sheet * C0)) := by
  let hf := oneStepParametricRightNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := sheet * C0) hr hP hQ
  simpa [oneStepParametricRightNewRootDisplacement, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (oneStepParametricRightNewRootResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hr hP hQ hP1 hQ1)

@[simp]
theorem oneStepParametricLeftNewRootDisplacement_base
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 0))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 0))
    (hP0 : homP ((q, 0), 0) = 1)
    (hQ0 : homQ ((q, 0), 0) = 1) :
    oneStepParametricLeftNewRootDisplacement
      hr homP homQ C0 sheet q hP hQ hP0 hQ0 (q, 0) =
      -sheet * C0 := by
  exact eq_of_tendsto_nhds
    (oneStepParametricLeftNewRootDisplacement_tendsto
      hr homP homQ C0 sheet q hP hQ hP0 hQ0)

@[simp]
theorem oneStepParametricRightNewRootDisplacement_base
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 1))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 1))
    (hP1 : homP ((q, 0), 1) = 1)
    (hQ1 : homQ ((q, 0), 1) = 1) :
    oneStepParametricRightNewRootDisplacement
      hr homP homQ C0 sheet q hP hQ hP1 hQ1 (q, 0) =
      sheet * C0 := by
  exact eq_of_tendsto_nhds
    (oneStepParametricRightNewRootDisplacement_tendsto
      hr homP homQ C0 sheet q hP hQ hP1 hQ1)

theorem oneStepParametricLeftNewRootDisplacement_eventually_eq_zero
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 0))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 0))
    (hP0 : homP ((q, 0), 0) = 1)
    (hQ0 : homQ ((q, 0), 0) = 1) :
    ∀ᶠ qe in nhds (q, 0),
      oneStepParametricLeftNewRootResidual r homP homQ C0 sheet
        (qe, oneStepParametricLeftNewRootDisplacement
          hr homP homQ C0 sheet q hP hQ hP0 hQ0 qe) = 0 := by
  let hf := oneStepParametricLeftNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := -sheet * C0) hr hP hQ
  have heq :=
    hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      (oneStepParametricLeftNewRootResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hr hP hQ hP0 hQ0)
  have hbase : oneStepParametricLeftNewRootResidual
      r homP homQ C0 sheet ((q, 0), -sheet * C0) = 0 := by
    rw [oneStepParametricLeftNewRootResidual_zero
      hr homP homQ C0 sheet q (-sheet * C0) hP0 hQ0]
    ring
  rw [hbase] at heq
  simpa [oneStepParametricLeftNewRootDisplacement, hf] using heq

theorem oneStepParametricRightNewRootDisplacement_eventually_eq_zero
    {r : ℕ} (hr : 2 ≤ r) (homP homQ : (ℝ × ℝ) × ℝ → ℝ)
    (C0 sheet q : ℝ)
    (hP : AnalyticAt ℝ homP ((q, 0), 1))
    (hQ : AnalyticAt ℝ homQ ((q, 0), 1))
    (hP1 : homP ((q, 0), 1) = 1)
    (hQ1 : homQ ((q, 0), 1) = 1) :
    ∀ᶠ qe in nhds (q, 0),
      oneStepParametricRightNewRootResidual r homP homQ C0 sheet
        (qe, oneStepParametricRightNewRootDisplacement
          hr homP homQ C0 sheet q hP hQ hP1 hQ1 qe) = 0 := by
  let hf := oneStepParametricRightNewRootResidual_analyticAt
    (C0 := C0) (sheet := sheet) (y := sheet * C0) hr hP hQ
  have heq :=
    hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      (oneStepParametricRightNewRootResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hr hP hQ hP1 hQ1)
  have hbase : oneStepParametricRightNewRootResidual
      r homP homQ C0 sheet ((q, 0), sheet * C0) = 0 := by
    rw [oneStepParametricRightNewRootResidual_zero
      hr homP homQ C0 sheet q (sheet * C0) hP1 hQ1]
    ring
  rw [hbase] at heq
  simpa [oneStepParametricRightNewRootDisplacement, hf] using heq

end

end ProofProject
