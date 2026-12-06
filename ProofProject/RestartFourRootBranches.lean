module

public import Mathlib
public import Mathlib.Analysis.Analytic.Polynomial
public import ProofProject.AnalyticUniqueInverse
public import ProofProject.Definitions

@[expose] public section


/-!
# One-dimensional inverse charts for the restart-four root branches

Writing `R = P * Qbar`, the two degree-eight equations reduce exactly to

`q = t - C / R(t)` and `q = t + C / R(t)`.

Thus all sixteen root branches are selected inverse branches of two fixed
one-variable rational functions.  This removes the parameter from the root
finding problem before any interval certification.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

/-- The fixed cubic factor of `Q_q`. -/
def restartFourQbar : Polynomial ℝ :=
  ∏ i : Fin 3, (X - C (restartFourQFixedRoot i))

/-- The fixed degree-seven product occurring in both root equations. -/
def restartFourR : Polynomial ℝ := restartFourP * restartFourQbar

/-- Arithmetic form of `restartFourR.eval`, kept free of polynomial syntax so
the certified interval checker sees the reduced one-variable expression. -/
def restartFourRArithmetic (t : ℝ) : ℝ :=
  let p0 := t - (-3812196375334383 / 1000000000000000 : ℝ)
  let p1 := t - (-3408184613601878 / 10000000000000000 : ℝ)
  let p2 := t - (15054785540322202 / 10000000000000000 : ℝ)
  let p3 := t - (2190808973956946 / 1000000000000000 : ℝ)
  let q0 := t - (-23304189906225 / 10000000000000 : ℝ)
  let q1 := t - (6733921795528344 / 10000000000000000 : ℝ)
  let q2 := t - (4323444838404325 / 1000000000000000 : ℝ)
  p0 * p1 * p2 * p3 * q0 * q1 * q2

/-- Arithmetic form of the derivative of the seven-factor product. -/
def restartFourRDerivativeArithmetic (t : ℝ) : ℝ :=
  let p0 := t - (-3812196375334383 / 1000000000000000 : ℝ)
  let p1 := t - (-3408184613601878 / 10000000000000000 : ℝ)
  let p2 := t - (15054785540322202 / 10000000000000000 : ℝ)
  let p3 := t - (2190808973956946 / 1000000000000000 : ℝ)
  let q0 := t - (-23304189906225 / 10000000000000 : ℝ)
  let q1 := t - (6733921795528344 / 10000000000000000 : ℝ)
  let q2 := t - (4323444838404325 / 1000000000000000 : ℝ)
  p1 * p2 * p3 * q0 * q1 * q2 +
  p0 * p2 * p3 * q0 * q1 * q2 +
  p0 * p1 * p3 * q0 * q1 * q2 +
  p0 * p1 * p2 * q0 * q1 * q2 +
  p0 * p1 * p2 * p3 * q1 * q2 +
  p0 * p1 * p2 * p3 * q0 * q2 +
  p0 * p1 * p2 * p3 * q0 * q1

theorem restartFourR_eval_eq_arithmetic (t : ℝ) :
    restartFourR.eval t = restartFourRArithmetic t := by
  simp [restartFourR, restartFourP, restartFourQbar,
    restartFourRArithmetic, restartFourPRoot, restartFourQFixedRoot,
    Fin.prod_univ_succ] <;> ring

theorem restartFourR_derivative_eval_eq_arithmetic (t : ℝ) :
    restartFourR.derivative.eval t = restartFourRDerivativeArithmetic t := by
  simp [restartFourR, restartFourP, restartFourQbar,
    restartFourRDerivativeArithmetic, restartFourPRoot,
    restartFourQFixedRoot, Fin.prod_univ_succ] <;> ring

def restartFourMinusParameterMap (t : ℝ) : ℝ :=
  t - restartFourC / restartFourR.eval t

def restartFourPlusParameterMap (t : ℝ) : ℝ :=
  t + restartFourC / restartFourR.eval t

/-- Arithmetic form of the minus parameter map, used by the certified collar
checks after the polynomial reduction has been proved exactly. -/
def restartFourMinusParameterMapArithmetic (t : ℝ) : ℝ :=
  t - restartFourC / restartFourRArithmetic t

/-- Arithmetic form of the plus parameter map, used by the certified collar
checks after the polynomial reduction has been proved exactly. -/
def restartFourPlusParameterMapArithmetic (t : ℝ) : ℝ :=
  t + restartFourC / restartFourRArithmetic t

theorem restartFourMinusParameterMap_eq_arithmetic (t : ℝ) :
    restartFourMinusParameterMap t =
      restartFourMinusParameterMapArithmetic t := by
  simp only [restartFourMinusParameterMap,
    restartFourMinusParameterMapArithmetic, restartFourR_eval_eq_arithmetic]

theorem restartFourPlusParameterMap_eq_arithmetic (t : ℝ) :
    restartFourPlusParameterMap t =
      restartFourPlusParameterMapArithmetic t := by
  simp only [restartFourPlusParameterMap,
    restartFourPlusParameterMapArithmetic, restartFourR_eval_eq_arithmetic]

def restartFourMinusParameterDerivative (t : ℝ) : ℝ :=
  1 + restartFourC * restartFourR.derivative.eval t /
    restartFourR.eval t ^ 2

def restartFourPlusParameterDerivative (t : ℝ) : ℝ :=
  1 - restartFourC * restartFourR.derivative.eval t /
    restartFourR.eval t ^ 2

def restartFourMinusParameterDerivativeArithmetic (t : ℝ) : ℝ :=
  1 + restartFourC * restartFourRDerivativeArithmetic t /
    restartFourRArithmetic t ^ 2

def restartFourPlusParameterDerivativeArithmetic (t : ℝ) : ℝ :=
  1 - restartFourC * restartFourRDerivativeArithmetic t /
    restartFourRArithmetic t ^ 2

theorem restartFourMinusParameterDerivative_eq_arithmetic (t : ℝ) :
    restartFourMinusParameterDerivative t =
      restartFourMinusParameterDerivativeArithmetic t := by
  simp only [restartFourMinusParameterDerivative,
    restartFourMinusParameterDerivativeArithmetic,
    restartFourR_eval_eq_arithmetic,
    restartFourR_derivative_eval_eq_arithmetic]

theorem restartFourPlusParameterDerivative_eq_arithmetic (t : ℝ) :
    restartFourPlusParameterDerivative t =
      restartFourPlusParameterDerivativeArithmetic t := by
  simp only [restartFourPlusParameterDerivative,
    restartFourPlusParameterDerivativeArithmetic,
    restartFourR_eval_eq_arithmetic,
    restartFourR_derivative_eval_eq_arithmetic]

theorem restartFourQ_eq :
    restartFourQ q = (X - C q) * restartFourQbar := rfl

theorem restartFourFminus_eval_eq_R_mul_parameterDiff
    {q t : ℝ} (hR : restartFourR.eval t ≠ 0) :
    (restartFourFminus q).eval t =
      restartFourR.eval t * (restartFourMinusParameterMap t - q) := by
  have hF : (restartFourFminus q).eval t =
      restartFourR.eval t * (t - q) - restartFourC := by
    simp only [restartFourFminus, restartFourQ_eq, restartFourR,
      eval_sub, eval_mul, eval_C, eval_X]
    ring
  rw [hF]
  unfold restartFourMinusParameterMap
  field_simp [hR]
  ring

theorem restartFourFplus_eval_eq_R_mul_parameterDiff
    {q t : ℝ} (hR : restartFourR.eval t ≠ 0) :
    (restartFourFplus q).eval t =
      restartFourR.eval t * (restartFourPlusParameterMap t - q) := by
  have hF : (restartFourFplus q).eval t =
      restartFourR.eval t * (t - q) + restartFourC := by
    simp only [restartFourFplus, restartFourQ_eq, restartFourR,
      eval_add, eval_sub, eval_mul, eval_C, eval_X]
    ring
  rw [hF]
  unfold restartFourPlusParameterMap
  field_simp [hR]
  ring

theorem restartFourMinusParameterMap_hasDerivAt
    {t : ℝ} (hR : restartFourR.eval t ≠ 0) :
    HasDerivAt restartFourMinusParameterMap
      (restartFourMinusParameterDerivative t) t := by
  have hpoly := restartFourR.hasDerivAt t
  have hquot := (hasDerivAt_const t restartFourC).div hpoly hR
  have h := (hasDerivAt_id t).sub hquot
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold restartFourMinusParameterDerivative
    ring
  · filter_upwards [] with x
    rfl

theorem restartFourPlusParameterMap_hasDerivAt
    {t : ℝ} (hR : restartFourR.eval t ≠ 0) :
    HasDerivAt restartFourPlusParameterMap
      (restartFourPlusParameterDerivative t) t := by
  have hpoly := restartFourR.hasDerivAt t
  have hquot := (hasDerivAt_const t restartFourC).div hpoly hR
  have h := (hasDerivAt_id t).add hquot
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold restartFourPlusParameterDerivative
    ring
  · filter_upwards [] with x
    rfl

theorem restartFourMinusParameterMap_analyticAt
    {t : ℝ} (hR : restartFourR.eval t ≠ 0) :
    AnalyticAt ℝ restartFourMinusParameterMap t := by
  have hpoly : AnalyticAt ℝ (fun x ↦ restartFourR.eval x) t :=
    (AnalyticOnNhd.eval_polynomial restartFourR) t (by simp)
  change AnalyticAt ℝ
    (fun x ↦ x - restartFourC / restartFourR.eval x) t
  exact analyticAt_id.sub (analyticAt_const.div hpoly hR)

theorem restartFourPlusParameterMap_analyticAt
    {t : ℝ} (hR : restartFourR.eval t ≠ 0) :
    AnalyticAt ℝ restartFourPlusParameterMap t := by
  have hpoly : AnalyticAt ℝ (fun x ↦ restartFourR.eval x) t :=
    (AnalyticOnNhd.eval_polynomial restartFourR) t (by simp)
  change AnalyticAt ℝ
    (fun x ↦ x + restartFourC / restartFourR.eval x) t
  exact analyticAt_id.add (analyticAt_const.div hpoly hR)

/-! The rational collars below are the source checker's endpoint-safe
refinements over the specified Hopf parameter interval.  They were found by
external bisection, but every fact about them used below is checked in Lean. -/

def restartFourMinusRootLower : Fin 8 → ℝ :=
  ![-4093343349462829 / 1073741824000000,
    -312697324200309 / 134217728000000,
    -1989573272101353 / 1073741824000000,
    -182245351494021 / 536870912000000,
    45058325692297 / 67108864000000,
    1618150555071521 / 1073741824000000,
    2351815971925777 / 1073741824000000,
    297105496968041927 / 68719476736000000]

def restartFourMinusRootUpper : Fin 8 → ℝ :=
  ![-1023335837365707 / 268435456000000,
    -1250789296801233 / 536870912000000,
    -3979146544195697 / 2147483648000000,
    -1457962811952159 / 4294967296000000,
    72093321107677 / 107374182400000,
    404537638767881 / 268435456000000,
    940726388770311 / 429496729600000,
    37138187121005241 / 8589934592000000]

def restartFourPlusRootLower : Fin 8 → ℝ :=
  ![-130985152838617399 / 34359738368000000,
    -5005911073587099 / 2147483648000000,
    -3974657903163 / 2147483648000,
    -36740865558643 / 107374182400000,
    181291781819299 / 268435456000000,
    201854570613319 / 134217728000000,
    4705817969910359 / 2147483648000000,
    594208473991972513 / 137438953472000000]

def restartFourPlusRootUpper : Fin 8 → ℝ :=
  ![-52394061135446959 / 13743895347200000,
    -2502955536793543 / 1073741824000000,
    -248416118944189 / 134217728000000,
    -367408655586421 / 1073741824000000,
    145033425455441 / 214748364800000,
    322967312981311 / 214748364800000,
    117645449247759 / 53687091200000,
    475366779193578011 / 109951162777600000]

def restartFourMinusRootCollar (i : Fin 8) : Set ℝ :=
  Ioo (restartFourMinusRootLower i) (restartFourMinusRootUpper i)

def restartFourPlusRootCollar (i : Fin 8) : Set ℝ :=
  Ioo (restartFourPlusRootLower i) (restartFourPlusRootUpper i)

def restartFourMinusRootBranch (q : ℝ) (i : Fin 8) : ℝ :=
  uniqueInverseIn restartFourMinusParameterMap
    (restartFourMinusRootCollar i) q

def restartFourPlusRootBranch (q : ℝ) (i : Fin 8) : ℝ :=
  uniqueInverseIn restartFourPlusParameterMap
    (restartFourPlusRootCollar i) q

end

end ProofProject
