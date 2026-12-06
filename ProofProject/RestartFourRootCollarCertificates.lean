module

public import ProofProject.CheckedMultivariateBound
public import ProofProject.RestartFourInverseCollarLogic
set_option leancert.trust "kernel"


private theorem collar_strict_positive {lo hi : ℝ} {f : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc lo hi, (1 / 100000000000000000000 : ℝ) ≤ f t) :
    ∀ t ∈ Set.Icc lo hi, 0 < f t := by
  intro t ht
  exact (by norm_num : (0 : ℝ) < 1 / 100000000000000000000).trans_le (h t ht)

private theorem collar_strict_negative {lo hi : ℝ} {f : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc lo hi, f t ≤ -(1 / 100000000000000000000 : ℝ)) :
    ∀ t ∈ Set.Icc lo hi, f t < 0 := by
  intro t ht
  exact (h t ht).trans_lt (by norm_num)

/-- The quantitative signs are established with a rational margin. -/
local macro "certify_rational_root_collar" : tactic =>
  `(tactic| (
    try simp only [forall_and]
    repeat' apply And.intro
    all_goals first
      | (norm_num; done)
      | (first | apply collar_strict_positive | apply collar_strict_negative
         checked_multivariate_bound)))

@[expose] public section


/-!
# Kernel-checked collars for the restart-four roots

The parameter has already been eliminated algebraically in
`RestartFourRootBranches`.  Each retained certificate below is therefore a
one-dimensional check on the smallest rational collar needed for one inverse
branch.  LeanCert checks the endpoint bracket, the sign of the fixed
denominator, and the derivative sign.  The ordinary Lean argument then turns
those facts into a monotone inverse collar.
-/

namespace ProofProject

noncomputable section

open Set

private def restartFourQLower : ℝ :=
  -1851888497035 / 1000000000000

private def restartFourQUpper : ℝ :=
  -1851888497033 / 1000000000000

private theorem restartFourMinusIncreasing_of_R_neg
    {lo hi : ℝ}
    (h : lo < hi ∧
      restartFourMinusParameterMap lo < restartFourQLower ∧
      restartFourQUpper < restartFourMinusParameterMap hi ∧
      (∀ t ∈ Icc lo hi, restartFourRArithmetic t < 0 ∧
        0 < restartFourMinusParameterDerivative t)) :
    IncreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      lo hi restartFourQLower restartFourQUpper := by
  refine
    { lo_lt_hi := h.1
      map_lo_lt := h.2.1
      map_hi_gt := h.2.2.1
      hasDerivAt := ?_
      deriv_pos := fun t ht ↦ h.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourMinusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (h.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne) }
  intro t ht
  apply restartFourMinusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (h.2.2.2 t ht).1.ne

private theorem restartFourMinusIncreasing_of_R_pos
    {lo hi : ℝ}
    (h : lo < hi ∧
      restartFourMinusParameterMap lo < restartFourQLower ∧
      restartFourQUpper < restartFourMinusParameterMap hi ∧
      (∀ t ∈ Icc lo hi, 0 < restartFourRArithmetic t ∧
        0 < restartFourMinusParameterDerivative t)) :
    IncreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      lo hi restartFourQLower restartFourQUpper := by
  refine
    { lo_lt_hi := h.1
      map_lo_lt := h.2.1
      map_hi_gt := h.2.2.1
      hasDerivAt := ?_
      deriv_pos := fun t ht ↦ h.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourMinusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (h.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne') }
  intro t ht
  apply restartFourMinusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (h.2.2.2 t ht).1.ne'

private theorem restartFourMinusDecreasing_of_R_neg
    {lo hi : ℝ}
    (h : lo < hi ∧
      restartFourQUpper < restartFourMinusParameterMap lo ∧
      restartFourMinusParameterMap hi < restartFourQLower ∧
      (∀ t ∈ Icc lo hi, restartFourRArithmetic t < 0 ∧
        restartFourMinusParameterDerivative t < 0)) :
    DecreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      lo hi restartFourQLower restartFourQUpper := by
  refine
    { lo_lt_hi := h.1
      map_lo_gt := h.2.1
      map_hi_lt := h.2.2.1
      hasDerivAt := ?_
      deriv_neg := fun t ht ↦ h.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourMinusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (h.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne) }
  intro t ht
  apply restartFourMinusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (h.2.2.2 t ht).1.ne

private theorem restartFourMinusDecreasing_of_R_pos
    {lo hi : ℝ}
    (h : lo < hi ∧
      restartFourQUpper < restartFourMinusParameterMap lo ∧
      restartFourMinusParameterMap hi < restartFourQLower ∧
      (∀ t ∈ Icc lo hi, 0 < restartFourRArithmetic t ∧
        restartFourMinusParameterDerivative t < 0)) :
    DecreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      lo hi restartFourQLower restartFourQUpper := by
  refine
    { lo_lt_hi := h.1
      map_lo_gt := h.2.1
      map_hi_lt := h.2.2.1
      hasDerivAt := ?_
      deriv_neg := fun t ht ↦ h.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourMinusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (h.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne') }
  intro t ht
  apply restartFourMinusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (h.2.2.2 t ht).1.ne'

private theorem restartFourPlusIncreasing_of_R_neg
    {lo hi : ℝ}
    (h : lo < hi ∧
      restartFourPlusParameterMap lo < restartFourQLower ∧
      restartFourQUpper < restartFourPlusParameterMap hi ∧
      (∀ t ∈ Icc lo hi, restartFourRArithmetic t < 0 ∧
        0 < restartFourPlusParameterDerivative t)) :
    IncreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      lo hi restartFourQLower restartFourQUpper := by
  refine
    { lo_lt_hi := h.1
      map_lo_lt := h.2.1
      map_hi_gt := h.2.2.1
      hasDerivAt := ?_
      deriv_pos := fun t ht ↦ h.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourPlusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (h.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne) }
  intro t ht
  apply restartFourPlusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (h.2.2.2 t ht).1.ne

private theorem restartFourPlusIncreasing_of_R_pos
    {lo hi : ℝ}
    (h : lo < hi ∧
      restartFourPlusParameterMap lo < restartFourQLower ∧
      restartFourQUpper < restartFourPlusParameterMap hi ∧
      (∀ t ∈ Icc lo hi, 0 < restartFourRArithmetic t ∧
        0 < restartFourPlusParameterDerivative t)) :
    IncreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      lo hi restartFourQLower restartFourQUpper := by
  refine
    { lo_lt_hi := h.1
      map_lo_lt := h.2.1
      map_hi_gt := h.2.2.1
      hasDerivAt := ?_
      deriv_pos := fun t ht ↦ h.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourPlusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (h.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne') }
  intro t ht
  apply restartFourPlusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (h.2.2.2 t ht).1.ne'

private theorem restartFourPlusDecreasing_of_R_neg
    {lo hi : ℝ}
    (h : lo < hi ∧
      restartFourQUpper < restartFourPlusParameterMap lo ∧
      restartFourPlusParameterMap hi < restartFourQLower ∧
      (∀ t ∈ Icc lo hi, restartFourRArithmetic t < 0 ∧
        restartFourPlusParameterDerivative t < 0)) :
    DecreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      lo hi restartFourQLower restartFourQUpper := by
  refine
    { lo_lt_hi := h.1
      map_lo_gt := h.2.1
      map_hi_lt := h.2.2.1
      hasDerivAt := ?_
      deriv_neg := fun t ht ↦ h.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourPlusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (h.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne) }
  intro t ht
  apply restartFourPlusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (h.2.2.2 t ht).1.ne

private theorem restartFourPlusDecreasing_of_R_pos
    {lo hi : ℝ}
    (h : lo < hi ∧
      restartFourQUpper < restartFourPlusParameterMap lo ∧
      restartFourPlusParameterMap hi < restartFourQLower ∧
      (∀ t ∈ Icc lo hi, 0 < restartFourRArithmetic t ∧
        restartFourPlusParameterDerivative t < 0)) :
    DecreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      lo hi restartFourQLower restartFourQUpper := by
  refine
    { lo_lt_hi := h.1
      map_lo_gt := h.2.1
      map_hi_lt := h.2.2.1
      hasDerivAt := ?_
      deriv_neg := fun t ht ↦ h.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourPlusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (h.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne') }
  intro t ht
  apply restartFourPlusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (h.2.2.2 t ht).1.ne'

local macro "reduce_restart_four_minus_collar" : tactic =>
  `(tactic|
    simp only [restartFourMinusParameterMap_eq_arithmetic,
      restartFourMinusParameterDerivative_eq_arithmetic,
      restartFourMinusParameterMapArithmetic,
      restartFourMinusParameterDerivativeArithmetic,
      restartFourRArithmetic, restartFourRDerivativeArithmetic,
      restartFourC, restartFourQLower, restartFourQUpper])

local macro "reduce_restart_four_plus_collar" : tactic =>
  `(tactic|
    simp only [restartFourPlusParameterMap_eq_arithmetic,
      restartFourPlusParameterDerivative_eq_arithmetic,
      restartFourPlusParameterMapArithmetic,
      restartFourPlusParameterDerivativeArithmetic,
      restartFourRArithmetic, restartFourRDerivativeArithmetic,
      restartFourC, restartFourQLower, restartFourQUpper])

private theorem restartFourMinusCollarData_zero :
    IncreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      (restartFourMinusRootLower 0) (restartFourMinusRootUpper 0)
      restartFourQLower restartFourQUpper := by
  have hnum :
      restartFourMinusRootLower 0 < restartFourMinusRootUpper 0 ∧
      restartFourMinusParameterMap (restartFourMinusRootLower 0) <
        restartFourQLower ∧
      restartFourQUpper <
        restartFourMinusParameterMap (restartFourMinusRootUpper 0) ∧
      (∀ t ∈ Icc (restartFourMinusRootLower 0)
          (restartFourMinusRootUpper 0),
        restartFourRArithmetic t < 0 ∧
        0 < restartFourMinusParameterDerivative t) := by
    simp only [restartFourMinusParameterMap_eq_arithmetic,
      restartFourMinusParameterDerivative_eq_arithmetic,
      restartFourMinusRootLower, restartFourMinusRootUpper,
      restartFourMinusParameterMapArithmetic,
      restartFourMinusParameterDerivativeArithmetic,
      restartFourRArithmetic, restartFourRDerivativeArithmetic,
      restartFourC, restartFourQLower, restartFourQUpper,
      Matrix.cons_val_zero]
    certify_rational_root_collar
  refine
    { lo_lt_hi := hnum.1
      map_lo_lt := hnum.2.1
      map_hi_gt := hnum.2.2.1
      hasDerivAt := ?_
      deriv_pos := fun t ht ↦ hnum.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourMinusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (hnum.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne) }
  intro t ht
  apply restartFourMinusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (hnum.2.2.2 t ht).1.ne

private theorem restartFourMinusCollarData_one :
    DecreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      (restartFourMinusRootLower 1) (restartFourMinusRootUpper 1)
      restartFourQLower restartFourQUpper := by
  have hnum :
      restartFourMinusRootLower 1 < restartFourMinusRootUpper 1 ∧
      restartFourQUpper <
        restartFourMinusParameterMap (restartFourMinusRootLower 1) ∧
      restartFourMinusParameterMap (restartFourMinusRootUpper 1) <
        restartFourQLower ∧
      (∀ t ∈ Icc (restartFourMinusRootLower 1)
          (restartFourMinusRootUpper 1),
        restartFourRArithmetic t < 0 ∧
        restartFourMinusParameterDerivative t < 0) := by
    simp only [restartFourMinusParameterMap_eq_arithmetic,
      restartFourMinusParameterDerivative_eq_arithmetic,
      restartFourMinusRootLower, restartFourMinusRootUpper,
      restartFourMinusParameterMapArithmetic,
      restartFourMinusParameterDerivativeArithmetic,
      restartFourRArithmetic, restartFourRDerivativeArithmetic,
      restartFourC, restartFourQLower, restartFourQUpper,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    certify_rational_root_collar
  refine
    { lo_lt_hi := hnum.1
      map_lo_gt := hnum.2.1
      map_hi_lt := hnum.2.2.1
      hasDerivAt := ?_
      deriv_neg := fun t ht ↦ hnum.2.2.2 t ht |>.2
      analyticAt := fun t ht ↦ restartFourMinusParameterMap_analyticAt (by
        rw [restartFourR_eval_eq_arithmetic]
        exact (hnum.2.2.2 t ⟨ht.1.le, ht.2.le⟩).1.ne) }
  intro t ht
  apply restartFourMinusParameterMap_hasDerivAt
  rw [restartFourR_eval_eq_arithmetic]
  exact (hnum.2.2.2 t ht).1.ne

private theorem restartFourMinusCollarData_two :
    IncreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      (restartFourMinusRootLower 2) (restartFourMinusRootUpper 2)
      restartFourQLower restartFourQUpper := by
  apply restartFourMinusIncreasing_of_R_neg
  rw [show restartFourMinusRootLower 2 =
      (-1989573272101353 / 1073741824000000 : ℝ) from rfl,
    show restartFourMinusRootUpper 2 =
      (-3979146544195697 / 2147483648000000 : ℝ) from rfl]
  reduce_restart_four_minus_collar
  certify_rational_root_collar

private theorem restartFourMinusCollarData_three :
    IncreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      (restartFourMinusRootLower 3) (restartFourMinusRootUpper 3)
      restartFourQLower restartFourQUpper := by
  apply restartFourMinusIncreasing_of_R_pos
  rw [show restartFourMinusRootLower 3 =
      (-182245351494021 / 536870912000000 : ℝ) from rfl,
    show restartFourMinusRootUpper 3 =
      (-1457962811952159 / 4294967296000000 : ℝ) from rfl]
  reduce_restart_four_minus_collar
  certify_rational_root_collar

private theorem restartFourMinusCollarData_four :
    DecreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      (restartFourMinusRootLower 4) (restartFourMinusRootUpper 4)
      restartFourQLower restartFourQUpper := by
  apply restartFourMinusDecreasing_of_R_pos
  rw [show restartFourMinusRootLower 4 =
      (45058325692297 / 67108864000000 : ℝ) from rfl,
    show restartFourMinusRootUpper 4 =
      (72093321107677 / 107374182400000 : ℝ) from rfl]
  reduce_restart_four_minus_collar
  certify_rational_root_collar

private theorem restartFourMinusCollarData_five :
    IncreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      (restartFourMinusRootLower 5) (restartFourMinusRootUpper 5)
      restartFourQLower restartFourQUpper := by
  apply restartFourMinusIncreasing_of_R_pos
  rw [show restartFourMinusRootLower 5 =
      (1618150555071521 / 1073741824000000 : ℝ) from rfl,
    show restartFourMinusRootUpper 5 =
      (404537638767881 / 268435456000000 : ℝ) from rfl]
  reduce_restart_four_minus_collar
  certify_rational_root_collar

private theorem restartFourMinusCollarData_six :
    DecreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      (restartFourMinusRootLower 6) (restartFourMinusRootUpper 6)
      restartFourQLower restartFourQUpper := by
  apply restartFourMinusDecreasing_of_R_pos
  rw [show restartFourMinusRootLower 6 =
      (2351815971925777 / 1073741824000000 : ℝ) from rfl,
    show restartFourMinusRootUpper 6 =
      (940726388770311 / 429496729600000 : ℝ) from rfl]
  reduce_restart_four_minus_collar
  certify_rational_root_collar

private theorem restartFourMinusCollarData_seven :
    IncreasingInverseCollarData
      restartFourMinusParameterMap restartFourMinusParameterDerivative
      (restartFourMinusRootLower 7) (restartFourMinusRootUpper 7)
      restartFourQLower restartFourQUpper := by
  apply restartFourMinusIncreasing_of_R_pos
  rw [show restartFourMinusRootLower 7 =
      (297105496968041927 / 68719476736000000 : ℝ) from rfl,
    show restartFourMinusRootUpper 7 =
      (37138187121005241 / 8589934592000000 : ℝ) from rfl]
  reduce_restart_four_minus_collar
  certify_rational_root_collar

private theorem restartFourPlusCollarData_zero :
    DecreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      (restartFourPlusRootLower 0) (restartFourPlusRootUpper 0)
      restartFourQLower restartFourQUpper := by
  apply restartFourPlusDecreasing_of_R_pos
  rw [show restartFourPlusRootLower 0 =
      (-130985152838617399 / 34359738368000000 : ℝ) from rfl,
    show restartFourPlusRootUpper 0 =
      (-52394061135446959 / 13743895347200000 : ℝ) from rfl]
  reduce_restart_four_plus_collar
  certify_rational_root_collar

private theorem restartFourPlusCollarData_one :
    IncreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      (restartFourPlusRootLower 1) (restartFourPlusRootUpper 1)
      restartFourQLower restartFourQUpper := by
  apply restartFourPlusIncreasing_of_R_pos
  rw [show restartFourPlusRootLower 1 =
      (-5005911073587099 / 2147483648000000 : ℝ) from rfl,
    show restartFourPlusRootUpper 1 =
      (-2502955536793543 / 1073741824000000 : ℝ) from rfl]
  reduce_restart_four_plus_collar
  certify_rational_root_collar

private theorem restartFourPlusCollarData_two :
    IncreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      (restartFourPlusRootLower 2) (restartFourPlusRootUpper 2)
      restartFourQLower restartFourQUpper := by
  apply restartFourPlusIncreasing_of_R_neg
  rw [show restartFourPlusRootLower 2 =
      (-3974657903163 / 2147483648000 : ℝ) from rfl,
    show restartFourPlusRootUpper 2 =
      (-248416118944189 / 134217728000000 : ℝ) from rfl]
  reduce_restart_four_plus_collar
  certify_rational_root_collar

private theorem restartFourPlusCollarData_three :
    DecreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      (restartFourPlusRootLower 3) (restartFourPlusRootUpper 3)
      restartFourQLower restartFourQUpper := by
  apply restartFourPlusDecreasing_of_R_neg
  rw [show restartFourPlusRootLower 3 =
      (-36740865558643 / 107374182400000 : ℝ) from rfl,
    show restartFourPlusRootUpper 3 =
      (-367408655586421 / 1073741824000000 : ℝ) from rfl]
  reduce_restart_four_plus_collar
  certify_rational_root_collar

private theorem restartFourPlusCollarData_four :
    IncreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      (restartFourPlusRootLower 4) (restartFourPlusRootUpper 4)
      restartFourQLower restartFourQUpper := by
  apply restartFourPlusIncreasing_of_R_neg
  rw [show restartFourPlusRootLower 4 =
      (181291781819299 / 268435456000000 : ℝ) from rfl,
    show restartFourPlusRootUpper 4 =
      (145033425455441 / 214748364800000 : ℝ) from rfl]
  reduce_restart_four_plus_collar
  certify_rational_root_collar

private theorem restartFourPlusCollarData_five :
    DecreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      (restartFourPlusRootLower 5) (restartFourPlusRootUpper 5)
      restartFourQLower restartFourQUpper := by
  apply restartFourPlusDecreasing_of_R_neg
  rw [show restartFourPlusRootLower 5 =
      (201854570613319 / 134217728000000 : ℝ) from rfl,
    show restartFourPlusRootUpper 5 =
      (322967312981311 / 214748364800000 : ℝ) from rfl]
  reduce_restart_four_plus_collar
  certify_rational_root_collar

private theorem restartFourPlusCollarData_six :
    IncreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      (restartFourPlusRootLower 6) (restartFourPlusRootUpper 6)
      restartFourQLower restartFourQUpper := by
  apply restartFourPlusIncreasing_of_R_neg
  rw [show restartFourPlusRootLower 6 =
      (4705817969910359 / 2147483648000000 : ℝ) from rfl,
    show restartFourPlusRootUpper 6 =
      (117645449247759 / 53687091200000 : ℝ) from rfl]
  reduce_restart_four_plus_collar
  certify_rational_root_collar

private theorem restartFourPlusCollarData_seven :
    DecreasingInverseCollarData
      restartFourPlusParameterMap restartFourPlusParameterDerivative
      (restartFourPlusRootLower 7) (restartFourPlusRootUpper 7)
      restartFourQLower restartFourQUpper := by
  apply restartFourPlusDecreasing_of_R_neg
  rw [show restartFourPlusRootLower 7 =
      (594208473991972513 / 137438953472000000 : ℝ) from rfl,
    show restartFourPlusRootUpper 7 =
      (475366779193578011 / 109951162777600000 : ℝ) from rfl]
  reduce_restart_four_plus_collar
  certify_rational_root_collar

/-- Every minus-sheet collar carries one of the two possible monotone inverse
orientations.  The disjunction is only an interface; each finite branch has a
fixed certified orientation above. -/
theorem restartFourMinusRootCollarData (i : Fin 8) :
    IncreasingInverseCollarData
        restartFourMinusParameterMap restartFourMinusParameterDerivative
        (restartFourMinusRootLower i) (restartFourMinusRootUpper i)
        (-1851888497035 / 1000000000000)
        (-1851888497033 / 1000000000000) ∨
      DecreasingInverseCollarData
        restartFourMinusParameterMap restartFourMinusParameterDerivative
        (restartFourMinusRootLower i) (restartFourMinusRootUpper i)
        (-1851888497035 / 1000000000000)
        (-1851888497033 / 1000000000000) := by
  fin_cases i
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourMinusCollarData_zero
  · right
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourMinusCollarData_one
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourMinusCollarData_two
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourMinusCollarData_three
  · right
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourMinusCollarData_four
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourMinusCollarData_five
  · right
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourMinusCollarData_six
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourMinusCollarData_seven

/-- Every plus-sheet collar carries one of the two possible monotone inverse
orientations. -/
theorem restartFourPlusRootCollarData (i : Fin 8) :
    IncreasingInverseCollarData
        restartFourPlusParameterMap restartFourPlusParameterDerivative
        (restartFourPlusRootLower i) (restartFourPlusRootUpper i)
        (-1851888497035 / 1000000000000)
        (-1851888497033 / 1000000000000) ∨
      DecreasingInverseCollarData
        restartFourPlusParameterMap restartFourPlusParameterDerivative
        (restartFourPlusRootLower i) (restartFourPlusRootUpper i)
        (-1851888497035 / 1000000000000)
        (-1851888497033 / 1000000000000) := by
  fin_cases i
  · right
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourPlusCollarData_zero
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourPlusCollarData_one
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourPlusCollarData_two
  · right
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourPlusCollarData_three
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourPlusCollarData_four
  · right
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourPlusCollarData_five
  · left
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourPlusCollarData_six
  · right
    simpa [restartFourQLower, restartFourQUpper] using
      restartFourPlusCollarData_seven

end

end ProofProject
