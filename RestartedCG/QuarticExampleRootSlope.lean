module

public import RestartedCG.QuarticExampleRootSlopeStatement
public import RestartedCG.QuarticExampleRootDerivative

@[expose] public section


namespace ForsytheCG

open Polynomial ProofProject

private theorem actualRUpper (x : ℝ) (hx : x ∈ Set.Icc (-5 : ℝ) 5) :
    |restartFourR.eval x| ≤ 10000000 := by
  have hgap (a : ℝ) (hal : -5 ≤ a) (hau : a ≤ 5) : |x - a| ≤ 10 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, hal, hau]
  rw [restartFourR_eval_eq_arithmetic]
  simp only [restartFourRArithmetic, abs_mul]
  calc
    _ ≤ (10 : ℝ) * 10 * 10 * 10 * 10 * 10 * 10 := by
      gcongr <;> apply hgap <;> norm_num
    _ = _ := by norm_num

private theorem implicitRootDerivative
    (x : ℝ → ℝ) (f : ℝ → ℝ[X]) (c q : ℝ)
    (hq : q ∈ restartFourQInterval)
    (hxf : AnalyticOnNhd ℝ x restartFourQInterval)
    (hf : ∀ s, f s = restartFourR * (X - C s) + C c)
    (hx : ∀ s ∈ restartFourQInterval, (f s).eval (x s) = 0)
    (hden : supplementDyadic (-14) < |(f q).derivative.eval (x q)|)
    (hbox : x q ∈ Set.Icc (-5 : ℝ) 5) :
    deriv x q = restartFourR.eval (x q) / (f q).derivative.eval (x q) ∧
      |deriv x q| < supplementDyadic 58 := by
  let d := deriv x q
  have hd : HasDerivAt x d q := (hxf q hq).differentiableAt.hasDerivAt
  have hleft := (restartFourR.hasDerivAt (x q)).comp q hd
  have hright := hd.sub (hasDerivAt_id q)
  have hprod : HasDerivAt (fun s ↦ restartFourR.eval (x s) * (x s - s))
      (restartFourR.derivative.eval (x q) * d * (x q - q) + restartFourR.eval (x q) * (d - 1)) q := by
    convert hleft.mul hright using 1 <;> rfl
  have hconst : HasDerivWithinAt (fun s ↦ restartFourR.eval (x s) * (x s - s))
      0 restartFourQInterval q := by
    apply (hasDerivWithinAt_const q restartFourQInterval (-c)).congr_of_mem _ hq
    intro s hs
    have hh := hx s hs
    simp only [hf s, eval_add, eval_mul, eval_sub, eval_X, eval_C] at hh
    linarith only [hh]
  have hu : UniqueDiffOn ℝ restartFourQInterval := by
    unfold restartFourQInterval
    exact uniqueDiffOn_Icc (by norm_num)
  have hzero : restartFourR.derivative.eval (x q) * d * (x q - q) +
      restartFourR.eval (x q) * (d - 1) = 0 := by
    rw [← hprod.deriv]
    exact hconst.deriv_eq_zero (hu q hq)
  have hF : (f q).derivative.eval (x q) =
      restartFourR.derivative.eval (x q) * (x q - q) + restartFourR.eval (x q) := by
    rw [hf q]
    simp [derivative_mul, derivative_sub]
  have hEq : d * (f q).derivative.eval (x q) = restartFourR.eval (x q) := by
    rw [hF]
    linear_combination hzero
  have hden₀ : (0 : ℝ) < supplementDyadic (-14) := zpow_pos (by norm_num) _
  have hdenNZ : (f q).derivative.eval (x q) ≠ 0 := abs_pos.mp (hden₀.trans hden)
  have hratio : deriv x q = restartFourR.eval (x q) / (f q).derivative.eval (x q) :=
    (eq_div_iff hdenNZ).mpr hEq
  refine ⟨hratio, ?_⟩
  rw [hratio, abs_div]
  apply (div_lt_iff₀ (abs_pos.mpr hdenNZ)).mpr
  apply (actualRUpper (x q) hbox).trans_lt
  have hlarge : (10000000 : ℝ) < supplementDyadic 58 * supplementDyadic (-14) := by
    norm_num [supplementDyadic]
  exact hlarge.trans (mul_lt_mul_of_pos_left hden (zpow_pos (by norm_num) _))

theorem prescribedRootFirstDerivative : PrescribedRootFirstDerivative := by
  intro q hq i
  have hbm : restartFourMinusRootBranch q i ∈ Set.Icc (-5 : ℝ) 5 := by
    have hh := (restartFourMinusRootBranch_spec hq i).1
    have hcond : (-5 : ℝ) ≤ restartFourMinusRootLower i ∧ restartFourMinusRootUpper i ≤ 5 := by
      fin_cases i <;> norm_num [restartFourMinusRootLower, restartFourMinusRootUpper]
    exact ⟨hcond.1.trans hh.1.le, hh.2.le.trans hcond.2⟩
  have hbp : restartFourPlusRootBranch q i ∈ Set.Icc (-5 : ℝ) 5 := by
    have hh := (restartFourPlusRootBranch_spec hq i).1
    have hcond : (-5 : ℝ) ≤ restartFourPlusRootLower i ∧ restartFourPlusRootUpper i ≤ 5 := by
      fin_cases i <;> norm_num [restartFourPlusRootLower, restartFourPlusRootUpper]
    exact ⟨hcond.1.trans hh.1.le, hh.2.le.trans hcond.2⟩
  have hm := implicitRootDerivative (fun s ↦ restartFourMinusRootBranch s i)
    restartFourFminus (-restartFourC) q hq (restartFourMinusRootBranch_analyticOnNhd i)
    (fun s ↦ by simp [restartFourFminus, restartFourR, restartFourQbar, restartFourQ, sub_eq_add_neg]; ring)
    (fun s hs ↦ restartFourFminus_eval_minusRootBranch hs i)
    (prescribedRootDerivativeDenominator q hq i).1 hbm
  have hp := implicitRootDerivative (fun s ↦ restartFourPlusRootBranch s i)
    restartFourFplus restartFourC q hq (restartFourPlusRootBranch_analyticOnNhd i)
    (fun s ↦ by simp [restartFourFplus, restartFourR, restartFourQbar, restartFourQ]; ring)
    (fun s hs ↦ restartFourFplus_eval_plusRootBranch hs i)
    (prescribedRootDerivativeDenominator q hq i).2 hbp
  exact ⟨hm.1, hp.1, hm.2, hp.2⟩

end ForsytheCG