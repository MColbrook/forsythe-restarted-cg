module
public import Krylov.WideRootContract

@[expose] public section
noncomputable section
namespace ForsytheKrylov.WideRootArithmetic
open Polynomial ForsytheCG ProofProject
set_option maxHeartbeats 2000000

theorem minusSigns (q : ℝ) (hq : q ∈ Set.Icc (-1858 / 1000 : ℝ) (-1851 / 1000)) (i : Fin 8) :
    (restartFourFminus q).eval (prescribedMinusLower i) * (restartFourFminus q).eval (prescribedMinusUpper i) < 0 := by
  obtain ⟨hl,hu⟩ := hq
  have hL : 0 < (-1 : ℝ)^i.val * (restartFourFminus q).eval (prescribedMinusLower i) := by
    fin_cases i <;> norm_num [restartFourFminus,restartFourP,restartFourQ,restartFourPRoot,restartFourQFixedRoot,
      restartFourC,prescribedMinusLower, Fin.prod_univ_succ, eval_prod] <;> linarith
  have hU : (-1 : ℝ)^i.val * (restartFourFminus q).eval (prescribedMinusUpper i) < 0 := by
    fin_cases i <;> norm_num [restartFourFminus,restartFourP,restartFourQ,restartFourPRoot,restartFourQFixedRoot,
      restartFourC,prescribedMinusUpper, Fin.prod_univ_succ, eval_prod] <;> linarith
  have hs := mul_neg_of_pos_of_neg hL hU
  rw [mul_mul_mul_comm, ← mul_pow] at hs
  simpa only [neg_one_mul, neg_neg, one_pow, one_mul] using hs

theorem minusGeometry :
    (∀ i, prescribedMinusLower i < prescribedMinusUpper i) ∧
    ∀ i j : Fin 8, i < j → prescribedMinusUpper i + 1/3 < prescribedMinusLower j := by
  constructor
  · intro i
    fin_cases i <;> norm_num [prescribedMinusLower,prescribedMinusUpper]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [prescribedMinusLower,prescribedMinusUpper] at *

theorem plusSigns (q : ℝ) (hq : q ∈ Set.Icc (-1858 / 1000 : ℝ) (-1851 / 1000)) (i : Fin 8) :
    (restartFourFplus q).eval (prescribedPlusLower i) * (restartFourFplus q).eval (prescribedPlusUpper i) < 0 := by
  obtain ⟨hl,hu⟩ := hq
  have hL : 0 < (-1 : ℝ)^i.val * (restartFourFplus q).eval (prescribedPlusLower i) := by
    fin_cases i <;> norm_num [restartFourFplus,restartFourP,restartFourQ,restartFourPRoot,restartFourQFixedRoot,
      restartFourC,prescribedPlusLower, Fin.prod_univ_succ, eval_prod] <;> linarith
  have hU : (-1 : ℝ)^i.val * (restartFourFplus q).eval (prescribedPlusUpper i) < 0 := by
    fin_cases i <;> norm_num [restartFourFplus,restartFourP,restartFourQ,restartFourPRoot,restartFourQFixedRoot,
      restartFourC,prescribedPlusUpper, Fin.prod_univ_succ, eval_prod] <;> linarith
  have hs := mul_neg_of_pos_of_neg hL hU
  rw [mul_mul_mul_comm, ← mul_pow] at hs
  simpa only [neg_one_mul, neg_neg, one_pow, one_mul] using hs

theorem plusGeometry :
    (∀ i, prescribedPlusLower i < prescribedPlusUpper i) ∧
    ∀ i j : Fin 8, i < j → prescribedPlusUpper i + 1/3 < prescribedPlusLower j := by
  constructor
  · intro i
    fin_cases i <;> norm_num [prescribedPlusLower,prescribedPlusUpper]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [prescribedPlusLower,prescribedPlusUpper] at *

theorem coreGeometry (i j : Fin 6) (h : i < j) :
    prescribedMinusUpper (restartFourCoreIndex i) + 1 < prescribedMinusLower (restartFourCoreIndex j) := by
  fin_cases i <;> fin_cases j <;> norm_num [prescribedMinusLower,prescribedMinusUpper,restartFourCoreIndex] at *

theorem selectedGeometry (i j : Fin 8) (h : i ≠ j) :
    prescribedSelectedUpper i + 1/2048 < prescribedSelectedLower j ∨
    prescribedSelectedUpper j + 1/2048 < prescribedSelectedLower i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [prescribedSelectedLower,prescribedSelectedUpper,prescribedSelectedIndex,
      prescribedMinusLower,prescribedMinusUpper,prescribedPlusLower,prescribedPlusUpper,
      Matrix.cons_val_succ',Matrix.cons_val_zero'] at *

end ForsytheKrylov.WideRootArithmetic

