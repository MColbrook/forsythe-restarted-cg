module

public import RestartedCG.QuarticExampleRootDerivativeStatement

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

open Polynomial ProofProject

private theorem minusCollarSeparation (i j : Fin 8) (hij : i ≠ j) :
    restartFourMinusRootUpper i + (1 / 3 : ℝ) < restartFourMinusRootLower j ∨
      restartFourMinusRootUpper j + (1 / 3 : ℝ) < restartFourMinusRootLower i := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | norm_num [restartFourMinusRootUpper, restartFourMinusRootLower]

private theorem plusCollarSeparation (i j : Fin 8) (hij : i ≠ j) :
    restartFourPlusRootUpper i + (1 / 3 : ℝ) < restartFourPlusRootLower j ∨
      restartFourPlusRootUpper j + (1 / 3 : ℝ) < restartFourPlusRootLower i := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | norm_num [restartFourPlusRootUpper, restartFourPlusRootLower]

private theorem derivative_eval_product_at_root (x : Fin 8 → ℝ) (i : Fin 8) :
    (∏ j : Fin 8, (X - C (x j))).derivative.eval (x i) =
      ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 8 ↦ X - C (x j)) (Finset.mem_univ i)]
  simp [derivative_mul, eval_prod]

private theorem separatedDerivativeLower (x : Fin 8 → ℝ)
    (h : ∀ i j, i ≠ j → (1 / 3 : ℝ) < |x i - x j|) (i : Fin 8) :
    supplementDyadic (-14) < |(∏ j : Fin 8, (X - C (x j))).derivative.eval (x i)| := by
  rw [derivative_eval_product_at_root, Finset.abs_prod]
  have hl : (∏ _j ∈ Finset.univ.erase i, (1 / 3 : ℝ)) ≤
      ∏ j ∈ Finset.univ.erase i, |x i - x j| := by
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun j hj ↦
      (h i j (Finset.ne_of_mem_erase hj).symm).le)
  apply LT.lt.trans_le _ hl
  simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  norm_num [supplementDyadic]

theorem prescribedRootDerivativeDenominator : PrescribedRootDerivativeDenominator := by
  intro q hq i
  constructor
  · rw [(restartFourFminus_orderedRootFactorization hq).2]
    apply separatedDerivativeLower
    intro a b hab
    rw [lt_abs]
    have hxa := (restartFourMinusRootBranch_spec hq a).1
    have hxb := (restartFourMinusRootBranch_spec hq b).1
    rcases minusCollarSeparation a b hab with h | h
    · right
      linarith only [hxa.2, hxb.1, h]
    · left
      linarith only [hxa.1, hxb.2, h]
  · rw [(restartFourFplus_orderedRootFactorization hq).2]
    apply separatedDerivativeLower
    intro a b hab
    rw [lt_abs]
    have hxa := (restartFourPlusRootBranch_spec hq a).1
    have hxb := (restartFourPlusRootBranch_spec hq b).1
    rcases plusCollarSeparation a b hab with h | h
    · right
      linarith only [hxa.2, hxb.1, h]
    · left
      linarith only [hxa.1, hxb.2, h]

end ForsytheCG