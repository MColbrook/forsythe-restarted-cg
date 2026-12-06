module

public import ProofProject.CoprimeAevalDecomposition
public import ProofProject.RestartFourPolynomialInfrastructure

@[expose] public section


/-!
# Exact separation of the specified restart-four phase roots

The sole interval-arithmetic input needed for coprime splitting is isolated here so
that the subsequent polynomial-coordinate development remains fast to check.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- None of the four roots of `P` is a root of `Q_q` on the specified parameter
interval. -/
theorem restartFourQ_eval_pRoot_ne_zero_of_mem
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 4) :
    (restartFourQ q).eval (restartFourPRoot i) ≠ 0 := by
  rcases hq with ⟨hqLower, hqUpper⟩
  fin_cases i <;>
    norm_num [restartFourQ, restartFourPRoot, restartFourQFixedRoot,
      restartFourQInterval, Fin.prod_univ_succ] at hqLower hqUpper ⊢ <;>
    nlinarith

/-- The specified quartics `P` and `Q_q` are coprime throughout the parameter
interval. -/
theorem restartFourP_coprime_restartFourQ_of_mem
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    IsCoprime restartFourP (restartFourQ q) := by
  unfold restartFourP
  apply IsCoprime.prod_left
  intro i hi
  exact isCoprime_X_sub_C_of_eval_ne_zero
    (restartFourPRoot i) (restartFourQ q)
    (restartFourQ_eval_pRoot_ne_zero_of_mem hq i)

end

end ProofProject
