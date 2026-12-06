module

public import ProofProject.SixNodeCanonicalFactorChain

@[expose] public section


/-!
# The six-node fixed-sheet polynomial identity

Six nodewise product equalities determine the entire monic sextic.  Keeping
this interpolation step separate avoids repeating degree bookkeeping in the
local fixed-cycle analysis.
-/

namespace ProofProject

noncomputable section

/-- Two monic cubics whose product has one common value at six distinct nodes
satisfy the exact fixed-sheet identity `P Q = D + C`. -/
theorem sixNode_fixedSheet_of_product_at_nodes
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q : Polynomial ℝ} {C : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hprod : ∀ i : Fin 6, P.eval (lam i) * Q.eval (lam i) = C) :
    P * Q = sixNodeNodalPolynomial lam + Polynomial.C C := by
  let D := sixNodeNodalPolynomial lam
  let R := P * Q - D - Polynomial.C C
  have hPQ : Polynomial.IsMonicOfDegree (P * Q) 6 := by
    simpa using hP.mul hQ
  have hD : Polynomial.IsMonicOfDegree D 6 := by
    simpa [D] using sixNodeNodalPolynomial_isMonicOfDegree lam
  have hPQD : (P * Q - D).natDegree < 6 :=
    hPQ.natDegree_sub_lt (by omega) hD
  have hconst : (Polynomial.C C).natDegree < 6 := by
    rw [Polynomial.natDegree_C]
    omega
  have hRdegree : R.natDegree < 6 := by
    exact (Polynomial.natDegree_sub_le _ _).trans_lt
      (max_lt hPQD hconst)
  have hReval : ∀ i : Fin 6, R.eval (lam i) = 0 := by
    intro i
    dsimp [R, D]
    rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, sixNodeNodalPolynomial_eval_node, hprod i]
    ring
  have hRzero : R = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hlam hReval
    simpa using hRdegree
  dsimp [R, D] at hRzero ⊢
  linear_combination hRzero

/-- Conversely, the fixed-sheet identity gives the common nodal product. -/
theorem sixNode_product_at_nodes_of_fixedSheet
    {lam : Fin 6 → ℝ} {P Q : Polynomial ℝ} {C : ℝ}
    (hfixed : P * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C) (i : Fin 6) :
    P.eval (lam i) * Q.eval (lam i) = C := by
  have h := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam i)) hfixed
  simpa [sixNodeNodalPolynomial_eval_node] using h

end

end ProofProject
