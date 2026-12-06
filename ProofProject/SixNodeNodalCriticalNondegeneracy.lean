module

public import ProofProject.SixNodeQuadraticGcdCriticalPoints
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section


/-!
# Off-node critical points of a six-node nodal polynomial are nondegenerate

The proof is the elementary logarithmic-derivative calculation.  Writing
`a i = x - lam i`, the critical equation is `sum (a i)⁻¹ = 0`, while the
second logarithmic derivative is the negative sum of the inverse squares.
No ordering or injectivity of the nodes is needed once `x` is off every node.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped Topology

private theorem hasDerivAt_multisetSum_one_div_sub
    (s : Multiset ℝ) {x : ℝ} (hx : ∀ z ∈ s, x ≠ z) :
    @HasDerivAt ℝ _ ℝ Real.normedAddCommGroup.toAddCommGroup
      (NormedAlgebra.toNormedSpace ℝ).toModule _ _
      (fun y : ℝ => (s.map fun z => 1 / (y - z)).sum)
      (-(s.map fun z => ((x - z) ^ 2)⁻¹).sum) x := by
  induction s using Multiset.induction_on with
  | empty => simpa using (hasDerivAt_const (x := x) (c := (0 : ℝ)))
  | @cons a s ih =>
      have ha : x - a ≠ 0 := sub_ne_zero.mpr (hx a (by simp))
      have hs : ∀ z ∈ s, x ≠ z := by
        intro z hz
        exact hx z (by simp [hz])
      have hhead := (((hasDerivAt_id x).sub_const a).inv ha)
      convert hhead.fun_add (ih hs) using 1
      · ext y
        simp only [Pi.inv_apply, one_div, id_eq]
        rw [Multiset.map_cons, Multiset.sum_cons]
      · rw [Multiset.map_cons, Multiset.sum_cons]
        simp only [id_eq, neg_div, one_div]
        ring

/-- At an off-node critical point, the nodal value and second derivative
have opposite signs.  This is the denominator-free form of the negative
inverse-square logarithmic derivative identity. -/
theorem sixNodeNodalPolynomial_secondDerivative_mul_eval_neg_of_critical_offNode
    {lam : Fin 6 → ℝ} {x : ℝ}
    (hoff : ∀ i : Fin 6, x ≠ lam i)
    (hcritical :
      (Polynomial.derivative (sixNodeNodalPolynomial lam)).eval x = 0) :
    (Polynomial.derivative
        (Polynomial.derivative (sixNodeNodalPolynomial lam))).eval x *
      (sixNodeNodalPolynomial lam).eval x < 0 := by
  let D := sixNodeNodalPolynomial lam
  have hDne : D ≠ 0 :=
    (sixNodeNodalPolynomial_isMonicOfDegree lam).monic.ne_zero
  have hDx : D.eval x ≠ 0 := by
    simpa [D, sixNodeNodalPolynomial] using
      (Lagrange.eval_nodal_not_at_node
        (s := (Finset.univ : Finset (Fin 6)))
        (v := lam) (x := x) (fun i _hi => hoff i))
  have hsplit : D.Splits := by
    dsimp [D, sixNodeNodalPolynomial, Lagrange.nodal]
    exact Polynomial.Splits.prod fun i _hi => Polynomial.Splits.X_sub_C (lam i)
  have hrootOff : ∀ z ∈ D.roots, x ≠ z := by
    intro z hz hxz
    subst z
    exact hDx ((Polynomial.mem_roots hDne).mp hz)
  have hDneEventually : ∀ᶠ y in 𝓝 x, D.eval y ≠ 0 :=
    (D.hasDerivAt x).continuousAt.eventually_ne hDx
  have hratio :
      (fun y : ℝ => D.derivative.eval y / D.eval y) =ᶠ[𝓝 x]
        (fun y : ℝ => (D.roots.map fun z => 1 / (y - z)).sum) :=
    hDneEventually.mono fun y hy =>
      hsplit.eval_derivative_div_eval_of_ne_zero hy
  have hleft :=
    (D.derivative.hasDerivAt x).fun_div (D.hasDerivAt x) hDx
  have hright := hasDerivAt_multisetSum_one_div_sub D.roots hrootOff
  have hcoeff := hleft.unique (hright.congr_of_eventuallyEq hratio)
  have hcriticalD : D.derivative.eval x = 0 := by
    exact hcritical
  have hrootsNe : D.roots ≠ 0 := by
    apply hsplit.roots_ne_zero
    simp [D, sixNodeNodalPolynomial, Lagrange.natDegree_nodal]
  have hsumPos :
      0 < (D.roots.map fun z => ((x - z) ^ 2)⁻¹).sum := by
    have hlt := Multiset.sum_lt_sum_of_nonempty
      (s := D.roots) (f := fun _z : ℝ => 0)
      (g := fun z => ((x - z) ^ 2)⁻¹) hrootsNe
      (fun z hz => inv_pos.mpr (sq_pos_of_ne_zero
        (sub_ne_zero.mpr (hrootOff z hz))))
    simpa using hlt
  have hratioNeg :
      (D.derivative.derivative.eval x * D.eval x -
        D.derivative.eval x * D.derivative.eval x) / D.eval x ^ 2 < 0 := by
    rw [hcoeff]
    exact neg_lt_zero.mpr hsumPos
  have hproductNeg :
      D.derivative.derivative.eval x * D.eval x < 0 := by
    have hdenPos : 0 < D.eval x ^ 2 := sq_pos_of_ne_zero hDx
    rcases div_neg_iff.mp hratioNeg with hwrong | hright
    · exact (not_lt_of_ge hdenPos.le hwrong.2).elim
    · simpa only [hcriticalD, zero_mul, sub_zero] using hright.1
  exact hproductNeg

/-- Every off-node critical point of a six-factor real nodal polynomial has
nonzero second derivative. -/
theorem sixNodeNodalPolynomial_secondDerivative_eval_ne_zero_of_critical_offNode
    {lam : Fin 6 → ℝ} {x : ℝ}
    (hoff : ∀ i : Fin 6, x ≠ lam i)
    (hcritical :
      (Polynomial.derivative (sixNodeNodalPolynomial lam)).eval x = 0) :
    (Polynomial.derivative
      (Polynomial.derivative (sixNodeNodalPolynomial lam))).eval x ≠ 0 := by
  intro hzero
  have hneg :=
    sixNodeNodalPolynomial_secondDerivative_mul_eval_neg_of_critical_offNode
      hoff hcritical
  simp [hzero] at hneg

/-- At a negative off-node critical value, the nodal second derivative is
strictly positive.  This is the sign form consumed by the tied Morse chart. -/
theorem sixNodeNodalPolynomial_secondDerivative_eval_pos_of_critical_offNode_of_eval_neg
    {lam : Fin 6 → ℝ} {x : ℝ}
    (hoff : ∀ i : Fin 6, x ≠ lam i)
    (hcritical :
      (Polynomial.derivative (sixNodeNodalPolynomial lam)).eval x = 0)
    (heval : (sixNodeNodalPolynomial lam).eval x < 0) :
    0 < (Polynomial.derivative
      (Polynomial.derivative (sixNodeNodalPolynomial lam))).eval x := by
  have hneg :=
    sixNodeNodalPolynomial_secondDerivative_mul_eval_neg_of_critical_offNode
      hoff hcritical
  rcases (mul_neg_iff.mp hneg) with hpos | hwrong
  · exact hpos.1
  · linarith [hwrong.2, heval]

end

end ProofProject
