module

public import ProofProject.FiveNodeRecovery
public import ProofProject.FiveNodeSecondKindGeometry

@[expose] public section


/-!
# Algebraic bridge to the five-node second-kind polynomial

The second-kind polynomial is defined without rational functions.  Lagrange
interpolation represents the numerator of the finite Stieltjes transform;
division by the monic nodal polynomial then gives the usual polynomial

`P(z) * sum_i w_i / (z-lam_i) - sum_i w_i P(lam_i) / (z-lam_i)`.

The recovery identities and the completed-factor identity imply exactly that
both phases have second-kind polynomial `(X - theta) (X - alpha)`.  No root
interlacing theorem is used in this file.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Polynomial

/-- Polynomial numerator of the finite Stieltjes transform, represented by
its values `w_i / c_i` at the five nodes (`c_i` is the nodal weight). -/
def fiveNodeStieltjesNumerator (lam w : Fin 5 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ lam fun i ↦
    w i / fiveNodeNodalWeight lam i

/-- Polynomial numerator of the transform with residues `w_i P(lam_i)`. -/
def fiveNodeResidualNumerator
    (lam w : Fin 5 → ℝ) (P : ℝ[X]) : ℝ[X] :=
  Lagrange.interpolate Finset.univ lam fun i ↦
    w i * P.eval (lam i) / fiveNodeNodalWeight lam i

/-- The finite-measure second-kind polynomial of a cubic `P`. -/
def fiveNodeSecondKindPolynomial
    (lam w : Fin 5 → ℝ) (P : ℝ[X]) : ℝ[X] :=
  (P * fiveNodeStieltjesNumerator lam w -
      fiveNodeResidualNumerator lam w P) /ₘ
    Lagrange.nodal Finset.univ lam

set_option maxHeartbeats 1000000 in
theorem fiveNodeStieltjesNumerator_eq_of_recovery
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta : ℝ} {Q : ℝ[X]}
    (hQ : Q.IsMonicOfDegree 3)
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    fiveNodeStieltjesNumerator lam w = (X - C theta) * Q := by
  have hc (i : Fin 5) : fiveNodeNodalWeight lam i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  have hfmono : ((X - C theta) * Q).IsMonicOfDegree 4 :=
    (isMonicOfDegree_X_sub_one theta).mul hQ
  have hfdeg : ((X - C theta) * Q).degree <
      ((Finset.univ : Finset (Fin 5)).card : WithBot ℕ) := by
    rw [degree_eq_natDegree hfmono.monic.ne_zero, hfmono.natDegree_eq]
    norm_num
  unfold fiveNodeStieltjesNumerator
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
    (s := Finset.univ) (v := lam)
    (r := fun i ↦ w i / fiveNodeNodalWeight lam i) hlam.injOn hfdeg
  intro i hi
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [hrec i]
  field_simp [hc i]

set_option maxHeartbeats 1000000 in
theorem fiveNodeResidualNumerator_eq_of_recovery
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta H : ℝ} {P Q : ℝ[X]}
    (hH : 0 < H)
    (hprod : ∀ i : Fin 5, P.eval (lam i) * Q.eval (lam i) = H)
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    fiveNodeResidualNumerator lam w P = C H * (X - C theta) := by
  have hc (i : Fin 5) : fiveNodeNodalWeight lam i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  have hfdeg : (C H * (X - C theta)).degree <
      ((Finset.univ : Finset (Fin 5)).card : WithBot ℕ) := by
    rw [degree_C_mul hH.ne', degree_X_sub_C]
    norm_num
  unfold fiveNodeResidualNumerator
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
    (s := Finset.univ) (v := lam)
    (r := fun i ↦ w i * P.eval (lam i) / fiveNodeNodalWeight lam i)
    hlam.injOn hfdeg
  intro i hi
  calc
    (C H * (X - C theta)).eval (lam i) = H * (lam i - theta) := by simp
    _ = (lam i - theta) * (P.eval (lam i) * Q.eval (lam i)) := by
      rw [hprod i]
      ring
    _ = w i * P.eval (lam i) / fiveNodeNodalWeight lam i := by
      rw [hrec i]
      field_simp [hc i]

/-- Evaluation of the completed-factor identity at a retained node. -/
theorem fiveNode_product_at_nodes_of_completedFactor
    {lam : Fin 5 → ℝ} {P Q : ℝ[X]} {H alpha : ℝ}
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha)) :
    ∀ i : Fin 5, P.eval (lam i) * Q.eval (lam i) = H := by
  intro i
  have h := congrArg (fun R : ℝ[X] ↦ R.eval (lam i)) hfactor
  rw [eval_sub, eval_mul, eval_C, eval_mul,
    Lagrange.eval_nodal_at_node (Finset.mem_univ i), zero_mul] at h
  linarith

/-- One phase of a completed positive fixed-pair recovery has the claimed
common quadratic as its second-kind polynomial. -/
theorem fiveNodeSecondKindPolynomial_eq_of_completed_recovery
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hP : P.IsMonicOfDegree 3)
    (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H)
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    fiveNodeSecondKindPolynomial lam w P =
      (X - C theta) * (X - C alpha) := by
  have hprod := fiveNode_product_at_nodes_of_completedFactor hfactor
  have hS := fiveNodeStieltjesNumerator_eq_of_recovery hlam hQ hrec
  have hT := fiveNodeResidualNumerator_eq_of_recovery hlam hH hprod hrec
  unfold fiveNodeSecondKindPolynomial
  rw [hS, hT]
  have hnum :
      P * ((X - C theta) * Q) - C H * (X - C theta) =
        Lagrange.nodal Finset.univ lam *
          ((X - C theta) * (X - C alpha)) := by
    calc
      P * ((X - C theta) * Q) - C H * (X - C theta) =
          (P * Q - C H) * (X - C theta) := by ring
      _ = (Lagrange.nodal Finset.univ lam * (X - C alpha)) *
          (X - C theta) := by rw [hfactor]
      _ = Lagrange.nodal Finset.univ lam *
          ((X - C theta) * (X - C alpha)) := by ring
  rw [hnum]
  exact mul_divByMonic_cancel_left _ Lagrange.nodal_monic

/-- Both phases have exactly the same monic second-kind quadratic. -/
theorem fiveNode_commonSecondKindPolynomial_eq
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hP : P.IsMonicOfDegree 3)
    (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H)
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    fiveNodeSecondKindPolynomial lam wP P =
        (X - C theta) * (X - C alpha) ∧
      fiveNodeSecondKindPolynomial lam wQ Q =
        (X - C theta) * (X - C alpha) := by
  constructor
  · exact fiveNodeSecondKindPolynomial_eq_of_completed_recovery
      hlam hP hQ hH hfactor hrecP
  · have hfactor' : Q * P - C H =
        Lagrange.nodal Finset.univ lam * (X - C alpha) := by
      calc
        Q * P - C H = P * Q - C H := by ring
        _ = _ := hfactor
    exact fiveNodeSecondKindPolynomial_eq_of_completed_recovery
      hlam hQ hP hH hfactor' hrecQ

/-- The raw cubic recovery equation plus the completed product at the nodes
is exactly the fixed-pair form. -/
theorem fiveNode_fixedPair_recovery_of_raw
    {lam w : Fin 5 → ℝ} {theta H : ℝ} {P Q : ℝ[X]}
    (hH : 0 < H)
    (hraw : ∀ i : Fin 5,
      w i * P.eval (lam i) =
        H * fiveNodeNodalWeight lam i * (lam i - theta))
    (hprod : ∀ i : Fin 5, P.eval (lam i) * Q.eval (lam i) = H) :
    ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i) := by
  intro i
  have hPi : P.eval (lam i) ≠ 0 := by
    intro hz
    have hp := hprod i
    rw [hz, zero_mul] at hp
    exact hH.ne' hp.symm
  apply (mul_right_cancel₀ hPi)
  calc
    w i * P.eval (lam i) =
        H * fiveNodeNodalWeight lam i * (lam i - theta) := hraw i
    _ = (fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) *
        P.eval (lam i) := by
      rw [← hprod i]
      ring

/-- Direct bridge from the existing canonical five-node recovery theorem to
the fixed-pair recovery identity. -/
theorem fiveNode_canonical_fixedPair_recovery
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) {a : Fin 3 → ℝ} {Q : ℝ[X]}
    (horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (hH : 0 < generalMonicEnergy 3 lam w a)
    (hprod : ∀ i : Fin 5,
      generalMonicEval 3 a (lam i) * Q.eval (lam i) =
        generalMonicEnergy 3 lam w a) :
    ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i *
        (lam i - fiveNodePivot lam w) * Q.eval (lam i) := by
  apply fiveNode_fixedPair_recovery_of_raw
    (P := threeStepLimitPolynomial a) hH
  · simpa [threeStepLimitPolynomial_eval, threeStepLimitEval] using
      fiveNode_cubic_recovery_pivot hlam hw horth hH
  · simpa [threeStepLimitPolynomial_eval, threeStepLimitEval] using hprod

end

end ProofProject
