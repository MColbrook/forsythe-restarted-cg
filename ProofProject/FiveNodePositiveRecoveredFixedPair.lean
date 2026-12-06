module

public import ProofProject.FiveNodeCompletionClusterRegularity
public import ProofProject.FiveNodeAffineJacobiKernelBridge

@[expose] public section


/-!
# Canonical data of a positive recovered five-node fixed pair

This is a small algebraic replacement for the monolithic completion affine
package.  A positive probability weight recovered from a fixed monic cubic
pair automatically has those cubics as its two canonical cubics, has the
displayed energy, and has the expected common second-kind polynomial.
-/

namespace ProofProject

noncomputable section

open Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- Canonical recognition of a positive five-node weight from the exact
fixed-pair recovery identity. -/
theorem fiveNode_positive_recoveredFixedPair_data
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H)
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    let raw := threeStepUnnormalizedNextWeight lam w
    let wQ := threeStepNormalizedPartnerWeight lam w H
    threeStepWeightPolynomial lam w = P ∧
      threeStepWeightEnergy lam w = H ∧
      threeStepWeightPolynomial lam raw = Q ∧
      (∀ i, P.eval (lam i) * Q.eval (lam i) = H) ∧
      (∀ i, 0 < wQ i) ∧
      fiveNodeSecondKindPolynomial lam w P =
        (X - C theta) * (X - C alpha) ∧
      fiveNodeSecondKindPolynomial lam wQ Q =
        (X - C theta) * (X - C alpha) := by
  let raw := threeStepUnnormalizedNextWeight lam w
  let wQ := threeStepNormalizedPartnerWeight lam w H
  have hprod : ∀ i, P.eval (lam i) * Q.eval (lam i) = H :=
    fiveNode_product_at_nodes_of_completedFactor hfactor
  have hPne (i : Fin 5) : P.eval (lam i) ≠ 0 := by
    intro hz
    have hi := hprod i
    rw [hz, zero_mul] at hi
    exact hH.ne' hi.symm
  have hdetP : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have horthP : ∀ j : Fin 3,
      finitePolynomialMoment lam w P (j : ℕ) = 0 := by
    intro j
    have hzero0 := lagrange_five_moment_zero hlam
      (j := (j : ℕ)) (by omega)
    have hzero1 := lagrange_five_moment_zero hlam
      (j := (j : ℕ) + 1) (by omega)
    unfold finitePolynomialMoment
    calc
      (∑ i, w i * P.eval (lam i) * lam i ^ (j : ℕ)) =
          ∑ i, (H * fiveNodeNodalWeight lam i *
            (lam i - theta)) * lam i ^ (j : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hrec i]
        rw [← hprod i]
        ring
      _ = H *
          ((∑ i, fiveNodeNodalWeight lam i * lam i ^ ((j : ℕ) + 1)) -
            theta * ∑ i, fiveNodeNodalWeight lam i *
              lam i ^ (j : ℕ)) := by
        calc
          (∑ i, H * fiveNodeNodalWeight lam i *
              (lam i - theta) * lam i ^ (j : ℕ)) =
              ∑ i, (H *
                  (fiveNodeNodalWeight lam i * lam i ^ ((j : ℕ) + 1)) -
                H * theta *
                  (fiveNodeNodalWeight lam i * lam i ^ (j : ℕ))) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = H * (∑ i, fiveNodeNodalWeight lam i *
                lam i ^ ((j : ℕ) + 1)) -
              H * theta *
                ∑ i, fiveNodeNodalWeight lam i * lam i ^ (j : ℕ) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
          _ = H *
              ((∑ i, fiveNodeNodalWeight lam i *
                lam i ^ ((j : ℕ) + 1)) -
                theta * ∑ i, fiveNodeNodalWeight lam i *
                  lam i ^ (j : ℕ)) := by ring
      _ = 0 := by
        have hz0 : ∑ i, fiveNodeNodalWeight lam i *
            lam i ^ (j : ℕ) = 0 := by
          simpa [fiveNodeNodalWeight, mul_comm] using hzero0
        have hz1 : ∑ i, fiveNodeNodalWeight lam i *
            lam i ^ ((j : ℕ) + 1) = 0 := by
          simpa [fiveNodeNodalWeight, mul_comm] using hzero1
        rw [hz0, hz1]
        ring
  have hPcanonical : P = threeStepWeightPolynomial lam w :=
    eq_threeStepWeightPolynomial_of_monic_orthogonal hdetP hP horthP
  have hFmonic : ((X - C theta) * P).IsMonicOfDegree 4 :=
    (Polynomial.isMonicOfDegree_X_sub_one theta).mul hP
  have hFdegree : ((X - C theta) * P).degree < (5 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hFmonic.monic.ne_zero,
      hFmonic.natDegree_eq]
    norm_num
  have hlagrange := lagrange_five_coeff_four hlam hFdegree
  have hFcoeff : ((X - C theta) * P).coeff 4 = 1 :=
    (Polynomial.isMonicOfDegree_iff ((X - C theta) * P) 4).mp hFmonic |>.2
  have hweighted :
      ∑ i, fiveNodeNodalWeight lam i * (lam i - theta) *
        P.eval (lam i) = 1 := by
    rw [← hFcoeff, ← hlagrange]
    apply Finset.sum_congr rfl
    intro i _
    simp [fiveNodeNodalWeight]
    ring
  have henergySum : ∑ i, w i * P.eval (lam i) ^ 2 = H := by
    calc
      (∑ i, w i * P.eval (lam i) ^ 2) =
          H * ∑ i, fiveNodeNodalWeight lam i * (lam i - theta) *
            P.eval (lam i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hrec i, ← hprod i]
        ring
      _ = H := by rw [hweighted, mul_one]
  have henergy : threeStepWeightEnergy lam w = H := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    calc
      (∑ i, w i * generalMonicEval 3
          (generalMonicCoefficients 3 lam w) (lam i) ^ 2) =
          ∑ i, w i * P.eval (lam i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        have heval := congrArg (fun R : ℝ[X] ↦ R.eval (lam i)) hPcanonical
        simp only [threeStepWeightPolynomial_eval] at heval
        exact congrArg (fun x : ℝ ↦ w i * x ^ 2) heval.symm
      _ = H := henergySum
  have hrawEq (i : Fin 5) : raw i = w i * P.eval (lam i) ^ 2 := by
    dsimp [raw, threeStepUnnormalizedNextWeight]
    rw [← hPcanonical]
  have hrawPos (i : Fin 5) : 0 < raw i := by
    rw [hrawEq i]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))
  have hdetRaw : (finiteMomentGram 3 lam raw).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hrawPos
  have horthQ : ∀ j : Fin 3,
      finitePolynomialMoment lam raw Q (j : ℕ) = 0 := by
    intro j
    calc
      finitePolynomialMoment lam raw Q (j : ℕ) =
          H * finitePolynomialMoment lam w P (j : ℕ) := by
        unfold finitePolynomialMoment
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hrawEq i]
        calc
          w i * P.eval (lam i) ^ 2 * Q.eval (lam i) *
                lam i ^ (j : ℕ) =
              (w i * P.eval (lam i) * lam i ^ (j : ℕ)) *
                (P.eval (lam i) * Q.eval (lam i)) := by ring
          _ = H * (w i * P.eval (lam i) * lam i ^ (j : ℕ)) := by
            rw [hprod i]
            ring
      _ = 0 := by rw [horthP j, mul_zero]
  have hQcanonical : Q = threeStepWeightPolynomial lam raw :=
    eq_threeStepWeightPolynomial_of_monic_orthogonal hdetRaw hQ horthQ
  have hwQpos (i : Fin 5) : 0 < wQ i := by
    dsimp [wQ, threeStepNormalizedPartnerWeight]
    change 0 < raw i / H
    rw [hrawEq i]
    exact div_pos (mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))) hH
  have hrecQ : ∀ i,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) *
        P.eval (lam i) := by
    intro i
    dsimp [wQ, threeStepNormalizedPartnerWeight]
    change raw i / H = _
    rw [hrawEq i, hrec i]
    apply (div_eq_iff hH.ne').2
    rw [← hprod i]
    ring
  have hsecond := fiveNode_commonSecondKindPolynomial_eq hlam
    hP hQ hH hfactor hrec hrecQ
  exact ⟨hPcanonical.symm, henergy, hQcanonical.symm, hprod,
    hwQpos, hsecond.1, hsecond.2⟩

end

end ProofProject
