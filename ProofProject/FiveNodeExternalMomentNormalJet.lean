module

public import ProofProject.FiveNodeExternalUvarovReturnJet
public import ProofProject.FiveNodeRecovery

@[expose] public section


/-!
# The returned reciprocal-moment normal first jet

This is the finite algebra in the conormal identity. The first theorem is the
interior identity

`d A⁺ = (2/3) B d theta`.

Its hypotheses display the two differentiated identities: the
returned recovery formula and the logarithmic returned-weight formula. The
Uvarov content is exactly `p_out = 4 p`; the `q` contribution vanishes by
five-node Lagrange interpolation. This theorem is stated only
when `theta` is separated from the five retained nodes. That is automatic
at a strictly positive five-node omega point. Endpoint extension is the
separate signed-chart divisibility argument of five-node estimates and is not assumed
as a separation assumption.

The second theorem is the scalar conormal elimination. It
keeps the prefactor `B * D(theta) / C0` in its exact order, so the lower- and
upper-pivot signs can be read without an implicit orientation convention.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Every polynomial of degree at most two has zero pairing with the five
nodal weights. -/
theorem fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_two
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {R : ℝ[X]} (hR : R.natDegree ≤ 2) :
    ∑ i : Fin 5, fiveNodeNodalWeight lam i * R.eval (lam i) = 0 := by
  have hnat : R.natDegree < 5 := hR.trans_lt (by omega)
  have hdeg : R.degree < (5 : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnat)
  have hinterp := lagrange_five_coeff_four hlam hdeg
  have hcoeff : R.coeff 4 = 0 := by
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  rw [hcoeff] at hinterp
  simpa [fiveNodeNodalWeight, mul_comm] using hinterp

/-- The polynomial first variations used in kernel variation have degree at most two. -/
theorem threeStepWeightPolynomialVariation_natDegree_le_two
    {ι : Type*} [Fintype ι]
    (lam w z : ι → ℝ) :
    (threeStepWeightPolynomialVariation lam w z).natDegree ≤ 2 := by
  exact Polynomial.natDegree_quadratic_le

/-- The identity is normalization independent: any common
returned core-weight derivative is absent from `hdALog`, and its contribution
to the normal is killed by the fixed equation `A = 0`. -/
theorem fiveNode_external_returnedMomentNormal_firstJet
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta C0 dtheta dA : ℝ} {P Q p q pOut : ℝ[X]}
    (hC0 : C0 ≠ 0)
    (hgap : ∀ i, lam i - theta ≠ 0)
    (hPne : ∀ i, P.eval (lam i) ≠ 0)
    (hQne : ∀ i, Q.eval (lam i) ≠ 0)
    (hrecovery : ∀ i,
      w i * P.eval (lam i) =
        C0 * fiveNodeNodalWeight lam i * (lam i - theta))
    (hproduct : ∀ i, P.eval (lam i) * Q.eval (lam i) = C0)
    (hpOut : ∀ i, pOut.eval (lam i) = 4 * p.eval (lam i))
    (hqDegree : q.natDegree ≤ 2)
    (hdARecovery :
      dA = -C0 * ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * pOut.eval (lam i) /
          P.eval (lam i) ^ 2)
    (hdALog :
      dA = ∑ i : Fin 5,
          w i *
            (2 * p.eval (lam i) / P.eval (lam i) +
              2 * q.eval (lam i) / Q.eval (lam i)) /
            (lam i - theta) +
        fiveNodeMomentCurvature lam w theta * dtheta) :
    dA = (2 / 3) * fiveNodeMomentCurvature lam w theta * dtheta := by
  let c : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i
  have hpPart :
      ∑ i : Fin 5,
          w i * (2 * p.eval (lam i) / P.eval (lam i)) /
            (lam i - theta) =
        2 * C0 * ∑ i : Fin 5,
          c i * p.eval (lam i) / P.eval (lam i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hrec := hrecovery i
    dsimp [c]
    field_simp [hgap i, hPne i]
    linear_combination p.eval (lam i) * hrec
  have hpPartEq :
      ∑ i : Fin 5,
          w i * (2 * p.eval (lam i) / P.eval (lam i)) /
            (lam i - theta) = -(1 / 2) * dA := by
    rw [hpPart, hdARecovery]
    have hsumEq :
        (∑ i : Fin 5,
          fiveNodeNodalWeight lam i * pOut.eval (lam i) /
            P.eval (lam i) ^ 2) =
          4 * ∑ i : Fin 5,
            c i * p.eval (lam i) / P.eval (lam i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hpOut i]
      dsimp [c]
      ring
    rw [hsumEq]
    ring
  have hqPart :
      ∑ i : Fin 5,
          w i * (2 * q.eval (lam i) / Q.eval (lam i)) /
            (lam i - theta) = 0 := by
    have hterm (i : Fin 5) :
        w i * (2 * q.eval (lam i) / Q.eval (lam i)) /
            (lam i - theta) =
          2 * (c i * q.eval (lam i)) := by
      have hrec := hrecovery i
      have hprod := hproduct i
      have hwEq : w i = c i * Q.eval (lam i) * (lam i - theta) := by
        apply mul_left_cancel₀ (hPne i)
        calc
          P.eval (lam i) * w i = w i * P.eval (lam i) := by ring
          _ = C0 * fiveNodeNodalWeight lam i * (lam i - theta) := hrec
          _ = P.eval (lam i) *
              (c i * Q.eval (lam i) * (lam i - theta)) := by
            rw [← hprod]
            dsimp [c]
            ring
      rw [hwEq]
      field_simp [hgap i, hQne i]
    calc
      (∑ i : Fin 5,
          w i * (2 * q.eval (lam i) / Q.eval (lam i)) /
            (lam i - theta)) =
          2 * ∑ i : Fin 5, c i * q.eval (lam i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
      _ = 0 := by
        rw [show (∑ i : Fin 5, c i * q.eval (lam i)) = 0 by
          simpa [c] using
            fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_two
              hlam hqDegree]
        ring
  have hsplit :
      (∑ i : Fin 5,
          w i *
            (2 * p.eval (lam i) / P.eval (lam i) +
              2 * q.eval (lam i) / Q.eval (lam i)) /
            (lam i - theta)) =
        (∑ i : Fin 5,
          w i * (2 * p.eval (lam i) / P.eval (lam i)) /
            (lam i - theta)) +
        ∑ i : Fin 5,
          w i * (2 * q.eval (lam i) / Q.eval (lam i)) /
            (lam i - theta) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit, hpPartEq, hqPart, add_zero] at hdALog
  linarith

/-- The conormal identity: eliminate the common pivot-root derivative between
the intrinsic moment normal and the affine completion normal. -/
theorem fiveNode_momentConormal_of_rootFirstJets
    {B Dtheta C0 dtheta dA dUtheta : ℝ}
    (hB : B ≠ 0) (hC0 : C0 ≠ 0)
    (hintrinsic : dtheta = 2 / B * dA)
    (hcompletion : dtheta = 2 * Dtheta / C0 * dUtheta) :
    dA = B * Dtheta / C0 * dUtheta := by
  rw [hintrinsic] at hcompletion
  field_simp [hB, hC0] at hcompletion ⊢
  nlinarith

/-- Five-node estimates with the external completion response substituted. -/
theorem fiveNode_returnedMomentCoefficient_eq_prefactor_response
    {B Dtheta C0 dtheta dA dUtheta response : ℝ}
    (hB : B ≠ 0) (hC0 : C0 ≠ 0)
    (hintrinsic : dtheta = 2 / B * dA)
    (hcompletion : dtheta = 2 * Dtheta / C0 * dUtheta)
    (hresponse : dUtheta = response) :
    dA = B * Dtheta / C0 * response := by
  rw [fiveNode_momentConormal_of_rootFirstJets hB hC0
    hintrinsic hcompletion, hresponse]

end

end ProofProject
