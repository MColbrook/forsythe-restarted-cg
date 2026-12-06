module

public import ProofProject.FiveNodeActualExternalMonotonicity

@[expose] public section


/-!
# Endpoint-regularized five-node quotient response

The interior identity in contains the apparently singular product
`B(theta) D(theta)`. On a recovered fixed sheet this product has the
removable value `-Q(theta)`. This module proves the corresponding quotient
identity directly, including when `theta` is one of the five retained
nodes. The endpoint case is a Hermite form of the same Lagrange identity.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- Nodal weights annihilate every polynomial of degree at most three on
five distinct nodes. -/
theorem fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_three
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {R : ℝ[X]} (hR : R.natDegree ≤ 3) :
    ∑ i : Fin 5, fiveNodeNodalWeight lam i * R.eval (lam i) = 0 := by
  have hnat : R.natDegree < 5 := hR.trans_lt (by omega)
  have hdeg : R.degree < (5 : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnat)
  have hinterp := lagrange_five_coeff_four hlam hdeg
  have hcoeff : R.coeff 4 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  rw [hcoeff] at hinterp
  simpa [fiveNodeNodalWeight, mul_comm] using hinterp

/-- Endpoint-safe form of the quotient evaluation.

The three moment cancellations force the remainder of `(X-theta) F`
modulo the nodal quintic to be affine. Away from the nodes, ordinary
barycentric evaluation gives the result. At a node, differentiating the
two exact factorizations supplies the missing Hermite value. -/
theorem fiveNode_regularized_quotientResponse_sum
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta : ℝ} {Q F : ℝ[X]}
    (hQdeg : Q.natDegree ≤ 3)
    (hmoment : ∀ j : Fin 3,
      ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * (lam i - theta) *
          F.eval (lam i) * lam i ^ (j : ℕ) = 0) :
    ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * Q.eval (lam i) * F.eval (lam i) =
      Q.eval theta *
        ((((X - C theta) * F) /ₘ
          Lagrange.nodal Finset.univ lam).eval theta) := by
  let c : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i
  let D : ℝ[X] := Lagrange.nodal Finset.univ lam
  let G : ℝ[X] := (X - C theta) * F
  let U : ℝ[X] := G /ₘ D
  let R : ℝ[X] := G %ₘ D
  let v : Fin 5 → ℝ := fun i ↦ c i * (lam i - theta) * F.eval (lam i)
  have hcne (i : Fin 5) : c i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  have hvmoment : ∀ j : Fin 3,
      ∑ i : Fin 5, v i * lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa [v, c] using hmoment j
  obtain ⟨b, hb⟩ := five_point_annihilator_affine hlam hvmoment
  let a : ℝ := ∑ i : Fin 5, v i * lam i ^ 3
  let L : ℝ[X] := C a * X + C b
  have hGnode (i : Fin 5) : G.eval (lam i) = L.eval (lam i) := by
    have hbi := hb i
    have hbi' : c i * ((lam i - theta) * F.eval (lam i)) =
        c i * (a * lam i + b) := by
      calc
        c i * ((lam i - theta) * F.eval (lam i)) = v i := by
          simp [v]
          ring
        _ = Lagrange.nodalWeight Finset.univ lam i *
            ((∑ j : Fin 5, v j * lam j ^ 3) * lam i + b) := hbi
        _ = c i * (a * lam i + b) := by rfl
    have hcancel : (lam i - theta) * F.eval (lam i) =
        a * lam i + b := by
      rcases mul_eq_mul_left_iff.mp hbi' with h | h
      · exact h
      · exact (hcne i h).elim
    simp [G, L]
    exact hcancel
  have hRnode (i : Fin 5) : R.eval (lam i) = G.eval (lam i) := by
    have hroot : D.eval (lam i) = 0 :=
      Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    simpa [R] using
      (Polynomial.eval₂_modByMonic_eq_self_of_root
        (f := RingHom.id ℝ) (p := G) (q := D) (x := lam i) hroot)
  have hRdegree : R.degree < (5 : WithBot ℕ) := by
    have hraw := Polynomial.degree_modByMonic_lt G
      (Lagrange.nodal_monic
        (s := (Finset.univ : Finset (Fin 5))) (v := lam))
    simpa [R, D, Lagrange.degree_nodal] using hraw
  have hLdegree : L.degree < (5 : WithBot ℕ) := by
    have hnat : L.natDegree < 5 :=
      (Polynomial.natDegree_linear_le (a := a) (b := b)).trans_lt (by omega)
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnat)
  have hRinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin 5))) (v := lam)
    hlam.injOn (by simpa using hRdegree)
  have hLinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin 5))) (v := lam)
    hlam.injOn (by simpa using hLdegree)
  have hRL : R = L := by
    rw [hRinterp, hLinterp]
    congr 1
    funext i
    rw [hRnode i, hGnode i]
  have hdivision : L + D * U = G := by
    have hraw := Polynomial.modByMonic_add_div G D
    simpa [R, hRL] using hraw
  by_cases hnode : ∃ r : Fin 5, theta = lam r
  · obtain ⟨r, hr⟩ := hnode
    subst theta
    let T : ℝ[X] := (Q * L) /ₘ (X - C (lam r))
    have hDroot : D.eval (lam r) = 0 :=
      Lagrange.eval_nodal_at_node (Finset.mem_univ r)
    have hLroot : L.eval (lam r) = 0 := by
      have h := hGnode r
      simpa [G] using h.symm
    have hQLroot : (Q * L).eval (lam r) = 0 := by
      simp [hLroot]
    have hTfactor : (X - C (lam r)) * T = Q * L := by
      exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hQLroot
    have hQLdeg : (Q * L).natDegree ≤ 4 := by
      calc
        (Q * L).natDegree ≤ Q.natDegree + L.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 3 + 1 := Nat.add_le_add hQdeg Polynomial.natDegree_linear_le
        _ = 4 := by norm_num
    have hTdeg : T.natDegree ≤ 3 := by
      dsimp [T]
      rw [Polynomial.natDegree_divByMonic _
        (Polynomial.monic_X_sub_C (lam r)), Polynomial.natDegree_X_sub_C]
      omega
    have hDderiv : D.derivative.eval (lam r) ≠ 0 := by
      have hc := fiveNode_nodalWeight_ne_zero hlam r
      rw [fiveNodeNodalWeight,
        Lagrange.nodalWeight_eq_eval_derivative_nodal
          (Finset.mem_univ r)] at hc
      intro hd
      exact hc (by simpa [D] using hd)
    have hcderiv : c r * D.derivative.eval (lam r) = 1 := by
      dsimp [c, D]
      rw [fiveNodeNodalWeight,
        Lagrange.nodalWeight_eq_eval_derivative_nodal
          (Finset.mem_univ r)]
      exact inv_mul_cancel₀ hDderiv
    have hFroot : F.eval (lam r) =
        D.derivative.eval (lam r) * U.eval (lam r) +
          L.derivative.eval (lam r) := by
      have hderiv := congrArg
        (fun S : ℝ[X] ↦ S.derivative.eval (lam r)) hdivision
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, one_mul] at hderiv
      rw [hDroot, zero_mul, add_zero] at hderiv
      simpa [G, add_comm, add_left_comm, add_assoc] using hderiv.symm
    have hTroot : T.eval (lam r) =
        Q.eval (lam r) * L.derivative.eval (lam r) := by
      have hderiv := congrArg
        (fun S : ℝ[X] ↦ S.derivative.eval (lam r)) hTfactor
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        one_mul] at hderiv
      simpa [hLroot] using hderiv
    have hrootTerm :
        c r * Q.eval (lam r) * F.eval (lam r) -
            Q.eval (lam r) * U.eval (lam r) =
          c r * T.eval (lam r) := by
      rw [hFroot, hTroot]
      calc
        c r * Q.eval (lam r) *
              (D.derivative.eval (lam r) * U.eval (lam r) +
                L.derivative.eval (lam r)) -
              Q.eval (lam r) * U.eval (lam r) =
            (c r * D.derivative.eval (lam r) - 1) *
                Q.eval (lam r) * U.eval (lam r) +
              c r * (Q.eval (lam r) * L.derivative.eval (lam r)) := by ring
        _ = c r * (Q.eval (lam r) * L.derivative.eval (lam r)) := by
          rw [hcderiv]
          ring
    have hnonroot (i : Fin 5) (hir : i ≠ r) :
        Q.eval (lam i) * F.eval (lam i) = T.eval (lam i) := by
      have hgap : lam i - lam r ≠ 0 := by
        exact sub_ne_zero.mpr (hlam.ne hir)
      have hG := hGnode i
      have hT := congrArg (fun S : ℝ[X] ↦ S.eval (lam i)) hTfactor
      simp only [G, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hG hT
      apply mul_left_cancel₀ hgap
      calc
        (lam i - lam r) * (Q.eval (lam i) * F.eval (lam i)) =
            Q.eval (lam i) * ((lam i - lam r) * F.eval (lam i)) := by ring
        _ = Q.eval (lam i) * L.eval (lam i) := by rw [hG]
        _ = (lam i - lam r) * T.eval (lam i) := by
          rw [hT]
    have hsumT : ∑ i : Fin 5, c i * T.eval (lam i) = 0 := by
      simpa [c] using
        fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_three
          hlam hTdeg
    have hsumIdentity :
        (∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i)) -
            Q.eval (lam r) * U.eval (lam r) =
          ∑ i : Fin 5, c i * T.eval (lam i) := by
      calc
        (∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i)) -
              Q.eval (lam r) * U.eval (lam r) =
            (∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i)) -
              ∑ i : Fin 5,
                if i = r then Q.eval (lam r) * U.eval (lam r) else 0 := by
                  simp
        _ = ∑ i : Fin 5,
              (c i * Q.eval (lam i) * F.eval (lam i) -
                if i = r then Q.eval (lam r) * U.eval (lam r) else 0) := by
                  rw [Finset.sum_sub_distrib]
        _ = ∑ i : Fin 5, c i * T.eval (lam i) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hir : i = r
          · subst i
            simpa using hrootTerm
          · simp only [hir, if_false, sub_zero]
            calc
              c i * Q.eval (lam i) * F.eval (lam i) =
                  c i * (Q.eval (lam i) * F.eval (lam i)) := by ring
              _ = c i * T.eval (lam i) := by rw [hnonroot i hir]
    dsimp [c, U, G, D] at hsumIdentity hsumT ⊢
    linarith
  · have hgap : ∀ i : Fin 5, theta ≠ lam i := by
      intro i hi
      exact hnode ⟨i, hi⟩
    have hDne : D.eval theta ≠ 0 :=
      Lagrange.eval_nodal_not_at_node (by intro i _; exact hgap i)
    have hUeval : U.eval theta = -L.eval theta / D.eval theta := by
      have heval := congrArg (fun S : ℝ[X] ↦ S.eval theta) hdivision
      have hzeroG : G.eval theta = 0 := by simp [G]
      simp only [Polynomial.eval_add, Polynomial.eval_mul] at heval
      rw [hzeroG] at heval
      apply (eq_div_iff hDne).2
      linarith
    have hFLnode (i : Fin 5) :
        F.eval (lam i) = L.eval (lam i) / (lam i - theta) := by
      have h := hGnode i
      simp [G] at h
      apply (eq_div_iff (sub_ne_zero.mpr (hgap i).symm)).2
      simpa [mul_comm] using h
    have hQLdeg : (Q * L).natDegree < 5 := by
      calc
        (Q * L).natDegree ≤ Q.natDegree + L.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 3 + 1 := Nat.add_le_add hQdeg Polynomial.natDegree_linear_le
        _ < 5 := by omega
    have hBaryQL :
        ∑ i : Fin 5, c i * (Q * L).eval (lam i) / (lam i - theta) =
          -(Q * L).eval theta / D.eval theta := by
      simpa [c, D] using fiveNode_nodalWeight_eval_div_sub_sum
        hlam hgap (R := Q * L) hQLdeg
    calc
      ∑ i : Fin 5,
          fiveNodeNodalWeight lam i * Q.eval (lam i) * F.eval (lam i) =
          ∑ i : Fin 5,
            c i * (Q * L).eval (lam i) / (lam i - theta) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hFLnode i]
              simp [c]
              ring
      _ = -(Q * L).eval theta / D.eval theta := hBaryQL
      _ = Q.eval theta * U.eval theta := by
        rw [hUeval]
        simp
        ring

/-- Fully regularized scalar identity. THIS statement remains at a retained endpoint. -/
theorem fiveNode_returnedNormalCoefficient_eq_regularizedQuotientResponse
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta C0 : ℝ} (hC0 : C0 ≠ 0)
    {P Q p q : ℝ[X]}
    (hQdeg : Q.natDegree ≤ 3)
    (hqdeg : q.natDegree ≤ 2)
    (hproduct : ∀ i, P.eval (lam i) * Q.eval (lam i) = C0)
    (hmoment : ∀ j : Fin 3,
      ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * (lam i - theta) *
          (P * q + Q * p).eval (lam i) * lam i ^ (j : ℕ) = 0) :
    -C0 * ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * p.eval (lam i) / P.eval (lam i) ^ 2 =
      (-Q.eval theta / C0) *
        ((((X - C theta) * (P * q + Q * p)) /ₘ
          Lagrange.nodal Finset.univ lam).eval theta) := by
  let c : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i
  let F : ℝ[X] := P * q + Q * p
  have hPne (i : Fin 5) : P.eval (lam i) ≠ 0 := by
    intro hzero
    have hi := hproduct i
    rw [hzero, zero_mul] at hi
    exact hC0 hi.symm
  have hqsum : ∑ i : Fin 5, c i * q.eval (lam i) = 0 := by
    simpa [c] using
      fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_two hlam hqdeg
  have hFnode (i : Fin 5) :
      Q.eval (lam i) * F.eval (lam i) =
        C0 * q.eval (lam i) + Q.eval (lam i) ^ 2 * p.eval (lam i) := by
    calc
      Q.eval (lam i) * F.eval (lam i) =
          (P.eval (lam i) * Q.eval (lam i)) * q.eval (lam i) +
            Q.eval (lam i) ^ 2 * p.eval (lam i) := by
              simp [F]
              ring
      _ = _ := by rw [hproduct i]
  have hsumPQ :
      (∑ i : Fin 5, c i * p.eval (lam i) * Q.eval (lam i) ^ 2) =
        ∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i) := by
    calc
      (∑ i : Fin 5, c i * p.eval (lam i) * Q.eval (lam i) ^ 2) =
          (∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i)) -
            C0 * (∑ i : Fin 5, c i * q.eval (lam i)) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _
              linear_combination -c i * hFnode i
      _ = _ := by rw [hqsum, mul_zero, sub_zero]
  have hreciprocal (i : Fin 5) :
      c i * p.eval (lam i) / P.eval (lam i) ^ 2 =
        c i * p.eval (lam i) * Q.eval (lam i) ^ 2 / C0 ^ 2 := by
    have hp := hproduct i
    field_simp [hPne i, hC0]
    rw [← hp]
    ring
  have hsumResponse :
      (∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i)) =
        Q.eval theta *
          ((((X - C theta) * F) /ₘ
            Lagrange.nodal Finset.univ lam).eval theta) := by
    exact fiveNode_regularized_quotientResponse_sum hlam hQdeg
      (by simpa [F, c] using hmoment)
  rw [show (∑ i : Fin 5,
      c i * p.eval (lam i) / P.eval (lam i) ^ 2) =
        (∑ i : Fin 5,
          c i * p.eval (lam i) * Q.eval (lam i) ^ 2) / C0 ^ 2 by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    exact hreciprocal i]
  rw [hsumPQ, hsumResponse]
  dsimp only [c, F]
  field_simp [hC0]

end

end ProofProject
