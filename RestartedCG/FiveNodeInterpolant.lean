module

public import RestartedCG.FiveNodeInterpolantStatement
public import RestartedCG.FiveNodeHermite
public import Mathlib.Tactic

@[expose] public section


open Polynomial Finset

namespace RestartedCG

theorem fiveNodeInterpolant : FiveNodeInterpolant := by
  classical
  intro J α g hJ
  have hId (S : Finset ℝ) : Set.InjOn id (S : Set ℝ) := Function.injective_id.injOn
  by_cases hα : α ∈ J
  · let D : ℝ[X] := Lagrange.nodal J id
    let d := D.derivative.eval α
    have hd : d ≠ 0 := by
      dsimp only [d, D]
      rw [show (Lagrange.nodal J id).derivative.eval α = (Lagrange.nodal (J.erase α) id).eval α from
        Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hα]
      exact Lagrange.eval_nodal_not_at_node (fun i hi ↦ (mem_erase.mp hi).1.symm)
    let L := Lagrange.interpolate J id
    let I (f : ℝ → ℝ) := L f + C ((deriv f α - (L f).derivative.eval α) / d) * D
    let b := D.eval g / d
    let a (x : ℝ) := (Lagrange.basis J id x).eval g - b * (Lagrange.basis J id x).derivative.eval α
    have hCard : D.natDegree = 5 := (Lagrange.natDegree_nodal (s := J) (v := id)).trans hJ
    have hDeg (f : ℝ → ℝ) : (I f).natDegree ≤ 5 := by
      apply (natDegree_add_le _ _).trans (max_le _ _)
      · apply natDegree_le_of_degree_le
        simpa only [hJ] using (Lagrange.degree_interpolate_lt f (hId J)).le
      · exact (natDegree_C_mul_le _ _).trans hCard.le
    have hVal (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ J) : (I f).eval x = f x := by
      have hxD : D.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
      have hxL : (L f).eval x = f x := Lagrange.eval_interpolate_at_node f (hId J) hx
      simp only [I, eval_add, eval_mul, eval_C, hxD, hxL, mul_zero, add_zero]
    have hDer (f : ℝ → ℝ) : (I f).derivative.eval α = deriv f α := by
      simp only [I, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add,
        eval_mul, eval_C]
      change (L f).derivative.eval α + (deriv f α - (L f).derivative.eval α) / d * d = deriv f α
      rw [div_mul_cancel₀ _ hd]
      ring
    have hEval (f : ℝ → ℝ) : (I f).eval g = fiveNodeJetFunctional J a b α f := by
      simp only [I, fiveNodeJetFunctional, a, L, Lagrange.interpolate_apply, eval_add, eval_mul, eval_C,
        derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add, eval_finsetSum,
        sub_mul, Finset.sum_sub_distrib]
      have hs : ∑ x ∈ J, b * (Lagrange.basis J id x).derivative.eval α * f x =
          b * ∑ x ∈ J, f x * (Lagrange.basis J id x).derivative.eval α := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hs' : ∑ x ∈ J, (Lagrange.basis J id x).eval g * f x =
          ∑ x ∈ J, f x * (Lagrange.basis J id x).eval g := by
        exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [hs, hs']
      dsimp only [b]
      ring
    refine ⟨I, J, a, b, (insert_eq_of_mem hα).symm, fun h ↦ (h hα).elim,
      fun f ↦ ⟨hDeg f, hVal f, fun _ ↦ hDer f, hEval f⟩, ?_⟩
    intro P hP
    have hΔ : (I P.eval - P).natDegree ≤ J.card := by
      rw [hJ]
      exact (natDegree_sub_le _ _).trans (max_le (hDeg _) hP)
    obtain ⟨c, hc⟩ := eq_constant_mul_nodal J (I P.eval - P) hΔ (fun x hx ↦ by
      rw [eval_sub, hVal P.eval x hx, sub_self])
    have hzero : c * d = 0 := by
      have hc' := congrArg (fun p : ℝ[X] ↦ p.derivative.eval α) hc
      change (I P.eval - P).derivative.eval α = (C c * D).derivative.eval α at hc'
      rw [derivative_sub, eval_sub, hDer, (P.hasDerivAt α).deriv, sub_self,
        derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C] at hc'
      exact hc'.symm
    have hc₀ : c = 0 := (mul_eq_zero.mp hzero).resolve_right hd
    apply sub_eq_zero.mp
    rw [hc, hc₀, map_zero, zero_mul]
  · let S := insert α J
    let I := Lagrange.interpolate S id
    let a (x : ℝ) := (Lagrange.basis S id x).eval g
    have hS : S.card = 6 := by change (insert α J).card = 6; rw [card_insert_of_notMem hα, hJ]
    have hDeg (f : ℝ → ℝ) : (I f).natDegree ≤ 5 := by
      by_cases h : I f = 0
      · simp [h]
      · have hlt : (I f).degree < (6 : ℕ) := by
          simpa only [hS] using Lagrange.degree_interpolate_lt f (hId S)
        exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr hlt)
    refine ⟨I, S, a, 0, rfl, fun _ ↦ rfl, fun f ↦ ⟨hDeg f, ?_, fun h ↦ (hα h).elim, ?_⟩, ?_⟩
    · exact fun x hx ↦ Lagrange.eval_interpolate_at_node f (hId S) hx
    · simp only [I, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
        fiveNodeJetFunctional, zero_mul, mul_zero, add_zero, a, mul_comm]
    · intro P hP
      apply Eq.symm
      apply Lagrange.eq_interpolate (hId S)
      simpa only [hS] using lt_of_le_of_lt (degree_le_of_natDegree_le hP) (by norm_num)

end RestartedCG
