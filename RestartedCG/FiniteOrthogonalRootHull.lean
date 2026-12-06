module

public import RestartedCG.FiniteOrthogonalRootHullStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

theorem finiteOrthogonalRootHull : FiniteOrthogonalRootHull := by
  classical
  intro S w K d a b r hK hd hw hOrth hbound hr
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hqne : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    exact hK.monic.ne_zero hq
  have hqd : q.natDegree < d := by
    have hk := hK.natDegree_eq
    rw [hq, natDegree_mul (monic_X_sub_C r).ne_zero hqne, natDegree_X_sub_C] at hk
    omega
  have exists_nonzero : ∃ x ∈ S, q.eval x ≠ 0 := by
    by_contra! hz
    have hds : q.degree < (S.card : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hqd.trans hd))
    apply hqne
    calc
      q = Lagrange.interpolate S id 0 :=
        Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ h ↦ h) hds hz
      _ = 0 := map_zero _
  obtain ⟨x, hx, hxq⟩ := exists_nonzero
  let f (x : ℝ) := w x * (q.eval x) ^ 2
  have hf (x : ℝ) (hx : x ∈ S) : 0 ≤ f x := mul_nonneg (hw x hx).le (sq_nonneg _)
  have hfx : 0 < f x := mul_pos (hw x hx) (sq_pos_of_ne_zero hxq)
  have hsum : 0 < ∑ x ∈ S, f x :=
    hfx.trans_le (Finset.single_le_sum (fun x hx ↦ hf x hx) hx)
  have hEq : (∑ x ∈ S, f x * x) = r * (∑ x ∈ S, f x) := by
    have hCentered : (∑ x ∈ S, f x * (x - r)) = 0 := by
      rw [← hOrth q hqd]
      apply Finset.sum_congr rfl
      intro x _
      simp only [hq, eval_mul, eval_sub, eval_X, eval_C, f]
      ring
    simp only [mul_sub, Finset.sum_sub_distrib] at hCentered
    rw [Finset.mul_sum]
    simpa only [mul_comm r] using sub_eq_zero.mp hCentered
  constructor
  · apply le_of_mul_le_mul_right _ hsum
    rw [← hEq, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦
      by simpa only [mul_comm a] using mul_le_mul_of_nonneg_left (hbound x hx).1 (hf x hx)
  · apply le_of_mul_le_mul_right _ hsum
    rw [← hEq, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦
      by simpa only [mul_comm b] using mul_le_mul_of_nonneg_left (hbound x hx).2 (hf x hx)

end RestartedCG
