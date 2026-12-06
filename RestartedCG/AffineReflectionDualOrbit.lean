module

public import RestartedCG.AffineReflectionDualOrbitStatement
public import RestartedCG.AffineReflectionPolynomials

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

private theorem degreeSign_sq (d : ℕ) : (((-1 : ℝ) ^ d) ^ (2 : ℕ)) = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem degreeSign_cancel (d : ℕ) : ((-1 : ℝ) ^ d) * ((-1 : ℝ) ^ d) = 1 := by
  simpa only [pow_two] using degreeSign_sq d

theorem reflectedPolynomial_sameDegree_mul (c : ℝ) (d : ℕ) (P Q : ℝ[X]) :
    reflectedPolynomial c d P * reflectedPolynomial c d Q = (P * Q).comp (C c - X) := by
  apply Polynomial.funext
  intro x
  simp only [eval_mul, reflectedPolynomial_eval, eval_comp, reflectedNode, eval_sub, eval_C, eval_X]
  linear_combination
    P.eval (c - x) * Q.eval (c - x) * degreeSign_cancel d

set_option maxHeartbeats 3000000 in
theorem affineReflectionDualOrbit : AffineReflectionDualOrbit := by
  classical
  intro c S s d w ν P K H hCard h
  obtain ⟨hDeg, _, hEval, hNodal, hDeriv⟩ := affineReflectionPolynomials
  let X' := reflectedNodes c S
  let D := Lagrange.nodal S id
  let D' := Lagrange.nodal X' id
  have hDirection : (-1 : ℝ) ^ (S.card + 1) = (-1) ^ s * (-1) ^ d := by
    rw [hCard, show s + d + 1 + 1 = s + d + 2 by omega, pow_add, pow_add]
    norm_num
  have hD (x : ℝ) : D'.derivative.eval (reflectedNode c x) =
      (-1 : ℝ) ^ s * (-1 : ℝ) ^ d * D.derivative.eval x := by
    rw [show D'.derivative.eval (reflectedNode c x) = (-1 : ℝ) ^ (S.card + 1) * D.derivative.eval x from hDeriv c x S,
      hDirection]
  have hMem (x : ℝ) (hx : x ∈ X') : ∃ y ∈ S, reflectedNode c y = x :=
    Finset.mem_image.mp hx
  have hSquare (m : ℕ) (x : ℝ) : (((-1 : ℝ) ^ m * x) ^ (2 : ℕ)) = x ^ 2 := by
    rw [mul_pow, degreeSign_sq, one_mul]
  have hInv (m : ℕ) : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m := by rw [← inv_pow]; norm_num
  constructor
  · intro n q hq
    let q₀ := q.comp (C c - X)
    have hq₀ : q₀.natDegree < d := by
      have hDq := hDeg c 0 q
      simpa only [reflectedPolynomial, pow_zero, map_one, one_mul, q₀] using hDq.trans_lt hq
    change (∑ x ∈ S.image (reflectedNode c), ν n (reflectedNode c x) * (reflectedPolynomial c d (K n) * q).eval x) = 0
    rw [Finset.sum_image (fun _ _ _ _ h ↦ reflectedNode_injective c h)]
    calc
      _ = (-1 : ℝ) ^ d * (∑ x ∈ S, ν n x * (K n * q₀).eval x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [eval_mul, hEval, reflectedNode_involutive c x, q₀, eval_comp, eval_sub, eval_X, eval_C]
        change ν n x * ((-1 : ℝ) ^ d * (K n).eval x * q.eval (reflectedNode c x)) =
          (-1 : ℝ) ^ d * (ν n x * ((K n).eval x * q.eval (reflectedNode c x)))
        ring
      _ = 0 := by rw [h.orthogonal n q₀ hq₀, mul_zero]
  · intro n x hx
    obtain ⟨y, hy, rfl⟩ := hMem x hx
    change w n (reflectedNode c (reflectedNode c y)) * (reflectedPolynomial c s (P n)).eval (reflectedNode c y) =
      H n * (reflectedPolynomial c d (K n)).eval (reflectedNode c y) / D'.derivative.eval (reflectedNode c y)
    simp only [reflectedNode_involutive c y, hEval, hD]
    calc
      _ = (-1 : ℝ) ^ s * (w n y * (P n).eval y) := by ring
      _ = (-1 : ℝ) ^ s * (H n * (K n).eval y / D.derivative.eval y) := by rw [h.primal_nodal n y hy]
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev, hInv]
        linear_combination -(H n * (K n).eval y * (D.derivative.eval y)⁻¹ * (-1 : ℝ) ^ s) *
          degreeSign_cancel d
  · intro n x hx
    obtain ⟨y, hy, rfl⟩ := hMem x hx
    change ν n (reflectedNode c (reflectedNode c y)) * (reflectedPolynomial c d (K n)).eval (reflectedNode c y) =
      (reflectedPolynomial c s (P n)).eval (reflectedNode c y) / (H n * D'.derivative.eval (reflectedNode c y))
    simp only [reflectedNode_involutive c y, hEval, hD]
    calc
      _ = (-1 : ℝ) ^ d * (ν n y * (K n).eval y) := by ring
      _ = (-1 : ℝ) ^ d * ((P n).eval y / (H n * D.derivative.eval y)) := by rw [h.dual_nodal n y hy]
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev, hInv]
        linear_combination -((P n).eval y * (H n)⁻¹ * (D.derivative.eval y)⁻¹ * (-1 : ℝ) ^ d) *
          degreeSign_cancel s
  · intro n x hx
    obtain ⟨y, hy, rfl⟩ := hMem x hx
    simpa only [reflectedNode_involutive c y, hEval, hSquare] using h.primal_update n y hy
  · intro n x hx
    obtain ⟨y, hy, rfl⟩ := hMem x hx
    simp only [hEval, reflectedPolynomial_sameDegree_mul, eval_comp, eval_sub, eval_C, eval_X]
    change (-1 : ℝ) ^ d * (K (n + 1)).eval y =
      (P n * P (n + 1)).eval (reflectedNode c (reflectedNode c y)) * ((-1 : ℝ) ^ d * (K n).eval y) / H (n + 1)
    rw [reflectedNode_involutive c y, h.dual_update n y hy]
    ring
  · intro n x hx
    obtain ⟨y, hy, rfl⟩ := hMem x hx
    simpa only [reflectedNode_involutive c y, hEval, hSquare] using h.dual_transport n y hy

theorem fiveNodeReflectedProductIdentity : FiveNodeReflectedProductIdentity := by
  classical
  intro c α h J A Pe Po hJ hPoly hExt Pe' Po'
  obtain ⟨_, _, _, hNodal, _⟩ := affineReflectionPolynomials
  constructor
  · apply Polynomial.funext
    intro x
    have hComp := congrArg (Polynomial.eval (reflectedNode c x)) hPoly
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hComp
    have hN : (Lagrange.nodal (reflectedNodes c J) id).eval x =
        -(Lagrange.nodal J id).eval (reflectedNode c x) := by
      rw [hNodal, reflectedPolynomial_eval, hJ]
      norm_num
    simp only [Pe', Po', reflectedPolynomial_sameDegree_mul, eval_sub, eval_comp, eval_C,
      eval_mul, eval_X, hN]
    change Pe.eval (reflectedNode c x) * Po.eval (reflectedNode c x) - h =
      -(Lagrange.nodal J id).eval (reflectedNode c x) * (x - reflectedNode c α)
    rw [hComp]
    simp only [reflectedNode]
    ring
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [Pe', Po', reflectedPolynomial_sameDegree_mul, eval_comp, eval_sub, eval_X, eval_C]
    change (Pe * Po).eval (reflectedNode c (reflectedNode c y)) = -h
    rw [reflectedNode_involutive c y]
    exact hExt y hy

end RestartedCG
