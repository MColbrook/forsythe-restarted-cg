module

public import RestartedCG.FiveNodePotentialErrorStatement
public import RestartedCG.FiveNodeInterpolant
public import RestartedCG.FiveNodeTaylor
public import Mathlib.Tactic

@[expose] public section


open Polynomial Filter Finset
open scoped Topology

namespace RestartedCG

private noncomputable def monomialSum (x : ℝ) := ∑ i ∈ range 6, |x| ^ i

private theorem coefficientEvaluationBound (p : ℝ[X]) (B : ℝ) (hp : p.natDegree ≤ 5)
    (hB : ∀ i, |p.coeff i| ≤ B) (x : ℝ) : |p.eval x| ≤ B * monomialSum x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), monomialSum, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hB i) (pow_nonneg (abs_nonneg _) _)

private theorem coefficientDerivativeBound (p : ℝ[X]) (B : ℝ) (hB₀ : 0 ≤ B)
    (hp : p.natDegree ≤ 5) (hB : ∀ i, |p.coeff i| ≤ B) (x : ℝ) :
    |p.derivative.eval x| ≤ 6 * B * monomialSum x := by
  apply coefficientEvaluationBound p.derivative (6 * B) ((natDegree_derivative_le _).trans (by omega))
  intro i
  by_cases hi : i < 5
  · rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ) + 1)]
    have hCap : (i : ℝ) + 1 ≤ 6 := by
      have hh : (i : ℝ) < 5 := by exact_mod_cast hi
      linarith
    calc
      _ ≤ B * 6 := mul_le_mul (hB _) hCap (by positivity) hB₀
      _ = _ := mul_comm _ _
  · rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (show p.natDegree < i + 1 by omega), zero_mul,
      abs_zero]
    positivity

theorem fiveNodePotentialError : FiveNodePotentialError := by
  classical
  intro J α g h M Q q H hJ hh hM hQg hQn hQ' hH hcoeff
  obtain ⟨I, S, a, b, hS, hb, hI, hRep⟩ := fiveNodeInterpolant J α g hJ
  let A := monomialSum g + (∑ x ∈ S, monomialSum x) + 6 * monomialSum α
  let B := M * A / h
  let C := 2 * (1 + (∑ x ∈ S, |a x|) + |b|) * B ^ 2
  have hn (x : ℝ) : 0 ≤ monomialSum x := Finset.sum_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) i
  have hαn : 0 ≤ 6 * monomialSum α := mul_nonneg (by norm_num) (hn α)
  have hA : 0 ≤ A := add_nonneg (add_nonneg (hn g) (Finset.sum_nonneg fun x _ ↦ hn x)) hαn
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hM hA) hh.le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hAg : monomialSum g ≤ A := by
    dsimp only [A]
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ hn x)).trans
      (le_add_of_nonneg_right hαn)
  have hAx (x : ℝ) (hx : x ∈ S) : monomialSum x ≤ A := by
    have hs := Finset.single_le_sum (f := monomialSum) (fun j _ ↦ hn j) hx
    exact hs.trans ((le_add_of_nonneg_left (hn g)).trans (le_add_of_nonneg_right hαn))
  have hAα : 6 * monomialSum α ≤ A := by
    exact le_add_of_nonneg_left (add_nonneg (hn g) (Finset.sum_nonneg fun x _ ↦ hn x))
  have hConst : (∑ x ∈ S, a x) = 1 := by
    have h := (hI (1 : ℝ[X]).eval).2.2.2
    rw [hRep 1 (by simp)] at h
    simpa only [fiveNodeJetFunctional, eval_one, mul_one, deriv_const, mul_zero, add_zero] using h.symm
  refine ⟨I, a, b, C, hC, hS ▸ hConst, fun f ↦ ?_, ?_⟩
  · have hf := hI f
    rw [hS] at hf
    exact hf
  · have hδ : Tendsto (fun k ↦ B * (h - H k)) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using (hH.const_sub h).const_mul B
    filter_upwards [hcoeff, hδ.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk hsmall
    obtain ⟨hkH, hkDeg, hkCoeff⟩ := hk
    let δ := h - H k
    let v := q k - Q
    let d := B * δ
    have hδ₀ : 0 ≤ δ := sub_nonneg.mpr hkH
    have hd : 0 ≤ d := mul_nonneg hB hδ₀
    have hE (x : ℝ) (hx : monomialSum x ≤ A) : |((q k).eval x - Q.eval x) / h| ≤ d := by
      rw [← eval_sub, abs_div, abs_of_pos hh]
      apply (div_le_iff₀ hh).2
      have h1 := coefficientEvaluationBound v (M * δ) hkDeg hkCoeff x
      have h2 := mul_le_mul_of_nonneg_left hx (mul_nonneg hM hδ₀)
      have hEq : M * δ * A = d * h := by dsimp only [d, B]; field_simp [hh.ne']
      exact h1.trans (h2.trans_eq hEq)
    have hD (ha : α ∈ J) : |(q k).derivative.eval α / h| ≤ d := by
      rw [abs_div, abs_of_pos hh]
      apply (div_le_iff₀ hh).2
      have h1 := coefficientDerivativeBound v (M * δ) (mul_nonneg hM hδ₀) hkDeg hkCoeff α
      have h2 : 6 * (M * δ) * monomialSum α ≤ d * h := by
        calc
          _ = M * δ * (6 * monomialSum α) := by ring
          _ ≤ M * δ * A := mul_le_mul_of_nonneg_left hAα (mul_nonneg hM hδ₀)
          _ = _ := by dsimp only [d, B]; field_simp [hh.ne']
      have heq : v.derivative.eval α = (q k).derivative.eval α := by
        simp only [v, derivative_sub, eval_sub, hQ' ha, sub_zero]
      rw [← heq]
      exact h1.trans h2
    let p := Polynomial.C (h⁻¹) * v
    have hpDeg : p.natDegree ≤ 5 := (natDegree_C_mul_le _ _).trans hkDeg
    have hpEval (x : ℝ) : p.eval x = ((q k).eval x - Q.eval x) / h := by
      simp only [p, v, eval_mul, eval_C, eval_sub, div_eq_mul_inv]
      ring
    have hRepro : fiveNodeJetFunctional S a b α (fun x ↦ ((q k).eval x - Q.eval x) / h) =
        ((q k).eval g - Q.eval g) / h := by
      have hf : (fun x ↦ ((q k).eval x - Q.eval x) / h) = p.eval := funext fun x ↦ (hpEval x).symm
      rw [hf, ← (hI p.eval).2.2.2, hRep p hpDeg]
      exact hpEval g
    have hTaylor := fiveNodeTaylorCancellation S a b α h g d (q k).eval Q.eval hh hd hsmall hQg
      (fun x hx ↦ hQn x (hS ▸ hx)) (hE g hAg) (fun x hx ↦ hE x (hAx x hx)) (fun hne ↦ by
        have ha : α ∈ J := by by_contra hn; exact hne (hb hn)
        have hs : α ∈ S := hS.symm ▸ mem_insert_self α J
        refine ⟨hQn α (mem_insert_self α J), hE α (hAx α hs), ?_, (q k).derivative.eval α,
          (q k).hasDerivAt α, hD ha⟩
        simpa only [hQ' ha] using Q.hasDerivAt α) hRepro
    have hFun : (fun f ↦ (I f).eval g) = fiveNodeJetFunctional S a b α := funext fun f ↦ (hI f).2.2.2
    rw [hFun]
    apply hTaylor.trans_eq
    dsimp only [C, d, δ]
    ring

end RestartedCG
