module

public import RestartedCG.FiveNodeTaylorStatement
public import Mathlib.Tactic

@[expose] public section


open Finset

namespace RestartedCG

private theorem logOneAddQuadratic (u d : ℝ) (hu : |u| ≤ d) (hd : d ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * d ^ 2 := by
  have hUn : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hUn 1
  simp only [sum_range_one, Nat.reduceAdd, pow_one, Nat.cast_zero, zero_add, div_one, sub_neg_eq_add,
    abs_neg] at h
  have hEq : -u + Real.log (1 + u) = Real.log (1 + u) - u := by ring
  rw [hEq] at h
  apply h.trans
  have hp : 0 < 1 - |u| := by linarith
  apply (div_le_iff₀ hp).2
  have hs : |u| ^ 2 ≤ d ^ 2 := by gcongr
  have hDen : 1 ≤ 2 * (1 - |u|) := by linarith
  nlinarith only [hs, mul_le_mul_of_nonneg_right hDen (sq_nonneg d)]

theorem fiveNodeTaylorCancellation : FiveNodeTaylorCancellation := by
  intro S a b α h g d q Q hh hd hd₁ hQg hQs hg hS hDer hRep
  let v (x : ℝ) := (q x - Q x) / h
  let ell (x : ℝ) := Real.log (q x / Q x)
  have hValue (x : ℝ) (hQx : Q x = h) : q x / Q x = 1 + v x := by
    dsimp only [v]
    rw [hQx, sub_div, div_self hh.ne']
    ring
  have hExt : |Real.log (|q g| / h) + v g| ≤ 2 * d ^ 2 := by
    have hv : -d ≤ v g := (abs_le.1 hg).1
    have hv' : v g ≤ d := (abs_le.1 hg).2
    have hq : q g < 0 := by
      have hLe := (div_le_iff₀ hh).1 hv'
      rw [hQg] at hLe
      have hcap := mul_le_mul_of_nonneg_right hd₁ hh.le
      linarith only [hLe, hcap, hh]
    have hRel : |q g| / h = 1 + (-v g) := by
      dsimp only [v]
      rw [abs_of_neg hq, hQg, sub_div, neg_div, neg_div, div_self hh.ne']
      ring
    rw [hRel, ← sub_neg_eq_add]
    exact logOneAddQuadratic (-v g) d (by rwa [abs_neg]) hd₁
  have hValBound (x : ℝ) (hx : x ∈ S) : |ell x - v x| ≤ 2 * d ^ 2 := by
    dsimp only [ell]
    rw [hValue x (hQs x hx)]
    exact logOneAddQuadratic (v x) d (hS x hx) hd₁
  have hDerBound : |b * (deriv ell α - deriv v α)| ≤ |b| * (2 * d ^ 2) := by
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨hQα, ha, hQ', q₁, hq', hq₁⟩ := hDer hb
    have hv₀ : -(1 / 2 : ℝ) ≤ v α := by linarith [(abs_le.1 ha).1]
    have hu : 1 / 2 ≤ 1 + v α := by linarith
    have hQu : q α / Q α = 1 + v α := hValue α hQα
    have hα : q α / Q α ≠ 0 := by rw [hQu]; linarith
    have hW := hq'.fun_div hQ' (by simpa only [hQα] using hh.ne')
    rw [hQα, mul_zero, sub_zero, show q₁ * h / h ^ 2 = q₁ / h by field_simp [hh.ne']] at hW
    have hv' : HasDerivAt v (q₁ / h) α := by
      simpa only [v, sub_zero] using (hq'.fun_sub hQ').div_const h
    have hL : HasDerivAt ell ((q₁ / h) / (q α / Q α)) α := hW.log hα
    have hInv : |(1 + v α)⁻¹| ≤ 2 := by
      rw [abs_of_pos (by positivity : 0 < (1 + v α)⁻¹), ← one_div]
      apply (div_le_iff₀ (show 0 < 1 + v α by linarith)).2
      linarith
    have hAlg : (q₁ / h) / (1 + v α) - q₁ / h =
        -(q₁ / h) * v α * (1 + v α)⁻¹ := by
      field_simp [show 1 + v α ≠ 0 by linarith]
      <;> ring
    rw [abs_mul, hL.deriv, hv'.deriv, hQu, hAlg, abs_mul, abs_mul, abs_neg]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
    calc
      _ ≤ d * d * 2 := mul_le_mul (mul_le_mul hq₁ ha (abs_nonneg _) hd) hInv (abs_nonneg _)
        (mul_nonneg hd hd)
      _ = _ := by ring
  have hRep' : (∑ x ∈ S, a x * v x) + b * deriv v α = v g := hRep
  change |Real.log (|q g| / h) + ((∑ x ∈ S, a x * ell x) + b * deriv ell α)| ≤ _
  have hId : Real.log (|q g| / h) + ((∑ x ∈ S, a x * ell x) + b * deriv ell α) =
      (Real.log (|q g| / h) + v g) +
        ((∑ x ∈ S, a x * (ell x - v x)) + b * (deriv ell α - deriv v α)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith only [hRep']
  rw [hId]
  have hSum : |∑ x ∈ S, a x * (ell x - v x)| ≤ (∑ x ∈ S, |a x|) * (2 * d ^ 2) := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hValBound x hx) (abs_nonneg _))
  calc
    _ ≤ |Real.log (|q g| / h) + v g| +
        (|∑ x ∈ S, a x * (ell x - v x)| + |b * (deriv ell α - deriv v α)|) :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ 2 * d ^ 2 + ((∑ x ∈ S, |a x|) * (2 * d ^ 2) + |b| * (2 * d ^ 2)) :=
      add_le_add hExt (add_le_add hSum hDerBound)
    _ = _ := by ring

end RestartedCG
