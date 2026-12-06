module

public import RestartedCG.DualTransportStatement

@[expose] public section


open scoped BigOperators

namespace RestartedCG

open Polynomial


theorem dualWeightTransport : DualWeightTransport := by
  intro D w₀ w₁ w₂ P₀ P₁ K₀ K₁ H₀ H₁ hD hw₀ hw₂ hH₀ hH₁ h₁ h₂ hK₀ hK₁
  have hq : P₀ * P₁ ≠ 0 := by
    intro hzero
    rcases mul_eq_zero.mp hzero with hP₀ | hP₁
    · rw [hP₀, zero_pow (by decide), mul_zero, zero_div] at h₁
      rw [h₁, zero_mul, zero_div] at h₂
      exact hw₂.ne' h₂
    · rw [hP₁, zero_pow (by decide), mul_zero, zero_div] at h₂
      exact hw₂.ne' h₂
  have hprod : (P₀ * P₁) * K₀ = H₁ * K₁ := by
    have h₃ : H₀ * K₀ = D * (w₀ * P₀) := by
      rw [eq_div_iff hD] at hK₀
      linarith only [hK₀]
    have h₄ : H₁ * K₁ = D * (w₁ * P₁) := by
      rw [eq_div_iff hD] at hK₁
      linarith only [hK₁]
    apply mul_left_cancel₀ hH₀.ne'
    rw [h₄, h₁]
    calc
      _ = (P₀ * P₁) * (H₀ * K₀) := by ring
      _ = H₀ * (D * (w₀ * P₀ ^ 2 / H₀ * P₁)) := by
        rw [h₃]
        field_simp
  have hK₁ne : K₁ ≠ 0 := by
    intro hzero
    have hk : K₀ = 0 := by
      rw [hzero, mul_zero] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hq
    rw [hk, mul_zero, zero_div] at hK₀
    exact hq (by rw [(mul_eq_zero.mp hK₀).resolve_left hw₀.ne', zero_mul])
  refine ⟨hprod, ?_⟩
  have hw : w₂ = w₀ * (P₀ * P₁) ^ 2 / (H₀ * H₁) := by
    rw [h₂, h₁]
    field_simp
  have hratio : K₀ / K₁ = H₁ / (P₀ * P₁) := by
    apply (div_eq_div_iff hK₁ne hq).mpr
    linarith only [hprod]
  rw [hratio, hw]
  field_simp [hD, hw₀.ne', hH₀.ne', hH₁.ne', hq]

/-- Leading Lagrange coefficient, expressed using the derivative of the
nodal polynomial rather than the product over the other nodes. -/
private theorem leadingLagrangeMoment {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) (hinj : Set.InjOn x S)
    (F : ℝ[X]) (hF : F.degree < S.card) :
    F.coeff (S.card - 1) =
      ∑ i ∈ S, F.eval (x i) / (Lagrange.nodal S x).derivative.eval (x i) := by
  rw [Lagrange.coeff_eq_sum hinj hF]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal]


theorem finiteOrthogonalDuality.{u} : FiniteOrthogonalDuality.{u} := by
  intro ι _ S x w s P H hinj hs hw hP hsP hH hnorm horth
  dsimp only
  let D := Lagrange.nodal S x
  let A (i : ι) : ℝ := D.derivative.eval (x i)
  let K := Lagrange.interpolate S x (fun i ↦ A i * w i * P.eval (x i) / H)
  have hA (i : ι) (hi : i ∈ S) : A i ≠ 0 := by
    intro hzero
    have hl := Lagrange.nodalWeight_ne_zero hinj hi
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi]
      at hl
    exact hl (by change (A i)⁻¹ = 0; rw [hzero, inv_zero])
  have hK (i : ι) (hi : i ∈ S) :
      K.eval (x i) = A i * w i * P.eval (x i) / H :=
    Lagrange.eval_interpolate_at_node _ hinj hi
  have hout (F : ℝ[X]) (hF : F.degree < S.card) (hm : F.natDegree < S.card - 1) :
      (∑ i ∈ S, F.eval (x i) / A i) = 0 := by
    rw [← leadingLagrangeMoment S x hinj F hF]
    exact coeff_eq_zero_of_natDegree_lt hm
  have htop : (∑ i ∈ S, w i * P.eval (x i) * x i ^ s) = H := by
    have hdeg : (P - X ^ s).degree < (s : WithBot ℕ) := by
      have h1 : P.degree = (s : WithBot ℕ) := by
        rw [degree_eq_natDegree hP.ne_zero, hsP]
      have h2 : (X ^ s : ℝ[X]).degree = (s : WithBot ℕ) := degree_X_pow s
      rw [← h1]
      exact degree_sub_lt_left (h1.trans h2.symm) hP.ne_zero
        (hP.leadingCoeff.trans (monic_X_pow s).leadingCoeff.symm)
    have hzero := horth (P - X ^ s) hdeg
    simp only [eval_sub, eval_pow, eval_X, mul_sub, Finset.sum_sub_distrib] at hzero
    have hnorm' : (∑ i ∈ S, w i * P.eval (x i) * P.eval (x i)) = H := by
      rw [hnorm]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    linarith only [hzero, hnorm']
  have hdegree (j : ℕ) (hj : j ≤ s) (hk : K.natDegree ≤ S.card - 1 - j) :
      (X ^ j * K).degree < (S.card : WithBot ℕ) := by
    apply degree_le_natDegree.trans_lt
    have hnd : (X ^ j * K).natDegree ≤ (X ^ j : ℝ[X]).natDegree + K.natDegree :=
      natDegree_mul_le
    rw [natDegree_X_pow] at hnd
    have hklt : (X ^ j * K).natDegree < S.card := by omega
    exact WithBot.coe_lt_coe.mpr hklt
  have hcoeff (j : ℕ) (hj : j ≤ s) (hk : K.natDegree ≤ S.card - 1 - j) :
      K.coeff (S.card - 1 - j) =
        (∑ i ∈ S, w i * P.eval (x i) * x i ^ j) / H := by
    have hC := leadingLagrangeMoment S x hinj (X ^ j * K) (hdegree j hj hk)
    rw [coeff_X_pow_mul', if_pos (by omega)] at hC
    rw [hC, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [eval_mul, eval_pow, eval_X, hK i hi]
    change x i ^ j * (A i * w i * P.eval (x i) / H) / A i = _
    field_simp [hA i hi, hH.ne']
  have hbound (j : ℕ) (hj : j ≤ s) : K.natDegree ≤ S.card - 1 - j := by
    induction j with
    | zero =>
      by_cases hK0 : K = 0
      · simp [hK0]
      · have h := Lagrange.degree_interpolate_lt
          (fun i ↦ A i * w i * P.eval (x i) / H) hinj
        have hn : K.natDegree < S.card := (natDegree_lt_iff_degree_lt hK0).mpr h
        omega
    | succ j ih =>
      have hprev := ih (by omega)
      have hjlt : j < s := by omega
      have hX : (X ^ j : ℝ[X]).degree < (s : WithBot ℕ) := by
        rw [degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hjlt
      have hzero := horth (X ^ j) hX
      simp only [eval_pow, eval_X] at hzero
      have hC := hcoeff j (by omega) hprev
      rw [hzero, zero_div] at hC
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      by_cases hn' : n = S.card - 1 - j
      · rw [hn', hC]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hd : K.natDegree ≤ S.card - s - 1 := by
    have hk := hbound s le_rfl
    omega
  have h1 : K.coeff (S.card - s - 1) = 1 := by
    rw [show S.card - s - 1 = S.card - 1 - s by omega,
      hcoeff s le_rfl (hbound s le_rfl), htop, div_self hH.ne']
  refine ⟨K, monic_of_natDegree_le_of_coeff_eq_one _ hd h1,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [h1]; exact one_ne_zero), ?_, ?_⟩
  · intro i hi
    rw [hK i hi]
    change w i * P.eval (x i) = H * (A i * w i * P.eval (x i) / H) / A i
    field_simp [hA i hi, hH.ne']
  · intro F hF
    by_cases hF0 : F = 0
    · simp [hF0]
    have hnd : F.natDegree < S.card - s - 1 := by
      rw [degree_eq_natDegree hF0] at hF
      exact WithBot.coe_lt_coe.mp hF
    have hprod : (P * F).natDegree < S.card - 1 := by
      have hp : (P * F).natDegree ≤ P.natDegree + F.natDegree := natDegree_mul_le
      omega
    have hlt : (P * F).natDegree < S.card := by omega
    have hdeg : (P * F).degree < (S.card : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
    calc
      _ = (∑ i ∈ S, (P * F).eval (x i) / A i) / H := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hK i hi, eval_mul]
        change (A i ^ 2 * w i)⁻¹ * (A i * w i * P.eval (x i) / H) *
          F.eval (x i) = _
        field_simp [hA i hi, (hw i hi).ne', hH.ne']
      _ = 0 := by rw [hout (P * F) hdeg hprod, zero_div]

end RestartedCG
