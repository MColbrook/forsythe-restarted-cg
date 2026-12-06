module

public import RestartedCG.EulerProductEnvelopeStatement
public import RestartedCG.EulerCorrectedStep

@[expose] public section


open NormedSpace

namespace ForsytheCG

private theorem expRealSmulAdd {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (B : A) (s t : ℝ) : exp (s • B) * exp (t • B) = exp ((s+t) • B) := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [add_smul, exp_add_of_commute (((Commute.refl B).smul_left s).smul_right t)]

theorem eulerProductEnvelope : EulerProductEnvelope := by
  intro A _ _ _ _ B steps hSteps V s q
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hCorr (ts : List ℝ) (h : ∀ t ∈ ts, 0 ≤ t ∧ t * ‖B‖ ≤ 1/2) :
      ∃ u : Aˣ, (ts.map fun t ↦ (1 : A) + t • B).prod = (u : A) * exp (ts.sum • B) ∧
        Commute B (u : A) ∧
        ‖(u : A)‖ ≤ Real.exp (2 * (ts.map fun t ↦ (t*‖B‖)^2).sum) ∧
        ‖(↑u⁻¹ : A)‖ ≤ Real.exp (4 * (ts.map fun t ↦ (t*‖B‖)^2).sum) := by
    induction ts with
    | nil => exact ⟨1, by simp, Commute.one_right B, by simp, by simp⟩
    | cons t ts ih =>
      have ht := h t (List.mem_cons_self ..)
      obtain ⟨u₀, hu₀, hc₀, _, _, hn₀, hi₀⟩ := eulerCorrectedStep A B t ht.1 ht.2
      obtain ⟨u₁, hu₁, hc₁, hn₁, hi₁⟩ := ih (fun v hv ↦ h v (List.mem_cons_of_mem t hv))
      have hStep : (1 : A) + t • B = (u₀ : A) * exp (t • B) := by
        rw [hu₀, mul_assoc, smul_neg, ← exp_add_of_commute ((Commute.refl (t • B)).neg_left),
          neg_add_cancel, exp_zero, mul_one]
      have hSwap : Commute (exp (t • B)) (u₁ : A) := (hc₁.smul_left t).exp_left
      refine ⟨u₀*u₁, ?_, hc₀.mul_right hc₁, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, List.sum_cons, Units.val_mul]
        rw [hStep, hu₁, mul_assoc, ← mul_assoc (exp (t • B)), hSwap.eq]
        simp only [mul_assoc, expRealSmulAdd]
      · simp only [List.map_cons, List.sum_cons, Units.val_mul]
        rw [mul_add, Real.exp_add]
        exact (norm_mul_le _ _).trans (mul_le_mul hn₀ hn₁ (norm_nonneg _) (Real.exp_pos _).le)
      · simp only [List.map_cons, List.sum_cons, mul_inv_rev, Units.val_mul]
        rw [mul_add, Real.exp_add, mul_comm]
        exact (norm_mul_le _ _).trans (mul_le_mul hi₁ hi₀ (norm_nonneg _) (Real.exp_pos _).le)
  obtain ⟨u, hV, hComm, hU, hUi⟩ := hCorr steps hSteps
  let W : A := (↑u⁻¹ : A) * exp ((-s) • B)
  have hV' : V = (u : A) * exp (s • B) := hV
  have hSwap : Commute (exp (s • B)) (↑u⁻¹ : A) := (hComm.units_inv_right.smul_left s).exp_left
  have hSwap' : Commute (exp ((-s) • B)) (u : A) := (hComm.smul_left (-s)).exp_left
  have hRight : V * W = 1 := by
    rw [hV']
    change ((u : A) * exp (s • B)) * ((↑u⁻¹ : A) * exp ((-s) • B)) = 1
    calc
      _ = ((u : A) * (↑u⁻¹ : A)) * (exp (s • B) * exp ((-s) • B)) := by
        rw [mul_assoc, ← mul_assoc (exp (s • B)), hSwap.eq]
        simp only [mul_assoc]
      _ = _ := by rw [Units.mul_inv, one_mul, expRealSmulAdd, add_neg_cancel, zero_smul, exp_zero]
  have hLeft : W * V = 1 := by
    rw [hV']
    change ((↑u⁻¹ : A) * exp ((-s) • B)) * ((u : A) * exp (s • B)) = 1
    calc
      _ = ((↑u⁻¹ : A) * (u : A)) * (exp ((-s) • B) * exp (s • B)) := by
        rw [mul_assoc, ← mul_assoc (exp ((-s) • B)), hSwap'.eq]
        simp only [mul_assoc]
      _ = _ := by rw [Units.inv_mul, one_mul, expRealSmulAdd, neg_add_cancel, zero_smul, exp_zero]
  refine ⟨W, hRight, hLeft, fun P ↦ ⟨?_, ?_⟩⟩
  · rw [hV', mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
  · change ‖(↑u⁻¹ : A) * exp ((-s) • B) * P‖ ≤ _
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hUi (norm_nonneg _))

end ForsytheCG
