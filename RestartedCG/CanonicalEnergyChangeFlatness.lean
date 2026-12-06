module

public import RestartedCG.CanonicalEnergyChangeFlatnessStatement

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

theorem canonicalSignedVariance.{u} : CanonicalSignedVariance.{u} := by
  intro ι _ s lam w T H P hd hH
  let q (i : ι) := (P w).eval (lam i) * (P (T w)).eval (lam i)
  have hOrth : (∑ i, w i * (P w).eval (lam i) *
      ((P (T w)).eval (lam i) - (P w).eval (lam i))) = 0 := by
    simp_rw [P, canonicalMonicPolynomial_eval, generalMonicEval_sub]
    exact generalMonic_orthogonal_lowerPolynomial
      (generalMonicCoefficients_orthogonal s lam w hd)
      (generalMonicCoefficients s lam (T w) - generalMonicCoefficients s lam w)
  have hFirst : (∑ i, w i * q i) = H w := by
    calc
      _ = H w + ∑ i, w i * (P w).eval (lam i) *
          ((P (T w)).eval (lam i) - (P w).eval (lam i)) := by
        dsimp only [H, canonicalMonicEnergy]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [q]
        ring
      _ = _ := by rw [hOrth, add_zero]
  have hSecond : (∑ i, w i * q i ^ 2) = H w * H (T w) := by
    change (∑ i, w i * q i ^ 2) = H w * ∑ i, T w i * (P (T w)).eval (lam i) ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w i * ((P w).eval (lam i) * (P (T w)).eval (lam i)) ^ 2 =
      H w * (w i * (P w).eval (lam i) ^ 2 / H w * (P (T w)).eval (lam i) ^ 2)
    field_simp [hH]
  change (∑ i, w i * (q i - H (T w)) ^ 2) = _
  calc
    _ = (∑ i, w i * q i ^ 2) - (2 * H (T w)) * (∑ i, w i * q i) +
        (H (T w)) ^ 2 * (∑ i, w i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hFirst, hSecond]; ring

theorem canonicalEnergyChangeFlatness.{u} : CanonicalEnergyChangeFlatness.{u} := by
  intro ι _ s lam w T H P hd₀ hd₁ hH₀ hH₁ hProduct
  let Q (v : ι → ℝ) (i : ι) := (P v).eval (lam i) * (P (T v)).eval (lam i) - H (T v)
  let I (v : ι → ℝ) := ∑ i, v i * Q v i ^ 2
  have hT : AnalyticAt ℝ T w := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀
  have hH : AnalyticAt ℝ H w := analyticAt_canonicalMonicEnergy s lam hd₀
  have hHT : AnalyticAt ℝ (H ∘ T) w :=
    (analyticAt_canonicalMonicEnergy s lam hd₁).comp hT
  have hP (i : ι) : AnalyticAt ℝ (fun v ↦ (P v).eval (lam i)) w :=
    analyticAt_canonicalMonicPolynomial_eval s lam hd₀ (lam i)
  have hPT (i : ι) : AnalyticAt ℝ (fun v ↦ (P (T v)).eval (lam i)) w :=
    (analyticAt_canonicalMonicPolynomial_eval s lam hd₁ (lam i)).comp hT
  have hQ (i : ι) : AnalyticAt ℝ (fun v ↦ Q v i) w :=
    ((hP i).mul (hPT i)).sub hHT
  have hQw (i : ι) : Q w i = 0 := sub_eq_zero.mpr (hProduct i)
  have hI : HasFDerivAt I (0 : (ι → ℝ) →L[ℝ] ℝ) w := by
    have hterm (i : ι) : HasFDerivAt (fun v ↦ v i * Q v i ^ 2) (0 : (ι → ℝ) →L[ℝ] ℝ) w := by
      have hproj : AnalyticAt ℝ (fun v : ι → ℝ ↦ v i) w :=
        (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w
      have h := hproj.differentiableAt.hasFDerivAt.mul ((hQ i).differentiableAt.hasFDerivAt.pow 2)
      change HasFDerivAt (fun v ↦ v i * Q v i ^ 2) _ w at h
      simpa only [hQw i, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (2 : ℕ) - 1 ≠ 0),
        mul_zero, zero_mul, zero_smul, smul_zero, add_zero, zero_add] using h
    simpa only [I, Finset.sum_const_zero] using
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset ι)) (fun i _ ↦ hterm i)
  have hIw : I w = 0 := by simp [I, hQw]
  have hInv : DifferentiableAt ℝ (fun v ↦ (H (T v))⁻¹) w := hHT.differentiableAt.inv hH₁
  have hDeriv : HasFDerivAt (fun v ↦ (H (T v))⁻¹ * I v) (0 : (ι → ℝ) →L[ℝ] ℝ) w := by
    have h := hInv.hasFDerivAt.mul hI
    change HasFDerivAt (fun v ↦ (H (T v))⁻¹ * I v) _ w at h
    simpa only [hIw, smul_zero, zero_smul, add_zero, zero_add] using h
  have hdet : ContinuousAt (fun v ↦ (finiteMomentGram s lam v).det) w :=
    (analyticAt_finiteMomentGram_det s lam w).continuousAt
  apply hDeriv.congr_of_eventuallyEq
  filter_upwards [hdet.eventually_ne hd₀, hH.continuousAt.eventually_ne hH₀,
    hHT.continuousAt.eventually_ne hH₁] with v hv hHv hTv
  change H (T v) * (∑ i, v i) - H v = (H (T v))⁻¹ * I v
  have hI_eq : I v = H (T v) * (H (T v) * (∑ i, v i) - H v) :=
    canonicalSignedVariance s lam v hv hHv
  change H (T v) ≠ 0 at hTv
  rw [hI_eq, ← mul_assoc, inv_mul_cancel₀ hTv, one_mul]

end RestartedCG
