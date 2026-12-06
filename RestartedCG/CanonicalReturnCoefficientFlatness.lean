module

public import RestartedCG.CanonicalReturnCoefficientFlatnessStatement

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

theorem canonicalReturnCoefficientFlatness.{u} : CanonicalReturnCoefficientFlatness.{u} := by
  intro ι _ s lam w T H P C hd₀ hd₁ hd₂ hH₀ hH₁ hProduct
  let V := (ι → ℝ)
  let G : V → V := T ∘ T
  let Q (v : V) (i : ι) := (P v).eval (lam i) * (P (T v)).eval (lam i) - H (T v)
  let I (j : Fin s) (v : V) :=
    ∑ i, v i * (P v).eval (lam i) * lam i ^ (j : ℕ) * Q v i ^ 2
  let R (j : Fin s) (v : V) := -(H v * H (T v))⁻¹ * I j v
  let B (v : V) := finiteMomentGram s lam (G v)
  have hT : AnalyticAt ℝ T w := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀
  have hG : AnalyticAt ℝ G w :=
    (analyticAt_generalMonicSquaredWeightMap s lam hd₁ hH₁).comp hT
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
  have hI (j : Fin s) : HasFDerivAt (I j) (0 : (ι → ℝ) →L[ℝ] ℝ) w := by
    have hterm (i : ι) : HasFDerivAt
        (fun v ↦ v i * (P v).eval (lam i) * lam i ^ (j : ℕ) * Q v i ^ 2) (0 : (ι → ℝ) →L[ℝ] ℝ) w := by
      have hproj : AnalyticAt ℝ (fun v : V ↦ v i) w :=
        (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w
      have hleft : DifferentiableAt ℝ (fun v ↦ v i * (P v).eval (lam i) * lam i ^ (j : ℕ)) w :=
        ((hproj.mul (hP i)).mul analyticAt_const).differentiableAt
      have hmul := hleft.hasFDerivAt.mul ((hQ i).differentiableAt.hasFDerivAt.pow 2)
      change HasFDerivAt (fun v ↦ v i * (P v).eval (lam i) * lam i ^ (j : ℕ) * Q v i ^ 2) _ w at hmul
      simpa only [hQw i, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (2 : ℕ) - 1 ≠ 0),
        mul_zero, zero_mul, zero_smul, smul_zero, add_zero, zero_add] using hmul
    simpa only [I, Finset.sum_const_zero] using
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset ι)) (fun i _ ↦ hterm i)
  have hIw (j : Fin s) : I j w = 0 := by simp [I, hQw]
  have hR (j : Fin s) : HasFDerivAt (R j) (0 : (ι → ℝ) →L[ℝ] ℝ) w := by
    have hFactor : DifferentiableAt ℝ (fun v ↦ -(H v * H (T v))⁻¹) w :=
      (((hH.mul hHT).differentiableAt.inv (mul_ne_zero hH₀ hH₁))).neg
    have hmul := hFactor.hasFDerivAt.mul (hI j)
    change HasFDerivAt (R j) _ w at hmul
    simpa only [hIw j, smul_zero, zero_smul, add_zero, zero_add] using hmul
  have hRw (j : Fin s) : R j w = 0 := by simp [R, hIw]
  have hD₀ : ContinuousAt (fun v ↦ (finiteMomentGram s lam v).det) w :=
    (analyticAt_finiteMomentGram_det s lam w).continuousAt
  have hD₁ : ContinuousAt (fun v ↦ (finiteMomentGram s lam (T v)).det) w :=
    (analyticAt_finiteMomentGram_det s lam (T w)).continuousAt.comp hT.continuousAt
  have hD₂ : ContinuousAt (fun v ↦ (B v).det) w :=
    (analyticAt_finiteMomentGram_det s lam (G w)).continuousAt.comp hG.continuousAt
  have hEv : ∀ᶠ v in 𝓝 w,
      (finiteMomentGram s lam v).det ≠ 0 ∧
      (finiteMomentGram s lam (T v)).det ≠ 0 ∧ (B v).det ≠ 0 ∧
      H v ≠ 0 ∧ H (T v) ≠ 0 := by
    filter_upwards [hD₀.eventually_ne hd₀, hD₁.eventually_ne hd₁, hD₂.eventually_ne hd₂,
      hH.continuousAt.eventually_ne hH₀, hHT.continuousAt.eventually_ne hH₁] with v h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  intro j
  let S (v : V) := ∑ k, (B v)⁻¹ j k * R k v
  have hS : HasFDerivAt S (0 : (ι → ℝ) →L[ℝ] ℝ) w := by
    have hterm (k : Fin s) : HasFDerivAt (fun v ↦ (B v)⁻¹ j k * R k v) (0 : (ι → ℝ) →L[ℝ] ℝ) w := by
      have hInv : AnalyticAt ℝ (fun v ↦ (B v)⁻¹ j k) w :=
        ((analyticAt_finiteMomentGram_inv_entry s lam (w := G w) hd₂) j k).comp hG
      have hmul := hInv.differentiableAt.hasFDerivAt.mul (hR k)
      change HasFDerivAt (fun v ↦ (B v)⁻¹ j k * R k v) _ w at hmul
      simpa only [hRw k, smul_zero, zero_smul, add_zero, zero_add] using hmul
    simpa only [S, Finset.sum_const_zero] using
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin s))) (fun k _ ↦ hterm k)
  have hEq : (fun v ↦ C (G v) j - C v j) =ᶠ[𝓝 w] S := by
    filter_upwards [hEv] with v hv
    obtain ⟨hv₀, hv₁, hv₂, hHv₀, hHv₁⟩ := hv
    have hMoment : (B v).mulVec (C (G v) - C v) = fun k ↦ R k v := by
      funext k
      dsimp only [B]
      rw [generalMonicCoeffDiff_moment_equations]
      have hor (u : V) (hu : (finiteMomentGram s lam u).det ≠ 0) :
          ∑ i, u i * (P u).eval (lam i) * lam i ^ (k : ℕ) = 0 := by
        simpa only [P, canonicalMonicPolynomial_eval] using generalMonicCoefficients_orthogonal s lam u hu k
      have hstep (u : V) (i : ι) : T u i = u i * (P u).eval (lam i) ^ 2 / H u := rfl
      have h := general_double_orthogonality (w₀ := v) (w₁ := T v) (w₂ := T (T v))
        (p₀ := fun i ↦ (P v).eval (lam i)) (p₁ := fun i ↦ (P (T v)).eval (lam i))
        (p₂ := fun i ↦ (P (T (T v))).eval (lam i)) (phi := fun i ↦ lam i ^ (k : ℕ))
        (H₀ := H v) (H₁ := H (T v)) (hstep v) (hstep (T v)) hHv₀ hHv₁
        (hor v hv₀) (hor (T v) hv₁) (hor (G v) hv₂)
      simpa only [G, Function.comp_apply, C, R, I, Q, P, canonicalMonicPolynomial_eval] using h
    have hUnit : IsUnit (B v).det := isUnit_iff_ne_zero.mpr hv₂
    have hSolve : C (G v) - C v = ((B v)⁻¹).mulVec (fun k ↦ R k v) := by
      rw [← hMoment, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec]
    exact congrFun hSolve j
  exact hS.congr_of_eventuallyEq hEq

end RestartedCG
