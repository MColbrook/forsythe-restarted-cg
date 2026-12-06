module

public import RestartedCG.QuarticExampleHopfTwoMassResolventStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem prescribedHopfTwoMassResolvent : PrescribedHopfTwoMassResolvent := by
  intro A ω hRows hω
  dsimp only
  let θ : ℂ := -(ω : ℂ) ^ 2 - (ω : ℂ) * Complex.I
  let T : Matrix (Fin 2) (Fin 2) ℂ := θ • 1 - A.map Complex.ofRealHom
  let s : ℝ := A 0 0 + A 1 1 - 2
  have ha : A 0 1 = 2 - A 0 0 := by
    have h := hRows 0
    rw [Fin.sum_univ_two] at h
    linarith
  have hb : A 1 0 = 2 - A 1 1 := by
    have h := hRows 1
    rw [Fin.sum_univ_two] at h
    linarith
  have hDet : T.det = (θ - 2) * (θ - (s : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp [T, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, ha, hb, s]
    ring
  have hDist (r : ℝ) : ω ≤ ‖θ - (r : ℂ)‖ := by
    have hIm : (θ - (r : ℂ)).im = -ω := by
      simp [θ, pow_two, Complex.mul_im]
    have h := Complex.abs_im_le_norm (θ - (r : ℂ))
    rwa [hIm, abs_neg, abs_of_pos (by linarith only [hω] : 0 < ω)] at h
  have hNorm : ω ^ 2 ≤ ‖T.det‖ := by
    rw [hDet, norm_mul, sq]
    exact mul_le_mul (by exact_mod_cast hDist 2) (hDist s)
      (by linarith only [hω]) (norm_nonneg _)
  have hNorm' : 1 < ‖T.det‖ := (by nlinarith only [hω, sq_nonneg (ω - 1)] : 1 < ω ^ 2).trans_le hNorm
  refine ⟨hNorm, hNorm', ?_⟩
  intro x y D Y hEq hD hY hT hy i
  change T.mulVec x = y at hEq
  have h0 := congrFun hEq 0
  have h1 := congrFun hEq 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hC₀ : T.det * x 0 = T 1 1 * y 0 - T 0 1 * y 1 := by
    rw [Matrix.det_fin_two]
    linear_combination (T 1 1) * h0 - (T 0 1) * h1
  have hC₁ : T.det * x 1 = T 0 0 * y 1 - T 1 0 * y 0 := by
    rw [Matrix.det_fin_two]
    linear_combination (T 0 0) * h1 - (T 1 0) * h0
  have hBound (j k : Fin 2) (l : Fin 2) : ‖T j k * y l‖ ≤ D * Y := by
    rw [norm_mul]
    exact mul_le_mul (hT j k) (hy l) (norm_nonneg _) hD
  have hMul (j : Fin 2) : ‖T.det * x j‖ ≤ 2 * D * Y := by
    fin_cases j
    · change ‖T.det * x 0‖ ≤ 2 * D * Y
      rw [hC₀]
      exact (norm_sub_le _ _).trans ((add_le_add (hBound 1 1 0) (hBound 0 1 1)).trans (by ring_nf; rfl))
    · change ‖T.det * x 1‖ ≤ 2 * D * Y
      rw [hC₁]
      exact (norm_sub_le _ _).trans ((add_le_add (hBound 0 0 1) (hBound 1 0 0)).trans (by ring_nf; rfl))
  calc
    ‖x i‖ = 1 * ‖x i‖ := (one_mul _).symm
    _ ≤ ‖T.det‖ * ‖x i‖ := mul_le_mul_of_nonneg_right hNorm'.le (norm_nonneg _)
    _ = ‖T.det * x i‖ := (norm_mul _ _).symm
    _ ≤ _ := hMul i

end ForsytheCG

#print axioms ForsytheCG.prescribedHopfTwoMassResolvent
