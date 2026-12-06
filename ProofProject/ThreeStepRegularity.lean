module

public import ProofProject.ThreeStepRecognition

@[expose] public section


/-!
# Automatic regularity for a nonzero cubic Galerkin residual

A cubic Galerkin residual with positive weighted square cannot be supported on
fewer than three spectral nodes.  The proof below avoids support-cardinality
bookkeeping: if a nonzero quadratic vanished on the weighted support, divide
the cubic by that quadratic (with separate linear and constant cases).  Its
remainder has degree at most two, so Galerkin orthogonality would force the
cubic's weighted square to vanish.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Three scalar Galerkin equations annihilate every displayed quadratic. -/
theorem cubic_orthogonal_lower_eval
    {lam w : ι → ℝ} {c : Fin 3 → ℝ}
    (horth : ∀ j : Fin 3,
      ∑ i, w i * cubicResidualEval c (lam i) * lam i ^ (j : ℕ) = 0)
    (a₀ a₁ a₂ : ℝ) :
    ∑ i, w i * cubicResidualEval c (lam i) *
      (a₀ + a₁ * lam i + a₂ * lam i ^ 2) = 0 := by
  have h0 := horth (0 : Fin 3)
  have h1 := horth (1 : Fin 3)
  have h2 := horth (2 : Fin 3)
  norm_num at h0 h1 h2
  calc
    (∑ i, w i * cubicResidualEval c (lam i) *
        (a₀ + a₁ * lam i + a₂ * lam i ^ 2)) =
        a₀ * (∑ i, w i * cubicResidualEval c (lam i)) +
          a₁ * (∑ i, w i * cubicResidualEval c (lam i) * lam i) +
          a₂ * (∑ i, w i * cubicResidualEval c (lam i) * lam i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [h0, h1, h2]; ring

/-- The degree-three moment Gram matrix is automatically positive definite
when an orthogonal raw cubic has positive weighted square. -/
theorem finiteMomentGram_three_posDef_of_orthogonal_cubic
    {lam w : ι → ℝ} {c : Fin 3 → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (horth : ∀ j : Fin 3,
      ∑ i, w i * cubicResidualEval c (lam i) * lam i ^ (j : ℕ) = 0)
    (henergy : 0 < ∑ i, w i * cubicResidualEval c (lam i) ^ 2) :
    (finiteMomentGram 3 lam w).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · simpa [Matrix.isHermitian_iff_isSymm] using
      finiteMomentGram_isSymm 3 lam w
  · intro d hd
    change 0 < d ⬝ᵥ (finiteMomentGram 3 lam w).mulVec d
    rw [finiteMomentGram_dotProduct_mulVec]
    let p : ℝ → ℝ := lowerPolynomialEval d
    have hp (t : ℝ) : p t = d 0 + d 1 * t + d 2 * t ^ 2 := by
      dsimp [p, lowerPolynomialEval]
      simp only [Fin.sum_univ_three]
      norm_num
    by_contra hnot
    have hnonneg : 0 ≤ ∑ i, w i * p (lam i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
    have hzero : ∑ i, w i * p (lam i) ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hnot) hnonneg
    have hterm (i : ι) : w i * p (lam i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))).mp hzero i
        (Finset.mem_univ i)
    have hwp (i : ι) : w i * p (lam i) = 0 := by
      rcases mul_eq_zero.mp (hterm i) with hwi | hpi
      · rw [hwi, zero_mul]
      · rw [sq_eq_zero_iff.mp hpi, mul_zero]
    have henergy_zero : ∑ i, w i * cubicResidualEval c (lam i) ^ 2 = 0 := by
      by_cases hd₂ : d 2 = 0
      · by_cases hd₁ : d 1 = 0
        · have hd₀ : d 0 ≠ 0 := by
            intro hd₀
            apply hd
            funext j
            fin_cases j <;> assumption
          have hwzero (i : ι) : w i = 0 := by
            have h := hwp i
            rw [hp, hd₁, hd₂] at h
            norm_num at h
            exact h.resolve_right hd₀
          apply Finset.sum_eq_zero
          intro i _
          rw [hwzero i, zero_mul]
        · let u₂ : ℝ := -c 2 / d 1
          let u₁ : ℝ := (-c 1 - u₂ * d 0) / d 1
          let u₀ : ℝ := (-c 0 - u₁ * d 0) / d 1
          let r₀ : ℝ := 1 - u₀ * d 0
          have hdiv (t : ℝ) :
              cubicResidualEval c t =
                (u₀ + u₁ * t + u₂ * t ^ 2) * p t + r₀ := by
            rw [hp, hd₂]
            dsimp [u₂, u₁, u₀, r₀, cubicResidualEval]
            field_simp [hd₁]
            ring
          calc
            (∑ i, w i * cubicResidualEval c (lam i) ^ 2) =
                ∑ i, w i * cubicResidualEval c (lam i) * r₀ := by
              apply Finset.sum_congr rfl
              intro i _
              have hweighted :
                  w i * cubicResidualEval c (lam i) = w i * r₀ := by
                rw [hdiv]
                calc
                  w i *
                      ((u₀ + u₁ * lam i + u₂ * lam i ^ 2) * p (lam i) + r₀) =
                      (u₀ + u₁ * lam i + u₂ * lam i ^ 2) *
                        (w i * p (lam i)) + w i * r₀ := by ring
                  _ = w i * r₀ := by rw [hwp i]; ring
              calc
                w i * cubicResidualEval c (lam i) ^ 2 =
                    (w i * cubicResidualEval c (lam i)) *
                      cubicResidualEval c (lam i) := by ring
                _ = (w i * r₀) * cubicResidualEval c (lam i) := by
                  rw [hweighted]
                _ = w i * cubicResidualEval c (lam i) * r₀ := by ring
            _ = 0 := by
              simpa using cubic_orthogonal_lower_eval horth r₀ 0 0
      · let u₁ : ℝ := -c 2 / d 2
        let u₀ : ℝ := (-c 1 - u₁ * d 1) / d 2
        let r₀ : ℝ := 1 - u₀ * d 0
        let r₁ : ℝ := -c 0 - u₀ * d 1 - u₁ * d 0
        have hdiv (t : ℝ) :
            cubicResidualEval c t =
              (u₀ + u₁ * t) * p t + (r₀ + r₁ * t) := by
          rw [hp]
          dsimp [u₁, u₀, r₀, r₁, cubicResidualEval]
          field_simp [hd₂]
          ring
        calc
          (∑ i, w i * cubicResidualEval c (lam i) ^ 2) =
              ∑ i, w i * cubicResidualEval c (lam i) *
                (r₀ + r₁ * lam i) := by
            apply Finset.sum_congr rfl
            intro i _
            have hweighted :
                w i * cubicResidualEval c (lam i) =
                  w i * (r₀ + r₁ * lam i) := by
              rw [hdiv]
              calc
                w i *
                    ((u₀ + u₁ * lam i) * p (lam i) +
                      (r₀ + r₁ * lam i)) =
                    (u₀ + u₁ * lam i) * (w i * p (lam i)) +
                      w i * (r₀ + r₁ * lam i) := by ring
                _ = w i * (r₀ + r₁ * lam i) := by rw [hwp i]; ring
            calc
              w i * cubicResidualEval c (lam i) ^ 2 =
                  (w i * cubicResidualEval c (lam i)) *
                    cubicResidualEval c (lam i) := by ring
              _ = (w i * (r₀ + r₁ * lam i)) *
                    cubicResidualEval c (lam i) := by rw [hweighted]
              _ = w i * cubicResidualEval c (lam i) *
                    (r₀ + r₁ * lam i) := by ring
          _ = 0 := by
            simpa using cubic_orthogonal_lower_eval horth r₀ r₁ 0
    exact (ne_of_gt henergy) henergy_zero

/-- Multiplying nonnegative spectral weights by strictly positive nodes
preserves positive definiteness of the degree-three moment Gram matrix. -/
theorem finiteMomentGram_three_posDef_shift
    {lam w : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hw : ∀ i, 0 ≤ w i)
    (hG : (finiteMomentGram 3 lam w).PosDef) :
    (finiteMomentGram 3 lam (fun i ↦ lam i * w i)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · simpa [Matrix.isHermitian_iff_isSymm] using
      finiteMomentGram_isSymm 3 lam (fun i ↦ lam i * w i)
  · intro d hd
    change 0 < d ⬝ᵥ
      (finiteMomentGram 3 lam (fun i ↦ lam i * w i)).mulVec d
    rw [finiteMomentGram_dotProduct_mulVec]
    have hbase : 0 < ∑ i, w i * lowerPolynomialEval d (lam i) ^ 2 := by
      rw [← finiteMomentGram_dotProduct_mulVec]
      exact hG.re_dotProduct_pos hd
    obtain ⟨i, -, hi⟩ :=
      (Finset.sum_pos_iff_of_nonneg
        (fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))).mp hbase
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (mul_nonneg (hlam j).le (hw j)) (sq_nonneg _)
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      nlinarith [hlam i, hi]

/-- Cramer's determinant identity for the highest coefficient of a raw cubic
Galerkin residual. -/
theorem cubicResidual_moment_det_identity
    {lam w : ι → ℝ} {c : Fin 3 → ℝ}
    (horth : ∀ j : Fin 3,
      ∑ i, w i * cubicResidualEval c (lam i) * lam i ^ (j : ℕ) = 0) :
    c 2 * (finiteMomentGram 3 lam (fun i ↦ lam i * w i)).det =
      (finiteMomentGram 3 lam w).det := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := finiteMomentGram 3 lam w
  let K : Matrix (Fin 3) (Fin 3) ℝ :=
    finiteMomentGram 3 lam (fun i ↦ lam i * w i)
  let m : ℕ → ℝ := fun j ↦ spectralMoment lam w j
  have hGentry (j k : Fin 3) : G j k = m ((j : ℕ) + (k : ℕ)) := by
    rfl
  have hKentry (j k : Fin 3) : K j k = m ((j : ℕ) + (k : ℕ) + 1) := by
    dsimp [K, finiteMomentGram, m, spectralMoment]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  have h0 := horth (0 : Fin 3)
  have h1 := horth (1 : Fin 3)
  have h2 := horth (2 : Fin 3)
  rw [sum_weight_cubicResidualEval_mul_pow] at h0 h1 h2
  norm_num at h0 h1 h2
  change c 2 * K.det = G.det
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [hGentry, hKentry]
  norm_num
  change m 0 - c 0 * m 1 - c 1 * m 2 - c 2 * m 3 = 0 at h0
  change m 1 - c 0 * m 2 - c 1 * m 3 - c 2 * m 4 = 0 at h1
  change m 2 - c 0 * m 3 - c 1 * m 4 - c 2 * m 5 = 0 at h2
  have hm0 : m 0 = c 0 * m 1 + c 1 * m 2 + c 2 * m 3 := by linarith
  have hm1 : m 1 = c 0 * m 2 + c 1 * m 3 + c 2 * m 4 := by linarith
  have hm2 : m 2 = c 0 * m 3 + c 1 * m 4 + c 2 * m 5 := by linarith
  rw [hm0, hm1, hm2]
  ring

/-- Positivity of the highest raw correction coefficient, with regularity
deduced from the nonzero Galerkin residual rather than assumed via nodes. -/
theorem cubicResidual_leading_pos_of_orthogonal_energy_pos
    {lam w : ι → ℝ} {c : Fin 3 → ℝ}
    (hlam : ∀ i, 0 < lam i) (hw : ∀ i, 0 ≤ w i)
    (horth : ∀ j : Fin 3,
      ∑ i, w i * cubicResidualEval c (lam i) * lam i ^ (j : ℕ) = 0)
    (henergy : 0 < ∑ i, w i * cubicResidualEval c (lam i) ^ 2) :
    0 < c 2 := by
  have hG := finiteMomentGram_three_posDef_of_orthogonal_cubic hw horth henergy
  have hK := finiteMomentGram_three_posDef_shift hlam hw hG
  have hidentity := cubicResidual_moment_det_identity horth
  apply pos_of_mul_pos_left
  · rw [hidentity]
    exact hG.det_pos
  · exact hK.det_pos.le

/-- Recognition without a separately supplied active-node subsystem.  Unit
nonzero output supplies the positive raw cubic energy, and the preceding
regularity lemma supplies both moment determinants. -/
theorem isThreeStepSpectralBlock_of_orthogonal_cubic_auto
    {lam y z : ι → ℝ} {c : Fin 3 → ℝ} {scale : ℝ}
    (hlam : ∀ i, 0 < lam i)
    (hy : ∑ i, y i ^ 2 = 1)
    (hzunit : ∑ i, z i ^ 2 = 1)
    (hscale : 0 < scale)
    (hz : ∀ i, z i = scale * cubicResidualEval c (lam i) * y i)
    (horth : ∀ j : Fin 3,
      ∑ i, y i ^ 2 * cubicResidualEval c (lam i) * lam i ^ (j : ℕ) = 0) :
    IsThreeStepSpectralBlock lam y z := by
  let w := spectralWeight y
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp [w, spectralWeight]
    positivity
  have hraw_scaled : scale ^ 2 *
      (∑ i, w i * cubicResidualEval c (lam i) ^ 2) = 1 := by
    rw [← hzunit]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hz i]
    dsimp [w, spectralWeight]
    ring
  have hraw : 0 < ∑ i, w i * cubicResidualEval c (lam i) ^ 2 := by
    nlinarith [sq_pos_of_pos hscale]
  have hcpos : 0 < c 2 :=
    cubicResidual_leading_pos_of_orthogonal_energy_pos hlam hw
      (by simpa [w, spectralWeight] using horth) hraw
  have hc : c 2 ≠ 0 := hcpos.ne'
  have hG : (finiteMomentGram 3 lam w).PosDef :=
    finiteMomentGram_three_posDef_of_orthogonal_cubic hw
      (by simpa [w, spectralWeight] using horth) hraw
  let a := cubicMonicCoefficients c
  have ha0 : a 0 < 0 := by
    dsimp [a, cubicMonicCoefficients]
    exact neg_neg_of_pos (inv_pos.2 hcpos)
  have hmono (t : ℝ) :
      cubicResidualEval c t = (-c 2) * generalMonicEval 3 a t := by
    simpa [a] using cubicResidual_eq_neg_leading_mul_generalMonic c hc t
  have haorth : ∀ j : Fin 3,
      ∑ i, w i * generalMonicEval 3 a (lam i) * lam i ^ (j : ℕ) = 0 := by
    intro j
    have hj : ∑ i, w i * cubicResidualEval c (lam i) * lam i ^ (j : ℕ) = 0 := by
      simpa [w, spectralWeight] using horth j
    have hfactor :
        (-c 2) *
            (∑ i, w i * generalMonicEval 3 a (lam i) * lam i ^ (j : ℕ)) = 0 := by
      calc
        (-c 2) *
            (∑ i, w i * generalMonicEval 3 a (lam i) * lam i ^ (j : ℕ)) =
            ∑ i, w i * cubicResidualEval c (lam i) * lam i ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hmono]
          ring
        _ = 0 := hj
    exact (mul_eq_zero.mp hfactor).resolve_left (neg_ne_zero.mpr hc)
  let H := cubicMonicEnergy lam w a
  let delta := scale * c 2
  have hdelta : 0 < delta := mul_pos hscale hcpos
  have hzmono : ∀ i, z i =
      -(delta * generalMonicEval 3 a (lam i) * y i) := by
    intro i
    rw [hz i, hmono]
    dsimp [delta]
    ring
  have hunit_energy : delta ^ 2 * H = 1 := by
    rw [← hzunit]
    dsimp [H, cubicMonicEnergy]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hzmono i]
    dsimp [w, spectralWeight]
    ring
  have hH : 0 < H := by
    nlinarith [sq_pos_of_pos hdelta]
  have hsqrt : 0 < Real.sqrt H := Real.sqrt_pos.2 hH
  have hprod : delta * Real.sqrt H = 1 := by
    have hsquare : (delta * Real.sqrt H) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hH.le]
      exact hunit_energy
    nlinarith [mul_pos hdelta hsqrt]
  have hdelta_inv : delta = 1 / Real.sqrt H :=
    (eq_div_iff hsqrt.ne').2 hprod
  dsimp [IsThreeStepSpectralBlock]
  refine ⟨a, hy, ?_, ha0, ?_, ?_, ?_⟩
  · simpa [w] using hG
  · simpa [w] using haorth
  · simpa [H, w] using hH
  · intro i
    rw [hzmono i, hdelta_inv]
    dsimp [H, w]
    ring

end

end ProofProject
