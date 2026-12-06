module

public import ProofProject.GeneralMomentGramInverse
public import ProofProject.SpectralCompression

@[expose] public section


/-!
# Recognition of one exact restart-three spectral block

The Galerkin residual polynomial has the raw form
`1 - c₀ t - c₁ t² - c₂ t³`.  Its highest correction coefficient is positive:
the Galerkin equations are a shifted moment system, and Cramer's numerator
and denominator are respectively the ordinary and once-shifted positive
moment determinants.  Dividing by `-c₂` therefore gives a monic cubic with
negative constant term, and the signed normalized update is exactly
`-P / sqrt H`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The residual polynomial produced by a three-term Krylov correction. -/
def cubicResidualEval (c : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  1 - c 0 * t - c 1 * t ^ 2 - c 2 * t ^ 3

theorem krylovResidualPolynomial_eval_three (c : Fin 3 → ℝ) (t : ℝ) :
    (krylovResidualPolynomial c).eval t = cubicResidualEval c t := by
  rw [krylovResidualPolynomial_eval]
  simp only [Fin.sum_univ_three]
  unfold cubicResidualEval
  norm_num
  ring

/-- Lower coefficients of the monic cubic obtained from a raw residual
polynomial. -/
def cubicMonicCoefficients (c : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(c 2)⁻¹, c 0 / c 2, c 1 / c 2]

@[simp]
theorem cubicMonicCoefficients_zero (c : Fin 3 → ℝ) :
    cubicMonicCoefficients c 0 = -(c 2)⁻¹ := rfl

@[simp]
theorem cubicMonicCoefficients_one (c : Fin 3 → ℝ) :
    cubicMonicCoefficients c 1 = c 0 / c 2 := rfl

@[simp]
theorem cubicMonicCoefficients_two (c : Fin 3 → ℝ) :
    cubicMonicCoefficients c 2 = c 1 / c 2 := rfl

theorem cubicResidual_eq_neg_leading_mul_generalMonic
    (c : Fin 3 → ℝ) (hc : c 2 ≠ 0) (t : ℝ) :
    cubicResidualEval c t =
      (-c 2) * generalMonicEval 3 (cubicMonicCoefficients c) t := by
  unfold cubicResidualEval generalMonicEval lowerPolynomialEval
  simp only [Fin.sum_univ_three, cubicMonicCoefficients_zero,
    cubicMonicCoefficients_one, cubicMonicCoefficients_two]
  norm_num
  field_simp [hc]
  ring

/-- Squared norm of a monic cubic acting on a finite weighted spectrum. -/
def cubicMonicEnergy (lam w : ι → ℝ) (a : Fin 3 → ℝ) : ℝ :=
  ∑ i, w i * generalMonicEval 3 a (lam i) ^ 2

/-- One signed spectral restart-three block.  The negative sign is essential:
for positive spectral nodes the monic orthogonal cubic has negative constant
term, whereas the raw CG residual polynomial equals a positive scalar times
that cubic. -/
def IsThreeStepSpectralBlock (lam y z : ι → ℝ) : Prop :=
  let w := spectralWeight y
  ∃ a : Fin 3 → ℝ,
    (∑ i, y i ^ 2) = 1 ∧
    (finiteMomentGram 3 lam w).PosDef ∧
    a 0 < 0 ∧
    (∀ j : Fin 3,
      ∑ i, w i * generalMonicEval 3 a (lam i) * lam i ^ (j : ℕ) = 0) ∧
    0 < cubicMonicEnergy lam w a ∧
    ∀ i, z i =
      -(generalMonicEval 3 a (lam i) * y i) /
        Real.sqrt (cubicMonicEnergy lam w a)

theorem isThreeStepSpectralBlock_unit {lam y z : ι → ℝ}
    (h : IsThreeStepSpectralBlock lam y z) : ∑ i, z i ^ 2 = 1 := by
  dsimp [IsThreeStepSpectralBlock] at h
  obtain ⟨a, -, -, -, -, hH, hz⟩ := h
  have hsqrt : Real.sqrt (cubicMonicEnergy lam (spectralWeight y) a) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hH)
  simp_rw [hz, div_pow]
  rw [← Finset.sum_div]
  have hnum :
      (∑ i, (-(generalMonicEval 3 a (lam i) * y i)) ^ 2) =
        cubicMonicEnergy lam (spectralWeight y) a := by
    unfold cubicMonicEnergy spectralWeight
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hnum, Real.sq_sqrt hH.le]
  exact div_self (ne_of_gt hH)

/-- Expansion of a raw cubic Galerkin moment. -/
theorem sum_weight_cubicResidualEval_mul_pow
    (lam w : ι → ℝ) (c : Fin 3 → ℝ) (j : ℕ) :
    ∑ i, w i * cubicResidualEval c (lam i) * lam i ^ j =
      spectralMoment lam w j - c 0 * spectralMoment lam w (j + 1) -
        c 1 * spectralMoment lam w (j + 2) -
          c 2 * spectralMoment lam w (j + 3) := by
  unfold cubicResidualEval spectralMoment
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add, pow_add, pow_add]
  norm_num
  ring

/-- The highest correction coefficient in an orthogonal raw cubic is
positive.  A displayed subsystem of three distinct positive-weight nodes is
the exact regularity needed for the two moment Gram determinants. -/
theorem cubicResidual_leading_pos_of_orthogonal
    {lam w : ι → ℝ} {c : Fin 3 → ℝ} (node : Fin 3 → ι)
    (hlam : ∀ i, 0 < lam i)
    (hnodes : Function.Injective (lam ∘ node))
    (hw : ∀ i, 0 ≤ w i) (hnodew : ∀ j, 0 < w (node j))
    (horth : ∀ j : Fin 3,
      ∑ i, w i * cubicResidualEval c (lam i) * lam i ^ (j : ℕ) = 0) :
    0 < c 2 := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := finiteMomentGram 3 lam w
  let ws : ι → ℝ := fun i ↦ lam i * w i
  let K : Matrix (Fin 3) (Fin 3) ℝ := finiteMomentGram 3 lam ws
  have hG : G.PosDef := by
    dsimp [G]
    exact finiteMomentGram_posDef_of_positive_subsystem lam w node hnodes hw hnodew
  have hws : ∀ i, 0 ≤ ws i := fun i ↦ by
    dsimp [ws]
    exact mul_nonneg (hlam i).le (hw i)
  have hnodews : ∀ j, 0 < ws (node j) := fun j ↦ by
    dsimp [ws]
    exact mul_pos (hlam (node j)) (hnodew j)
  have hK : K.PosDef := by
    dsimp [K]
    exact finiteMomentGram_posDef_of_positive_subsystem lam ws node hnodes hws hnodews
  have hGdet : 0 < G.det := hG.det_pos
  have hKdet : 0 < K.det := hK.det_pos
  let m : ℕ → ℝ := fun j ↦ spectralMoment lam w j
  have hGentry (j k : Fin 3) : G j k = m ((j : ℕ) + (k : ℕ)) := by
    rfl
  have hKentry (j k : Fin 3) : K j k = m ((j : ℕ) + (k : ℕ) + 1) := by
    dsimp [K, finiteMomentGram, ws, m, spectralMoment]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  have h0 := horth (0 : Fin 3)
  have h1 := horth (1 : Fin 3)
  have h2 := horth (2 : Fin 3)
  rw [sum_weight_cubicResidualEval_mul_pow] at h0 h1 h2
  norm_num at h0 h1 h2
  have hdet_identity : c 2 * K.det = G.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [hGentry, hKentry]
    norm_num
    change m 0 - c 0 * m 1 - c 1 * m 2 - c 2 * m 3 = 0 at h0
    change m 1 - c 0 * m 2 - c 1 * m 3 - c 2 * m 4 = 0 at h1
    change m 2 - c 0 * m 3 - c 1 * m 4 - c 2 * m 5 = 0 at h2
    have hm0 : m 0 = c 0 * m 1 + c 1 * m 2 + c 2 * m 3 := by
      linarith
    have hm1 : m 1 = c 0 * m 2 + c 1 * m 3 + c 2 * m 4 := by
      linarith
    have hm2 : m 2 = c 0 * m 3 + c 1 * m 4 + c 2 * m 5 := by
      linarith
    rw [hm0, hm1, hm2]
    ring
  apply pos_of_mul_pos_left (b := K.det)
  · rwa [hdet_identity]
  · exact hKdet.le

/-- Recognition of the exact signed normalized cubic update from the raw
Galerkin polynomial. -/
theorem isThreeStepSpectralBlock_of_orthogonal_cubic
    {lam y z : ι → ℝ} {c : Fin 3 → ℝ} {scale : ℝ}
    (node : Fin 3 → ι)
    (hlam : ∀ i, 0 < lam i)
    (hnodes : Function.Injective (lam ∘ node))
    (hnodey : ∀ j, y (node j) ≠ 0)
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
  have hnodew : ∀ j, 0 < w (node j) := fun j ↦ by
    dsimp [w, spectralWeight]
    exact sq_pos_of_ne_zero (hnodey j)
  have hcpos : 0 < c 2 := cubicResidual_leading_pos_of_orthogonal node hlam
    hnodes hw hnodew (by simpa [w, spectralWeight] using horth)
  have hc : c 2 ≠ 0 := hcpos.ne'
  let a := cubicMonicCoefficients c
  have ha0 : a 0 < 0 := by
    dsimp [a, cubicMonicCoefficients]
    exact neg_neg_of_pos (inv_pos.2 hcpos)
  have hG : (finiteMomentGram 3 lam w).PosDef :=
    finiteMomentGram_posDef_of_positive_subsystem lam w node hnodes hw hnodew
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
