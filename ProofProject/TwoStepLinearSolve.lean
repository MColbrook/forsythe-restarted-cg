module

public import ProofProject.TwoStepCoefficientStep

@[expose] public section


/-!
# The two-by-two coefficient solve for restart two

This isolates the elementary inversion used after double orthogonality.  The
right-hand sides are kept abstract so the same estimate can be applied at both
parities without repeating the moment algebra.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def twoStepMomentEnvelope (lam : ι → ℝ) : ℝ :=
  1 + ∑ i, (1 + |lam i| + lam i ^ 2)

theorem twoStepMomentEnvelope_pos (lam : ι → ℝ) :
    0 < twoStepMomentEnvelope lam := by
  unfold twoStepMomentEnvelope
  have hsum : 0 ≤ ∑ i, (1 + |lam i| + lam i ^ 2) := by positivity
  linarith

theorem spectralWeight_le_one_of_unit {y : ι → ℝ}
    (hy : ∑ i, y i ^ 2 = 1) (i : ι) : spectralWeight y i ≤ 1 := by
  calc
    spectralWeight y i ≤ ∑ j, spectralWeight y j :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
    _ = 1 := by simpa [spectralWeight] using hy

theorem twoStep_moment_bounds (lam y : ι → ℝ)
    (hy : ∑ i, y i ^ 2 = 1) :
    |spectralMoment lam (spectralWeight y) 0| ≤ twoStepMomentEnvelope lam ∧
    |spectralMoment lam (spectralWeight y) 1| ≤ twoStepMomentEnvelope lam ∧
    |spectralMoment lam (spectralWeight y) 2| ≤ twoStepMomentEnvelope lam := by
  have hMone : (1 : ℝ) ≤ twoStepMomentEnvelope lam := by
    unfold twoStepMomentEnvelope
    have : 0 ≤ ∑ i, (1 + |lam i| + lam i ^ 2) := by positivity
    linarith
  have hmoment0 : spectralMoment lam (spectralWeight y) 0 = 1 := by
    rw [spectralMoment_zero]
    simpa [spectralWeight] using hy
  have hbound (j : ℕ) (hj : j = 1 ∨ j = 2) :
      |spectralMoment lam (spectralWeight y) j| ≤ twoStepMomentEnvelope lam := by
    calc
      |spectralMoment lam (spectralWeight y) j| ≤
          ∑ i, |spectralWeight y i * lam i ^ j| := by
        unfold spectralMoment
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (1 + |lam i| + lam i ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [spectralWeight, abs_mul, abs_of_nonneg (sq_nonneg (y i))]
        have hwi := spectralWeight_le_one_of_unit hy i
        unfold spectralWeight at hwi
        rcases hj with rfl | rfl
        · simp only [pow_one]
          calc
            y i ^ 2 * |lam i| ≤ |lam i| := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hwi) (abs_nonneg (lam i))]
            _ ≤ 1 + |lam i| + lam i ^ 2 := by nlinarith [sq_nonneg (lam i)]
        · rw [abs_sq]
          calc
            y i ^ 2 * lam i ^ 2 ≤ lam i ^ 2 := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hwi) (sq_nonneg (lam i))]
            _ ≤ 1 + |lam i| + lam i ^ 2 := by
              nlinarith [abs_nonneg (lam i)]
      _ ≤ twoStepMomentEnvelope lam := by
        unfold twoStepMomentEnvelope
        linarith
  exact ⟨by rw [hmoment0, abs_one]; exact hMone,
    hbound 1 (Or.inl rfl), hbound 2 (Or.inr rfl)⟩

theorem twoMonicEval_sub (lam w v : ι → ℝ) (t : ℝ) :
    twoMonicEval lam w t - twoMonicEval lam v t =
      (twoMonicLinearCoeff lam w - twoMonicLinearCoeff lam v) * t +
        (twoMonicConstantCoeff lam w - twoMonicConstantCoeff lam v) := by
  simp only [twoMonicEval]
  ring

theorem twoMonicCoeffDiff_moment_equations (lam w v : ι → ℝ) :
    let da := twoMonicLinearCoeff lam w - twoMonicLinearCoeff lam v
    let db := twoMonicConstantCoeff lam w - twoMonicConstantCoeff lam v
    (∑ i, w i *
        (twoMonicEval lam w (lam i) - twoMonicEval lam v (lam i))) =
        spectralMoment lam w 1 * da + spectralMoment lam w 0 * db ∧
    (∑ i, w i *
        (twoMonicEval lam w (lam i) - twoMonicEval lam v (lam i)) * lam i) =
        spectralMoment lam w 2 * da + spectralMoment lam w 1 * db := by
  dsimp only
  constructor
  · simp_rw [twoMonicEval_sub]
    unfold spectralMoment
    simp only [pow_one, pow_zero, mul_one]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp_rw [twoMonicEval_sub]
    unfold spectralMoment
    simp only [pow_one]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem two_by_two_cramer_identites
    (m₀ m₁ m₂ da db e₀ e₁ : ℝ)
    (he₀ : e₀ = m₁ * da + m₀ * db)
    (he₁ : e₁ = m₂ * da + m₁ * db) :
    (m₀ * m₂ - m₁ ^ 2) * da = m₀ * e₁ - m₁ * e₀ ∧
      (m₀ * m₂ - m₁ ^ 2) * db = m₂ * e₀ - m₁ * e₁ := by
  constructor <;> rw [he₀, he₁] <;> ring

/-- A quantitative Cramer estimate.  It is stated with separate moment bounds
because the first moment need not be nonnegative in the abstract spectral
model (although the eventual application has positive eigenvalues). -/
theorem two_by_two_cramer_bound
    (m₀ m₁ m₂ da db e₀ e₁ δ M E : ℝ)
    (hδ : 0 < δ) (hdet : δ ≤ m₀ * m₂ - m₁ ^ 2)
    (hm₀ : |m₀| ≤ M) (hm₁ : |m₁| ≤ M) (hm₂ : |m₂| ≤ M)
    (hE : 0 ≤ E) (he₀ : |e₀| ≤ E) (he₁ : |e₁| ≤ E)
    (hEq₀ : e₀ = m₁ * da + m₀ * db)
    (hEq₁ : e₁ = m₂ * da + m₁ * db) :
    |da| ≤ (2 * M * E) / δ ∧ |db| ≤ (2 * M * E) / δ := by
  have hDpos : 0 < m₀ * m₂ - m₁ ^ 2 := hδ.trans_le hdet
  obtain ⟨hda, hdb⟩ :=
    two_by_two_cramer_identites m₀ m₁ m₂ da db e₀ e₁ hEq₀ hEq₁
  have hM : 0 ≤ M := (abs_nonneg m₀).trans hm₀
  have hnuma : |m₀ * e₁ - m₁ * e₀| ≤ 2 * M * E := by
    calc
      |m₀ * e₁ - m₁ * e₀| ≤ |m₀ * e₁| + |m₁ * e₀| := abs_sub _ _
      _ = |m₀| * |e₁| + |m₁| * |e₀| := by rw [abs_mul, abs_mul]
      _ ≤ M * E + M * E := by gcongr
      _ = 2 * M * E := by ring
  have hnumb : |m₂ * e₀ - m₁ * e₁| ≤ 2 * M * E := by
    calc
      |m₂ * e₀ - m₁ * e₁| ≤ |m₂ * e₀| + |m₁ * e₁| := abs_sub _ _
      _ = |m₂| * |e₀| + |m₁| * |e₁| := by rw [abs_mul, abs_mul]
      _ ≤ M * E + M * E := by gcongr
      _ = 2 * M * E := by ring
  have hnuma' : |(m₀ * m₂ - m₁ ^ 2) * da| ≤ 2 * M * E := by
    rw [hda]
    exact hnuma
  have hnumb' : |(m₀ * m₂ - m₁ ^ 2) * db| ≤ 2 * M * E := by
    rw [hdb]
    exact hnumb
  constructor
  · apply (le_div_iff₀ hδ).2
    calc
      |da| * δ ≤ |da| * (m₀ * m₂ - m₁ ^ 2) := by gcongr
      _ = |(m₀ * m₂ - m₁ ^ 2) * da| := by
        rw [abs_mul, abs_of_pos hDpos]
        ring
      _ ≤ 2 * M * E := hnuma'
  · apply (le_div_iff₀ hδ).2
    calc
      |db| * δ ≤ |db| * (m₀ * m₂ - m₁ ^ 2) := by gcongr
      _ = |(m₀ * m₂ - m₁ ^ 2) * db| := by
        rw [abs_mul, abs_of_pos hDpos]
        ring
      _ ≤ 2 * M * E := hnumb'

end

end ProofProject
