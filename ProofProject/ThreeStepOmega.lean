module

public import ProofProject.ThreeStepOrbitEnergy
public import ProofProject.TwoStepOmega

@[expose] public section


/-!
# Nondegeneracy of restart-three omega-limit points

The cubic monic energy has a strictly positive orbit limit.  If a cluster
point were supported on at most three spectral values, the monic polynomial
having precisely those three values as roots would be an admissible
competitor whose energy tends to zero, contradicting minimality of the
canonical cubic.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

/-- The active coordinates of `y` see at most three distinct values of the
fixed spectral list `lam`. -/
def HasAtMostThreeActiveSpectralValues (lam y : ι → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ i, y i ≠ 0 →
    lam i = a ∨ lam i = b ∨ lam i = c

/-- Coefficients, in increasing monomial order, of
`(t-a)(t-b)(t-c)`. -/
def threeRootMonicCoefficients (a b c : ℝ) : Fin 3 → ℝ :=
  ![-(a * b * c), a * b + a * c + b * c, -(a + b + c)]

@[simp]
theorem threeRootMonicCoefficients_zero (a b c : ℝ) :
    threeRootMonicCoefficients a b c 0 = -(a * b * c) := rfl

@[simp]
theorem threeRootMonicCoefficients_one (a b c : ℝ) :
    threeRootMonicCoefficients a b c 1 = a * b + a * c + b * c := rfl

@[simp]
theorem threeRootMonicCoefficients_two (a b c : ℝ) :
    threeRootMonicCoefficients a b c 2 = -(a + b + c) := rfl

theorem generalMonicEval_threeRootMonicCoefficients (a b c t : ℝ) :
    generalMonicEval 3 (threeRootMonicCoefficients a b c) t =
      (t - a) * (t - b) * (t - c) := by
  unfold generalMonicEval lowerPolynomialEval
  simp only [Fin.sum_univ_three, threeRootMonicCoefficients_zero,
    threeRootMonicCoefficients_one, threeRootMonicCoefficients_two]
  norm_num
  ring

/-- A cofinal convergent subsequence of a restart-three spectral orbit cannot
have a limit supported on at most three spectral values. -/
theorem threeStepOrbit_cluster_not_atMostThree_of_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {yStar : ι → ℝ}
    (hyStar : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 yStar)) :
    ¬ HasAtMostThreeActiveSpectralValues lam yStar := by
  rintro ⟨a, b, c, habc⟩
  obtain ⟨H, hHpos, hHtend⟩ := threeStepOrbit_exists_energy_limit hblock
  let competitor : (ι → ℝ) → ℝ := fun z ↦
    ∑ i, spectralWeight z i *
      ((lam i - a) * (lam i - b) * (lam i - c)) ^ 2
  have hbound (k : ℕ) :
      threeStepOrbitEnergy lam y (φ k) ≤ competitor (y (φ k)) := by
    have hk := hblock (φ k)
    have hdet :
        (finiteMomentGram 3 lam (spectralWeight (y (φ k)))).det ≠ 0 :=
      ((isThreeStepSpectralBlock_gram_posDef hk).det_pos).ne'
    have hmin := generalMonicEnergy_minimal 3 lam
      (spectralWeight (y (φ k))) (threeRootMonicCoefficients a b c)
      hdet (fun i ↦ sq_nonneg (y (φ k) i))
    calc
      threeStepOrbitEnergy lam y (φ k) =
          generalMonicEnergy 3 lam (spectralWeight (y (φ k)))
            (generalMonicCoefficients 3 lam
              (spectralWeight (y (φ k)))) := by
        rfl
      _ ≤ generalMonicEnergy 3 lam (spectralWeight (y (φ k)))
          (threeRootMonicCoefficients a b c) := hmin
      _ = competitor (y (φ k)) := by
        dsimp [competitor, generalMonicEnergy]
        apply Finset.sum_congr rfl
        intro i _
        rw [generalMonicEval_threeRootMonicCoefficients]
  have hcompetitorStar : competitor yStar = 0 := by
    dsimp [competitor]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : yStar i = 0
    · simp [spectralWeight, hi]
    · rcases habc i hi with hai | hbi | hci
      · simp [hai]
      · simp [hbi]
      · simp [hci]
  have hcompetitorTend :
      Tendsto (fun k ↦ competitor (y (φ k))) atTop (𝓝 0) := by
    have hcoord (i : ι) :
        Tendsto (fun k ↦ y (φ k) i) atTop (𝓝 (yStar i)) :=
      (continuous_apply i).tendsto yStar |>.comp hyStar
    have hsum : Tendsto (fun k ↦ competitor (y (φ k))) atTop
        (𝓝 (competitor yStar)) := by
      dsimp [competitor, spectralWeight]
      apply tendsto_finsetSum
      intro i _
      exact (hcoord i).pow 2 |>.mul tendsto_const_nhds
    simpa [hcompetitorStar] using hsum
  have henergyTend :
      Tendsto (fun k ↦ threeStepOrbitEnergy lam y (φ k)) atTop (𝓝 H) :=
    hHtend.comp hφ
  have hHnonpos : H ≤ 0 :=
    le_of_tendsto_of_tendsto' henergyTend hcompetitorTend hbound
  exact (not_lt_of_ge hHnonpos) hHpos

/-- Strictly increasing indices are cofinal, giving the usual subsequence
form of the omega-limit exclusion. -/
theorem threeStepOrbit_cluster_not_atMostThree
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {yStar : ι → ℝ}
    (hyStar : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 yStar)) :
    ¬ HasAtMostThreeActiveSpectralValues lam yStar :=
  threeStepOrbit_cluster_not_atMostThree_of_tendsto
    hblock hφ.tendsto_atTop hyStar

/-- A unit vector using more than three spectral values gives a nonsingular
degree-three moment Gram matrix. -/
theorem finiteMomentGram_three_det_ne_zero_of_not_atMostThree
    {lam y : ι → ℝ} (hy : ∑ i, y i ^ 2 = 1)
    (hnot : ¬ HasAtMostThreeActiveSpectralValues lam y) :
    (finiteMomentGram 3 lam (spectralWeight y)).det ≠ 0 := by
  have hi₀ex : ∃ i, y i ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ i, y i ^ 2 = 0 := by simp [hall]
    linarith
  obtain ⟨i₀, hi₀⟩ := hi₀ex
  have hi₁ex : ∃ i, y i ≠ 0 ∧ lam i ≠ lam i₀ := by
    by_contra hex
    apply hnot
    refine ⟨lam i₀, lam i₀, lam i₀, ?_⟩
    intro i hi
    by_cases heq : lam i = lam i₀
    · exact Or.inl heq
    · exfalso
      apply hex
      exact ⟨i, hi, heq⟩
  obtain ⟨i₁, hi₁, hi₁₀⟩ := hi₁ex
  have hi₂ex : ∃ i, y i ≠ 0 ∧ lam i ≠ lam i₀ ∧ lam i ≠ lam i₁ := by
    by_contra hex
    apply hnot
    refine ⟨lam i₀, lam i₁, lam i₁, ?_⟩
    intro i hi
    by_cases heq₀ : lam i = lam i₀
    · exact Or.inl heq₀
    · by_cases heq₁ : lam i = lam i₁
      · exact Or.inr (Or.inl heq₁)
      · exfalso
        apply hex
        exact ⟨i, hi, heq₀, heq₁⟩
  obtain ⟨i₂, hi₂, hi₂₀, hi₂₁⟩ := hi₂ex
  let node : Fin 3 → ι := ![i₀, i₁, i₂]
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam
    (spectralWeight y) node
  · intro j k hjk
    fin_cases j <;> fin_cases k <;>
      simp_all [node, Function.comp_apply]
  · intro i
    exact sq_nonneg (y i)
  · intro j
    fin_cases j
    · simpa [node, spectralWeight] using sq_pos_of_ne_zero hi₀
    · simpa [node, spectralWeight] using sq_pos_of_ne_zero hi₁
    · simpa [node, spectralWeight] using sq_pos_of_ne_zero hi₂

end

end ProofProject
