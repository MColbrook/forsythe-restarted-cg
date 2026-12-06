module

public import RestartedCG.QuarticExampleRawDisplacementStatement

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

theorem prescribedRawChartDisplacement : PrescribedRawChartDisplacement := by
  intro d q a ζ E
  dsimp only
  intro h
  let δ := supplementDyadic (-1000000)
  change ‖ζ‖ + |E 0| + |E 1| ≤ δ at h
  let σ := |ζ 0| + |ζ 1| + |ζ 2| + |ζ 3| + |E 0| + |E 1|
  have hδ : 0 ≤ δ := (zpow_pos (by norm_num) _).le
  have hζ (i : Fin 4) : |ζ i| ≤ ‖ζ‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm ζ i
  have hσ : σ ≤ 4 * δ := by
    change ‖ζ‖ + |E 0| + |E 1| ≤ δ at h
    dsimp only [σ]
    linarith only [hζ 0, hζ 1, hζ 2, hζ 3, h, abs_nonneg (E 0), abs_nonneg (E 1)]
  have hr : |ζ 0 + ζ 1 + ζ 2 + ζ 3 + E 0 + E 1| ≤ σ := by
    calc
      _ ≤ |ζ 0 + ζ 1 + ζ 2 + ζ 3 + E 0| + |E 1| := abs_add_le _ _
      _ ≤ (|ζ 0 + ζ 1 + ζ 2 + ζ 3| + |E 0|) + |E 1| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|ζ 0 + ζ 1 + ζ 2| + |ζ 3|) + |E 0|) + |E 1| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ (((|ζ 0 + ζ 1| + |ζ 2|) + |ζ 3|) + |E 0|) + |E 1| :=
        add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ _ := by unfold σ; gcongr; exact abs_add_le _ _
  let w := prescribedRawWeights d q a ζ E
  let w₀ := prescribedRawWeights d q a 0 0
  have hdiff : w - w₀ = ![0, ζ 0, ζ 1, ζ 2, ζ 3, -(ζ 0 + ζ 1 + ζ 2 + ζ 3 + E 0 + E 1), E 0, E 1] := by
    funext i
    fin_cases i <;> simp [w, w₀, prescribedRawWeights] <;> ring
  change ‖w - w₀‖ ≤ 4 * δ ∧ (∑ i : Fin 8, |(w - w₀) i|) ≤ 8 * δ
  rw [hdiff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hδ)).2
    intro i
    have hξ : |ζ 0 + ζ 1 + ζ 2 + ζ 3 + E 0 + E 1| ≤ 4 * δ := hr.trans hσ
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |(0 : ℝ)| ≤ 4 * δ
      rw [abs_zero]
      positivity
    · change |ζ 0| ≤ 4 * δ
      linarith only [h, hζ 0, hδ, abs_nonneg (E 0), abs_nonneg (E 1)]
    · change |ζ 1| ≤ 4 * δ
      linarith only [h, hζ 1, hδ, abs_nonneg (E 0), abs_nonneg (E 1)]
    · change |ζ 2| ≤ 4 * δ
      linarith only [h, hζ 2, hδ, abs_nonneg (E 0), abs_nonneg (E 1)]
    · change |ζ 3| ≤ 4 * δ
      linarith only [h, hζ 3, hδ, abs_nonneg (E 0), abs_nonneg (E 1)]
    · change |-(ζ 0 + ζ 1 + ζ 2 + ζ 3 + E 0 + E 1)| ≤ 4 * δ
      simpa only [abs_neg] using hξ
    · change |E 0| ≤ 4 * δ
      linarith only [h, hδ, norm_nonneg ζ, abs_nonneg (E 1)]
    · change |E 1| ≤ 4 * δ
      linarith only [h, hδ, norm_nonneg ζ, abs_nonneg (E 0)]
  · have hneg : |-E 1 + (-E 0 + (-ζ 3 + (-ζ 2 + (-ζ 1 + -ζ 0))))| =
        |ζ 0 + ζ 1 + ζ 2 + ζ 3 + E 0 + E 1| := by
      rw [← abs_neg (ζ 0 + ζ 1 + ζ 2 + ζ 3 + E 0 + E 1)]
      congr 1
      ring
    simp [Fin.sum_univ_succ]
    rw [hneg]
    dsimp only [σ] at hr hσ
    linarith only [hr, hσ]

private theorem separationOfCoreBoxes (i j : Fin 6) (hij : i ≠ j) :
    prescribedSelectedUpper (rawCoreIndex i) + 1 < prescribedSelectedLower (rawCoreIndex j) ∨
      prescribedSelectedUpper (rawCoreIndex j) + 1 < prescribedSelectedLower (rawCoreIndex i) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | norm_num [rawCoreIndex, Fin.castLE, prescribedSelectedLower, prescribedSelectedUpper,
        prescribedSelectedIndex, prescribedMinusLower, prescribedMinusUpper]

theorem prescribedCoreSpectralGaps : PrescribedCoreSpectralGaps := by
  intro spectrum hspec i j hij
  have hi := hspec (rawCoreIndex i)
  have hj := hspec (rawCoreIndex j)
  rw [lt_abs]
  rcases separationOfCoreBoxes i j hij with h | h
  · right
    linarith only [hi.2, hj.1, h]
  · left
    linarith only [hi.1, hj.2, h]

end ForsytheCG