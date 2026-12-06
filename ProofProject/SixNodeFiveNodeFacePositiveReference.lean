module

public import ProofProject.SixNodeCompletionClusterMovingRootRegularity
public import ProofProject.FiveNodeCompletionClusterConormal

@[expose] public section


/-!
# Positive reference points on deleted six-node faces

The adjacent five-node endpoint conormal theorem needs one positive point
on the exact recovered sheet.  For either inner pivot gap this point is the
ordinary midpoint reconstruction.  Its positivity follows only from the
alternating five-node nodal-weight signs and the inherited six-node
fixed-sheet cubic signs.
-/

namespace ProofProject

noncomputable section

open Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 5000000

private theorem fiveNodeStrictOrder_injective
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam) :
    Function.Injective lam := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hmono : StrictMono lam := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · simpa using h01
    · simpa using h12
    · simpa using h23
    · simpa using h34
  exact hmono.injective

/-- Midpoint reconstruction on the lower five-node pivot gap. -/
theorem fiveNode_exists_positive_lowerMidpoint_recovery
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam)
    {Q : ℝ[X]} (hQ : Q.IsMonicOfDegree 3)
    (hQ0 : Q.eval (lam 0) < 0)
    (hQ1 : 0 < Q.eval (lam 1))
    (hQ2 : 0 < Q.eval (lam 2))
    (hQ3 : Q.eval (lam 3) < 0)
    (hQ4 : 0 < Q.eval (lam 4)) :
    ∃ theta₀ ∈ Ioo (lam 1) (lam 2), ∃ w₀ : Fin 5 → ℝ,
      (∀ i, 0 < w₀ i) ∧ (∑ i, w₀ i = 1) ∧
        ∀ i, w₀ i = fiveNodeNodalWeight lam i *
          (lam i - theta₀) * Q.eval (lam i) := by
  let theta₀ := (lam 1 + lam 2) / 2
  let w₀ : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i *
    (lam i - theta₀) * Q.eval (lam i)
  have ht : theta₀ ∈ Ioo (lam 1) (lam 2) := by
    dsimp [theta₀]
    constructor <;> linarith [hord.2.1]
  have hwpos : ∀ i, 0 < w₀ i := by
    intro i
    have hc0 := fiveNodeNodalWeight_zero_pos hord
    have hc1 := fiveNodeNodalWeight_one_neg hord
    have hc2 := fiveNodeNodalWeight_two_pos hord
    have hc3 := fiveNodeNodalWeight_three_neg hord
    have hc4 := fiveNodeNodalWeight_four_pos hord
    fin_cases i
    · dsimp [w₀]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc0
        (sub_neg.mpr (hord.1.trans ht.1))) hQ0
    · dsimp [w₀]
      exact mul_pos (mul_pos_of_neg_of_neg hc1 (sub_neg.mpr ht.1)) hQ1
    · dsimp [w₀]
      exact mul_pos (mul_pos hc2 (sub_pos.mpr ht.2)) hQ2
    · dsimp [w₀]
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hc3
        (sub_pos.mpr (ht.2.trans hord.2.2.1))) hQ3
    · dsimp [w₀]
      exact mul_pos (mul_pos hc4
        (sub_pos.mpr (ht.2.trans (hord.2.2.1.trans hord.2.2.2)))) hQ4
  have hFmonic : ((X - C theta₀) * Q).IsMonicOfDegree 4 :=
    (Polynomial.isMonicOfDegree_X_sub_one theta₀).mul hQ
  have hFdegree : ((X - C theta₀) * Q).degree < (5 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hFmonic.monic.ne_zero,
      hFmonic.natDegree_eq]
    norm_num
  have hlagrange := lagrange_five_coeff_four
    (fiveNodeStrictOrder_injective hord) hFdegree
  have hFcoeff : ((X - C theta₀) * Q).coeff 4 = 1 :=
    (Polynomial.isMonicOfDegree_iff ((X - C theta₀) * Q) 4).mp hFmonic |>.2
  have hmass : ∑ i, w₀ i = 1 := by
    rw [← hFcoeff, ← hlagrange]
    apply Finset.sum_congr rfl
    intro i _
    simp [w₀, fiveNodeNodalWeight]
    ring
  exact ⟨theta₀, ht, w₀, hwpos, hmass, fun i ↦ rfl⟩

/-- Midpoint reconstruction on the upper five-node pivot gap. -/
theorem fiveNode_exists_positive_upperMidpoint_recovery
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam)
    {Q : ℝ[X]} (hQ : Q.IsMonicOfDegree 3)
    (hQ0 : Q.eval (lam 0) < 0)
    (hQ1 : 0 < Q.eval (lam 1))
    (hQ2 : Q.eval (lam 2) < 0)
    (hQ3 : Q.eval (lam 3) < 0)
    (hQ4 : 0 < Q.eval (lam 4)) :
    ∃ theta₀ ∈ Ioo (lam 2) (lam 3), ∃ w₀ : Fin 5 → ℝ,
      (∀ i, 0 < w₀ i) ∧ (∑ i, w₀ i = 1) ∧
        ∀ i, w₀ i = fiveNodeNodalWeight lam i *
          (lam i - theta₀) * Q.eval (lam i) := by
  let theta₀ := (lam 2 + lam 3) / 2
  let w₀ : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i *
    (lam i - theta₀) * Q.eval (lam i)
  have ht : theta₀ ∈ Ioo (lam 2) (lam 3) := by
    dsimp [theta₀]
    constructor <;> linarith [hord.2.2.1]
  have hwpos : ∀ i, 0 < w₀ i := by
    intro i
    have hc0 := fiveNodeNodalWeight_zero_pos hord
    have hc1 := fiveNodeNodalWeight_one_neg hord
    have hc2 := fiveNodeNodalWeight_two_pos hord
    have hc3 := fiveNodeNodalWeight_three_neg hord
    have hc4 := fiveNodeNodalWeight_four_pos hord
    fin_cases i
    · dsimp [w₀]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc0
        (sub_neg.mpr (hord.1.trans (hord.2.1.trans ht.1)))) hQ0
    · dsimp [w₀]
      exact mul_pos (mul_pos_of_neg_of_neg hc1
        (sub_neg.mpr (hord.2.1.trans ht.1))) hQ1
    · dsimp [w₀]
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg hc2 (sub_neg.mpr ht.1)) hQ2
    · dsimp [w₀]
      exact mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos hc3 (sub_pos.mpr ht.2)) hQ3
    · dsimp [w₀]
      exact mul_pos (mul_pos hc4
        (sub_pos.mpr (ht.2.trans hord.2.2.2))) hQ4
  have hFmonic : ((X - C theta₀) * Q).IsMonicOfDegree 4 :=
    (Polynomial.isMonicOfDegree_X_sub_one theta₀).mul hQ
  have hFdegree : ((X - C theta₀) * Q).degree < (5 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hFmonic.monic.ne_zero,
      hFmonic.natDegree_eq]
    norm_num
  have hlagrange := lagrange_five_coeff_four
    (fiveNodeStrictOrder_injective hord) hFdegree
  have hFcoeff : ((X - C theta₀) * Q).coeff 4 = 1 :=
    (Polynomial.isMonicOfDegree_iff ((X - C theta₀) * Q) 4).mp hFmonic |>.2
  have hmass : ∑ i, w₀ i = 1 := by
    rw [← hFcoeff, ← hlagrange]
    apply Finset.sum_congr rfl
    intro i _
    simp [w₀, fiveNodeNodalWeight]
    ring
  exact ⟨theta₀, ht, w₀, hwpos, hmass, fun i ↦ rfl⟩

/-! ## References inherited from a six-node fixed sheet -/

/-- Deleting an upper-root endpoint (`3` or `4`) leaves exactly the lower
five-node sign pattern needed for the midpoint reference. -/
theorem sixNode_exists_positive_lowerFaceReference
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {Q : ℝ[X]} (hQmonic : Q.IsMonicOfDegree 3)
    (hQsign : SixNodeFixedSheetCubicSigns mu Q)
    {alpha : Fin 6} {sigma : ℝ}
    (hsigma : sigma ∈ Icc (mu 3) (mu 4))
    (halpha : mu alpha = sigma) :
    ∃ theta₀ ∈ Ioo
        (sixNodeFaceSpectrum alpha mu 1)
        (sixNodeFaceSpectrum alpha mu 2),
      ∃ w₀ : Fin 5 → ℝ,
        (∀ i, 0 < w₀ i) ∧ (∑ i, w₀ i = 1) ∧
          ∀ i, w₀ i =
            fiveNodeNodalWeight (sixNodeFaceSpectrum alpha mu) i *
              (sixNodeFaceSpectrum alpha mu i - theta₀) *
                Q.eval (sixNodeFaceSpectrum alpha mu i) := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  rcases hQsign with ⟨hQ0, hQ1, hQ2, hQ3, hQ4, hQ5⟩
  fin_cases alpha
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have : mu 0 < sigma := h01.trans (h12.trans (h23.trans_le hsigma.1))
    linarith
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have : mu 1 < sigma := h12.trans (h23.trans_le hsigma.1)
    linarith
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (2 : Fin 6) = sigma := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : mu 2 < sigma := h23.trans_le hsigma.1
    linarith
  · apply fiveNode_exists_positive_lowerMidpoint_recovery
    · simpa [FiveNodeStrictOrder, sixNodeFaceSpectrum, Fin.succAbove] using
        And.intro h01 (And.intro h12 (And.intro (h23.trans h34) h45))
    · exact hQmonic
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ0
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ1
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ2
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ4
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ5
  · apply fiveNode_exists_positive_lowerMidpoint_recovery
    · simpa [FiveNodeStrictOrder, sixNodeFaceSpectrum, Fin.succAbove] using
        And.intro h01 (And.intro h12 (And.intro h23 (h34.trans h45)))
    · exact hQmonic
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ0
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ1
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ2
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ3
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ5
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (5 : Fin 6) = sigma := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : sigma < mu 5 := hsigma.2.trans_lt h45
    linarith

/-- Deleting a lower-root endpoint (`1` or `2`) leaves the reflected upper
five-node sign pattern. -/
theorem sixNode_exists_positive_upperFaceReference
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {Q : ℝ[X]} (hQmonic : Q.IsMonicOfDegree 3)
    (hQsign : SixNodeFixedSheetCubicSigns mu Q)
    {alpha : Fin 6} {rho : ℝ}
    (hrho : rho ∈ Icc (mu 1) (mu 2))
    (halpha : mu alpha = rho) :
    ∃ theta₀ ∈ Ioo
        (sixNodeFaceSpectrum alpha mu 2)
        (sixNodeFaceSpectrum alpha mu 3),
      ∃ w₀ : Fin 5 → ℝ,
        (∀ i, 0 < w₀ i) ∧ (∑ i, w₀ i = 1) ∧
          ∀ i, w₀ i =
            fiveNodeNodalWeight (sixNodeFaceSpectrum alpha mu) i *
              (sixNodeFaceSpectrum alpha mu i - theta₀) *
                Q.eval (sixNodeFaceSpectrum alpha mu i) := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  rcases hQsign with ⟨hQ0, hQ1, hQ2, hQ3, hQ4, hQ5⟩
  fin_cases alpha
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have : mu 0 < rho := h01.trans_le hrho.1
    linarith
  · apply fiveNode_exists_positive_upperMidpoint_recovery
    · simpa [FiveNodeStrictOrder, sixNodeFaceSpectrum, Fin.succAbove] using
        And.intro (h01.trans h12) (And.intro h23 (And.intro h34 h45))
    · exact hQmonic
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ0
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ2
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ3
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ4
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ5
  · apply fiveNode_exists_positive_upperMidpoint_recovery
    · simpa [FiveNodeStrictOrder, sixNodeFaceSpectrum, Fin.succAbove] using
        And.intro h01 (And.intro (h12.trans h23) (And.intro h34 h45))
    · exact hQmonic
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ0
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ1
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ3
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ4
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hQ5
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (3 : Fin 6) = rho := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : rho < mu 3 := hrho.2.trans_lt h23
    linarith
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (4 : Fin 6) = rho := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : rho < mu 4 := hrho.2.trans_lt (h23.trans h34)
    linarith
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (5 : Fin 6) = rho := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : rho < mu 5 := hrho.2.trans_lt (h23.trans (h34.trans h45))
    linarith

end

end ProofProject
