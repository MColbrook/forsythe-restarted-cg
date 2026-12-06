module

public import ProofProject.OneStepDegreeElevationNewRoots
public import ProofProject.RestartFourPolynomialInfrastructure

@[expose] public section


/-!
# Full equality-sheet root allocation for one-step elevation

This file turns the analytic old- and new-root branches into the exact
degree-`2r+2` factorisation required in the degree elevation. It is still only the scalar
root-continuation part of the eventual shadow constructor: positivity of the
two phase weights, kernel convergence, Hopf persistence, and shadowing remain
separate obligations.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

/-- Append the two new equality-sheet roots after the ordered bounded roots. -/
def oneStepAllMinusSheetRoots
    {n r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 : ℝ) (root : Fin n → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc
    (Fin.snoc
      (oneStepNormalizedElevationOldRootFamily
        P Q C0 1 root hsimple epsilon)
      (oneStepLeftNewRoot hr hP hQ C0 1 epsilon))
    (oneStepRightNewRoot hr hP hQ C0 1 epsilon)

theorem finSnocSnoc_injective_of_lt
    {n : ℕ} {f : Fin n → ℝ} {left right : ℝ}
    (hf : Function.Injective f) (hleft : ∀ i, f i < left)
    (hlr : left < right) :
    Function.Injective (Fin.snoc (Fin.snoc f left) right) := by
  have hleftRange : left ∉ Set.range f := by
    rintro ⟨i, hi⟩
    exact (ne_of_lt (hleft i)) hi
  have hfirst : Function.Injective (Fin.snoc f left) :=
    Fin.snoc_injective_of_injective hf hleftRange
  apply Fin.snoc_injective_of_injective hfirst
  rintro ⟨i, hi⟩
  induction i using Fin.lastCases with
  | last =>
      simp only [Fin.snoc_last] at hi
      exact (ne_of_lt hlr) hi
  | cast i =>
      simp only [Fin.snoc_castSucc] at hi
      exact (ne_of_lt ((hleft i).trans hlr)) hi

/-- The continued old equality roots and the two new distant equality roots
are pairwise distinct for every sufficiently small positive inverse
distance.  This is separated from the full factorisation theorem so that a
one-step scalar configuration can retain simplicity and be elevated again. -/
theorem oneStepAllMinusSheetRoots_eventually_injective
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    {C0 : ℝ} (hC0 : 0 < C0) {root : Fin (2 * r) → ℝ}
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (hrootInjective : Function.Injective root) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      Function.Injective
        (oneStepAllMinusSheetRoots
          hr hP hQ C0 root hsimple epsilon) := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hinjectiveEvent :=
    (oneStepNormalizedElevationOldRootFamily_eventually_injective
      (P := P) (Q := Q) (C0 := C0) (sheet := 1) (root := root)
      hsimple hrootInjective).filter_mono hwithin
  filter_upwards [
      hinjectiveEvent,
      oneStepOldRootFamily_eventually_lt_leftNewRoot
        hr hP hQ C0 1 root hsimple,
      oneStepMinusNewRoots_eventually_straddle_phase_roots
        hr hP hQ hC0] with epsilon horder holdleft hstraddle
  rcases hstraddle with ⟨hleftR, hRoneRight⟩
  have hleftRight :
      oneStepLeftNewRoot hr hP hQ C0 1 epsilon <
        oneStepRightNewRoot hr hP hQ C0 1 epsilon := by
    exact hleftR.trans (lt_add_one epsilon⁻¹) |>.trans hRoneRight
  unfold oneStepAllMinusSheetRoots
  exact finSnocSnoc_injective_of_lt horder holdleft hleftRight

/-- For every sufficiently large elevation distance, the displayed bounded
branches together with the two scaled distant branches are all roots of the
monic equality polynomial.  Since their count is its degree and they are
injective, the resulting factorisation is exact. -/
theorem oneStepElevatedMinusPolynomial_eventually_full_root_factorization
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    {C0 : ℝ} (hC0 : 0 < C0) {root : Fin (2 * r) → ℝ}
    (hroot : ∀ i, P.eval (root i) * Q.eval (root i) = C0)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (hrootInjective : Function.Injective root) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      oneStepElevatedP epsilon⁻¹ P * oneStepElevatedQ epsilon⁻¹ Q -
          C (oneStepElevatedC epsilon⁻¹ C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepAllMinusSheetRoots
            hr hP hQ C0 root hsimple epsilon i)) := by
  have hroot' : ∀ i, P.eval (root i) * Q.eval (root i) = 1 * C0 := by
    simpa using hroot
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hinjectiveEvent :=
    (oneStepNormalizedElevationOldRootFamily_eventually_injective
      (P := P) (Q := Q) (C0 := C0) (sheet := 1) (root := root)
      hsimple hrootInjective).filter_mono hwithin
  filter_upwards [
      hinjectiveEvent,
      oneStepNormalizedElevationOldRootFamily_eventually_elevated_eval_eq_zero
        hroot' hsimple,
      oneStepLeftNewRoot_eventually_elevated_eval_eq_zero hr hP hQ C0 1,
      oneStepRightNewRoot_eventually_elevated_eval_eq_zero hr hP hQ C0 1,
      oneStepOldRootFamily_eventually_lt_leftNewRoot
        hr hP hQ C0 1 root hsimple,
      oneStepMinusNewRoots_eventually_straddle_phase_roots hr hP hQ hC0,
      self_mem_nhdsWithin] with epsilon horder hold hleft hright holdleft
        hstraddle hepsilon
  rcases hstraddle with ⟨hleftR, hRoneRight⟩
  have hepsilon_pos : 0 < epsilon := by
    simpa only [Set.mem_Ioi] using hepsilon
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon_pos
  have hR : epsilon⁻¹ ≠ 0 := inv_ne_zero hepsilon0
  have hRone : epsilon⁻¹ + 1 ≠ 0 := by
    have : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon_pos
    linarith
  have hleftRight :
      oneStepLeftNewRoot hr hP hQ C0 1 epsilon <
        oneStepRightNewRoot hr hP hQ C0 1 epsilon := by
    exact hleftR.trans (lt_add_one epsilon⁻¹) |>.trans hRoneRight
  have hinjective : Function.Injective
      (oneStepAllMinusSheetRoots hr hP hQ C0 root hsimple epsilon) := by
    unfold oneStepAllMinusSheetRoots
    exact finSnocSnoc_injective_of_lt horder holdleft hleftRight
  have hconvert {t : ℝ}
      (ht : (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C C0).eval t = 0) :
      (oneStepElevatedP epsilon⁻¹ P * oneStepElevatedQ epsilon⁻¹ Q -
          C (oneStepElevatedC epsilon⁻¹ C0)).eval t = 0 := by
    have ht' :
        (oneStepNormalizedElevatedP epsilon⁻¹ P *
            oneStepNormalizedElevatedQ epsilon⁻¹ Q - C (1 * C0)).eval t = 0 := by
      simpa using ht
    have := (oneStepNormalizedElevated_sheet_eval_eq_zero_iff
      hR hRone P Q).mp ht'
    simpa using this
  have hallroot : ∀ i,
      (oneStepElevatedP epsilon⁻¹ P * oneStepElevatedQ epsilon⁻¹ Q -
          C (oneStepElevatedC epsilon⁻¹ C0)).eval
        (oneStepAllMinusSheetRoots
          hr hP hQ C0 root hsimple epsilon i) = 0 := by
    intro i
    induction i using Fin.lastCases with
    | last =>
        simpa [oneStepAllMinusSheetRoots] using
          hconvert (by simpa using hright)
    | cast i =>
        induction i using Fin.lastCases with
        | last =>
            simpa [oneStepAllMinusSheetRoots] using
              hconvert (by simpa using hleft)
        | cast i =>
            simpa [oneStepAllMinusSheetRoots] using
              hconvert (by simpa using hold i)
  let elevated := oneStepElevatedP epsilon⁻¹ P *
    oneStepElevatedQ epsilon⁻¹ Q - C (oneStepElevatedC epsilon⁻¹ C0)
  have helevated :=
    oneStepElevatedMinusPolynomial_isMonicOfDegree hP hQ epsilon⁻¹ C0
  exact monic_eq_finprod_X_sub_C_of_natDegree_eq elevated
    (oneStepAllMinusSheetRoots hr hP hQ C0 root hsimple epsilon)
    helevated.monic helevated.natDegree_eq hinjective hallroot

end

end ProofProject
