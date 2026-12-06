module

public import RestartedCG.QuarticExampleDataStatement
public import RestartedCG.PrescribedParametricDiagonalStatement
public import RestartedCG.SupplementDyadic
public import ProofProject.RestartFourRootBranchConstruction

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject
open scoped BigOperators

private theorem minusBox_contains_branch {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    restartFourMinusRootBranch q i ∈ prescribedMinusBox i := by
  have h := (restartFourMinusRootBranch_spec hq i).1
  have hlo : prescribedMinusLower i ≤ restartFourMinusRootLower i := by
    fin_cases i <;> norm_num [prescribedMinusLower, restartFourMinusRootLower]
  have hhi : restartFourMinusRootUpper i ≤ prescribedMinusUpper i := by
    fin_cases i <;> norm_num [prescribedMinusUpper, restartFourMinusRootUpper]
  exact ⟨hlo.trans h.1.le, h.2.le.trans hhi⟩

private theorem plusBox_contains_branch {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    restartFourPlusRootBranch q i ∈ prescribedPlusBox i := by
  have h := (restartFourPlusRootBranch_spec hq i).1
  have hlo : prescribedPlusLower i ≤ restartFourPlusRootLower i := by
    fin_cases i <;> norm_num [prescribedPlusLower, restartFourPlusRootLower]
  have hhi : restartFourPlusRootUpper i ≤ prescribedPlusUpper i := by
    fin_cases i <;> norm_num [prescribedPlusUpper, restartFourPlusRootUpper]
  exact ⟨hlo.trans h.1.le, h.2.le.trans hhi⟩

private theorem minusBox_separation (i j : Fin 8) (hij : i ≠ j) :
    prescribedMinusUpper i < prescribedMinusLower j ∨
      prescribedMinusUpper j < prescribedMinusLower i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [prescribedMinusUpper, prescribedMinusLower] at *

private theorem plusBox_separation (i j : Fin 8) (hij : i ≠ j) :
    prescribedPlusUpper i < prescribedPlusLower j ∨
      prescribedPlusUpper j < prescribedPlusLower i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [prescribedPlusUpper, prescribedPlusLower] at *

private theorem rootBox_unique (P : ℝ[X]) (r lo hi : Fin 8 → ℝ)
    (hP : P = ∏ i : Fin 8, (X - C (r i)))
    (hbox : ∀ i, r i ∈ Set.Icc (lo i) (hi i))
    (hsep : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i)
    (hroot : ∀ i, P.eval (r i) = 0) (i : Fin 8) :
    ∃! x, x ∈ Set.Icc (lo i) (hi i) ∧ P.eval x = 0 := by
  refine ⟨r i, ⟨hbox i, hroot i⟩, ?_⟩
  intro t ht
  have ht₀ := ht.2
  rw [hP, eval_prod] at ht₀
  simp only [eval_sub, eval_X, eval_C] at ht₀
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp ht₀
  have htj := sub_eq_zero.mp hj
  subst t
  by_contra hn
  have hji : j ≠ i := fun h ↦ hn (congrArg r h)
  rcases hsep j i hji with h | h
  · exact (not_lt_of_ge (ht.1.1.trans (hbox j).2)) h
  · exact (not_lt_of_ge ((hbox j).1.trans ht.1.2)) h

theorem prescribedSpectralRootBoxes : PrescribedSpectralRootBoxes := by
  intro q hq
  constructor
  · exact rootBox_unique (restartFourFminus q) (restartFourMinusRootBranch q)
      prescribedMinusLower prescribedMinusUpper (restartFourFminus_orderedRootFactorization hq).2
      (minusBox_contains_branch hq) minusBox_separation (restartFourFminus_eval_minusRootBranch hq)
  · exact rootBox_unique (restartFourFplus q) (restartFourPlusRootBranch q)
      prescribedPlusLower prescribedPlusUpper (restartFourFplus_orderedRootFactorization hq).2
      (plusBox_contains_branch hq) plusBox_separation (restartFourFplus_eval_plusRootBranch hq)

private theorem nodeBox_eq (i : Fin 8) :
    prescribedSelectedBox i = Set.Icc (prescribedSelectedLower i) (prescribedSelectedUpper i) := rfl

private theorem nodeBox_separated (i j : Fin 8) (hij : i ≠ j) :
    prescribedSelectedUpper i < prescribedSelectedLower j ∨ prescribedSelectedUpper j < prescribedSelectedLower i := by
  fin_cases i <;> fin_cases j <;> norm_num [prescribedSelectedLower, prescribedSelectedUpper, prescribedSelectedIndex, Matrix.cons_val_succ', Matrix.cons_val_zero', prescribedMinusLower, prescribedMinusUpper, prescribedPlusLower, prescribedPlusUpper] at *

private theorem nodeBox_range (i : Fin 8) (x : ℝ) (hx : x ∈ prescribedSelectedBox i) :
    x + 5 ∈ Set.Ioo 1 10 := by
  rw [nodeBox_eq] at hx
  have hlo : -4 < prescribedSelectedLower i := by fin_cases i <;> norm_num [prescribedSelectedLower, prescribedSelectedIndex, Matrix.cons_val_succ', Matrix.cons_val_zero', prescribedMinusLower, prescribedPlusLower]
  have hhi : prescribedSelectedUpper i < 5 := by fin_cases i <;> norm_num [prescribedSelectedUpper, prescribedSelectedIndex, Matrix.cons_val_succ', Matrix.cons_val_zero', prescribedMinusUpper, prescribedPlusUpper]
  exact ⟨by linarith only [hlo, hx.1], by linarith only [hhi, hx.2]⟩

private theorem selectedRootExistsUnique (q : ℝ) (hq : q ∈ restartFourQInterval) :
    ∀ i, ∃! x, x ∈ prescribedSelectedBox i ∧ (prescribedSelectedPolynomial q i).eval x = 0 := by
  intro i
  have hc := (prescribedSpectralRootBoxes q hq).1
  have hg := (prescribedSpectralRootBoxes q hq).2
  by_cases hi : i.val < 6
  · simp only [prescribedSelectedBox, prescribedSelectedLower, prescribedSelectedUpper,
      prescribedSelectedPolynomial, if_pos hi]
    exact hc (prescribedSelectedIndex i)
  · simp only [prescribedSelectedBox, prescribedSelectedLower, prescribedSelectedUpper,
      prescribedSelectedPolynomial, if_neg hi]
    exact hg (prescribedSelectedIndex i)

theorem prescribedSPDDiagonal : PrescribedSPDDiagonal := by
  classical
  intro q hq
  let ξ (i : Fin 8) : ℝ := Classical.choose (selectedRootExistsUnique q hq i)
  have hξ (i : Fin 8) : ξ i ∈ prescribedSelectedBox i ∧
      (prescribedSelectedPolynomial q i).eval (ξ i) = 0 :=
    (Classical.choose_spec (selectedRootExistsUnique q hq i)).1
  let spectrum (i : Fin 8) := ξ i + 5
  have hspectrum_sub (i : Fin 8) : spectrum i - 5 = ξ i := add_sub_cancel_right _ _
  have hspectrum_range (i : Fin 8) : spectrum i ∈ Set.Ioo 1 10 := nodeBox_range i (ξ i) (hξ i).1
  refine ⟨spectrum, ⟨(fun i ↦ by rw [hspectrum_sub]; exact hξ i), ?_, hspectrum_range, ?_⟩, ?_⟩
  · intro i j hij
    by_contra hn
    have hx : ξ i = ξ j := by
      change ξ i + 5 = ξ j + 5 at hij
      linarith
    have hi := (hξ i).1
    have hj := (hξ j).1
    rw [nodeBox_eq] at hi hj
    rcases nodeBox_separated i j hn with h | h
    · linarith only [hi.2, hj.1, hx, h]
    · linarith only [hj.2, hi.1, hx, h]
  · exact Matrix.posDef_diagonal_iff.mpr fun i ↦ zero_lt_one.trans (hspectrum_range i).1
  · intro v hv
    funext i
    have he := (Classical.choose_spec (selectedRootExistsUnique q hq i)).2 (v i - 5) (hv.1 i)
    change v i - 5 = ξ i at he
    change v i = ξ i + 5
    linarith

theorem prescribedParametricDiagonalAux : PrescribedParametricDiagonal := by
  intro q hq
  let v := fun i ↦ prescribedParametricNode i q
  have hroot (i : Fin 8) :
      v i - 5 ∈ prescribedSelectedBox i ∧
      (prescribedSelectedPolynomial q i).eval (v i - 5) = 0 := by
    by_cases hi : i.val < 6
    · simpa [v, prescribedParametricNode, prescribedSelectedBox, prescribedSelectedLower,
        prescribedSelectedUpper, prescribedSelectedPolynomial, prescribedMinusBox, hi] using
        And.intro (minusBox_contains_branch hq (prescribedSelectedIndex i))
          (restartFourFminus_eval_minusRootBranch hq (prescribedSelectedIndex i))
    · simpa [v, prescribedParametricNode, prescribedSelectedBox, prescribedSelectedLower,
        prescribedSelectedUpper, prescribedSelectedPolynomial, prescribedPlusBox, hi] using
        And.intro (plusBox_contains_branch hq (prescribedSelectedIndex i))
          (restartFourFplus_eval_plusRootBranch hq (prescribedSelectedIndex i))
  obtain ⟨spectrum, hspectrum, _⟩ := prescribedSPDDiagonal q hq
  have heq : v = spectrum := by
    funext i
    obtain ⟨r, _, h_unique⟩ := selectedRootExistsUnique q hq i
    have h := (h_unique (v i - 5) (hroot i)).trans
      (h_unique (spectrum i - 5) (hspectrum.1 i)).symm
    linarith
  change (∀ i, v i - 5 ∈ prescribedSelectedBox i ∧
      (prescribedSelectedPolynomial q i).eval (v i - 5) = 0) ∧
    Function.Injective v ∧ (∀ i, v i ∈ Set.Ioo 1 10) ∧ (Matrix.diagonal v).PosDef
  rw [heq]
  exact hspectrum

theorem prescribedParameterWindow : PrescribedParameterWindow := by
  intro d hd μ hμ
  obtain ⟨_, _, _, _, _, _, _, hlo, hhi, _⟩ := hd
  have hr : prescribedHopfRadius < supplementDyadic (-41) :=
    supplementHopfContractionScalars.2.2.2.1
  have he : supplementDyadic (-41) = 1 / (2 : ℝ) ^ 41 := by norm_num [supplementDyadic]
  rw [he] at hr
  have hμ' := abs_le.mp hμ
  exact ⟨by linarith only [hlo, hr, hμ'.1], by linarith only [hhi, hr, hμ'.2]⟩

theorem prescribedPositiveResidual : PrescribedPositiveResidual := by
  intro w hw hsum
  let b (i : Fin 8) := Real.sqrt (w i)
  have hb (i : Fin 8) : 0 < b i ∧ (b i) ^ 2 = w i :=
    ⟨Real.sqrt_pos.2 (hw i), Real.sq_sqrt (hw i).le⟩
  refine ⟨b, ⟨hb, ?_⟩, ?_⟩
  · calc
      ∑ i, (b i) ^ 2 = ∑ i, w i := Finset.sum_congr rfl (fun i _ ↦ (hb i).2)
      _ = 1 := hsum
  · intro b' hb'
    funext i
    have hf : (b' i - b i) * (b' i + b i) = 0 := by
      nlinarith only [(hb i).2, (hb'.1 i).2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
      (add_pos (hb'.1 i).1 (hb i).1).ne')

end ForsytheCG
