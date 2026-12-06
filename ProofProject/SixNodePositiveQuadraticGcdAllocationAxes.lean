module

public import ProofProject.SixNodePositiveQuadraticGcdHorizontalPreChart
public import ProofProject.SixNodePositiveTangentCornerJet
public import ProofProject.CanonicalTranslation

@[expose] public section


/-!
# Positive free-quadratic allocation axes

The same and mixed cubic allocations remain actual zero-normal fixed-sheet
weights when the two lower coefficients of the recovered monic quadratic
are varied freely.  These two three-parameter families fill the `v = 0`
and `u = 0` axes of the positive crossed `(P,K)` chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

/-- The two free recovered-quadratic coefficients together with one
allocation parameter. -/
abbrev SixNodePositiveQuadraticGcdAxisParameter := (ℝ × ℝ) × ℝ

/-- Vary the two lower coefficients of the recovered monic quadratic. -/
def sixNodePositiveFreeRecoveredQuadratic
    (lam base : Fin 6 → ℝ) (k : Fin 2 → ℝ) : Polynomial ℝ :=
  generalMonicPolynomial 2 (fun j ↦
    (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) + k j)

theorem sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree
    (lam base : Fin 6 → ℝ) (k : Fin 2 → ℝ) :
    (sixNodePositiveFreeRecoveredQuadratic lam base k).IsMonicOfDegree 2 :=
  generalMonicPolynomial_isMonicOfDegree (by norm_num) _

@[simp] theorem sixNodePositiveFreeRecoveredQuadratic_coeff
    (lam base : Fin 6 → ℝ) (k : Fin 2 → ℝ) (j : Fin 2) :
    (sixNodePositiveFreeRecoveredQuadratic lam base k).coeff (j : ℕ) =
      (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) + k j := by
  rw [sixNodePositiveFreeRecoveredQuadratic, generalMonicPolynomial,
    Polynomial.coeff_add]
  have hj : (Polynomial.X ^ 2 : ℝ[X]).coeff (j : ℕ) = 0 := by
    rw [Polynomial.coeff_X_pow, if_neg]
    exact Nat.ne_of_lt j.isLt
  rw [hj, zero_add, finsetSum_coeff]
  classical
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl]
    ring
  · intro i _hi hij
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [if_neg]
    · ring
    · intro hcoe
      apply hij
      exact Fin.ext hcoe.symm
  · simp

@[simp] theorem sixNodePositiveFreeRecoveredQuadratic_zero
    {lam base : Fin 6 → ℝ}
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2) :
    sixNodePositiveFreeRecoveredQuadratic lam base 0 =
      sixNodeExplicitRecoveredQuadratic lam base := by
  let K := sixNodeExplicitRecoveredQuadratic lam base
  have hfree := sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree
    lam base 0
  apply Polynomial.ext
  intro n
  by_cases hn : n < 2
  · let j : Fin 2 := ⟨n, hn⟩
    change (sixNodePositiveFreeRecoveredQuadratic lam base 0).coeff
        (j : ℕ) = K.coeff (j : ℕ)
    rw [sixNodePositiveFreeRecoveredQuadratic_coeff]
    simp [K]
  by_cases heq : n = 2
  · subst n
    exact ((Polynomial.isMonicOfDegree_iff _ 2).mp hfree).2.trans
      ((Polynomial.isMonicOfDegree_iff _ 2).mp hK).2.symm
  · have hlt : 2 < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (hfree.natDegree_eq.trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (hK.natDegree_eq.trans_lt hlt)]

/-- Turn a mass-one weight into its displacement in the affine probability
chart. -/
def sixNodeProbabilityTangentOfWeight
    (base w : Fin 6 → ℝ)
    (hbase : ∑ i : Fin 6, base i = 1)
    (hw : ∑ i : Fin 6, w i = 1) : SixNodeProbabilityTangent :=
  ⟨w - base, by
    change ∑ i : Fin 6, (w i - base i) = 0
    rw [Finset.sum_sub_distrib, hw, hbase, sub_self]⟩

@[simp] theorem sixNodeProbabilityAffineChart_tangentOfWeight
    (base w : Fin 6 → ℝ)
    (hbase : ∑ i : Fin 6, base i = 1)
    (hw : ∑ i : Fin 6, w i = 1) :
    sixNodeProbabilityAffineChart base
      (sixNodeProbabilityTangentOfWeight base w hbase hw) = w := by
  funext i
  change base i + (w i - base i) = w i
  ring

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- Same-allocation weight with both recovered-quadratic coefficients free. -/
def positiveSameFreeKWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ)
    (p : SixNodePositiveQuadraticGcdAxisParameter) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodePositiveFreeRecoveredQuadratic lam base ![p.1.1, p.1.2])
    (sixNodeQuadraticGcdSameRight (d.root p.2))

/-- The complementary same-allocation weight. -/
def positiveSameFreeKWeightSwap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ)
    (p : SixNodePositiveQuadraticGcdAxisParameter) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodePositiveFreeRecoveredQuadratic lam base ![p.1.1, p.1.2])
    (sixNodeQuadraticGcdSameLeft (d.root p.2))

theorem positiveSameFreeKWeight_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) :
    ContDiffAt ℝ ⊤ (d.positiveSameFreeKWeight lam base) 0 := by
  rw [contDiffAt_pi]
  intro i
  have hK : ContDiffAt ℝ ⊤ (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
      (sixNodePositiveFreeRecoveredQuadratic lam base
        ![p.1.1, p.1.2]).eval (lam i)) 0 := by
    simp only [sixNodePositiveFreeRecoveredQuadratic,
      generalMonicPolynomial_eval, generalMonicEval, lowerPolynomialEval,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hQouter : ContDiffAt ℝ ⊤
      (fun q : ℝ ↦
        (sixNodeQuadraticGcdSameRight (d.root q)).eval (lam i)) 0 :=
    (d.sameRight_eval_analyticAt (lam i)).contDiffAt
  have hQ : ContDiffAt ℝ ⊤
      (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
        (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam i)) 0 := by
    exact hQouter.comp
      (f := fun p : SixNodePositiveQuadraticGcdAxisParameter ↦ p.2) 0
        (by fun_prop)
  change ContDiffAt ℝ ⊤ (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
    sixNodeNodalWeight lam i *
      (sixNodePositiveFreeRecoveredQuadratic lam base
        ![p.1.1, p.1.2]).eval (lam i) *
      (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam i)) 0
  simpa only [positiveSameFreeKWeight, sixNodeFixedFactorWeight] using
    (contDiffAt_const.mul hK).mul hQ

theorem positiveSameFreeKWeightSwap_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) :
    ContDiffAt ℝ ⊤ (d.positiveSameFreeKWeightSwap lam base) 0 := by
  rw [contDiffAt_pi]
  intro i
  have hK : ContDiffAt ℝ ⊤ (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
      (sixNodePositiveFreeRecoveredQuadratic lam base
        ![p.1.1, p.1.2]).eval (lam i)) 0 := by
    simp only [sixNodePositiveFreeRecoveredQuadratic,
      generalMonicPolynomial_eval, generalMonicEval, lowerPolynomialEval,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hPouter : ContDiffAt ℝ ⊤
      (fun q : ℝ ↦
        (sixNodeQuadraticGcdSameLeft (d.root q)).eval (lam i)) 0 :=
    (d.sameLeft_eval_analyticAt (lam i)).contDiffAt
  have hP : ContDiffAt ℝ ⊤
      (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
        (sixNodeQuadraticGcdSameLeft (d.root p.2)).eval (lam i)) 0 := by
    exact hPouter.comp
      (f := fun p : SixNodePositiveQuadraticGcdAxisParameter ↦ p.2) 0
        (by fun_prop)
  change ContDiffAt ℝ ⊤ (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
    sixNodeNodalWeight lam i *
      (sixNodePositiveFreeRecoveredQuadratic lam base
        ![p.1.1, p.1.2]).eval (lam i) *
      (sixNodeQuadraticGcdSameLeft (d.root p.2)).eval (lam i)) 0
  simpa only [positiveSameFreeKWeightSwap, sixNodeFixedFactorWeight] using
    (contDiffAt_const.mul hK).mul hP

/-- Local actual-data statement sufficient to identify the same axis in
the positive crossed chart. -/
theorem eventually_positiveSameFreeKWeight_actual
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodeCanonicalCubic lam (d.positiveSameFreeKWeight lam base p) =
          sixNodeQuadraticGcdSameLeft (d.root p.2) ∧
        sixNodeExplicitRecoveredQuadratic lam
            (d.positiveSameFreeKWeight lam base p) =
          sixNodePositiveFreeRecoveredQuadratic lam base
            ![p.1.1, p.1.2] ∧
        sixNodeExplicitFactorNormal lam
            (d.positiveSameFreeKWeight lam base p) = 0 := by
  let W := d.positiveSameFreeKWeight lam base
  let W₁ := d.positiveSameFreeKWeightSwap lam base
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbasePos
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hbasePos).ne'
  have hnextPos := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hbasePos hbaseFixed
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have hKbase : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hbasePos
  have hWzero : W 0 = base := by
    change sixNodeFixedFactorWeight lam
      (sixNodePositiveFreeRecoveredQuadratic lam base 0)
      (sixNodeQuadraticGcdSameRight (d.root 0)) = base
    rw [sixNodePositiveFreeRecoveredQuadratic_zero hKbase, hQzero]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hbaseFixed
  have hfixedZero : sixNodeQuadraticGcdSameLeft (d.root 0) *
        sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hbaseFixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hfreeZero : sixNodePositiveFreeRecoveredQuadratic lam base
        ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
          ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)] =
      sixNodeExplicitRecoveredQuadratic lam base := by
    have hzeroVector :
        (![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
          ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)] : Fin 2 → ℝ) = 0 := by
      funext j
      fin_cases j <;> rfl
    rw [hzeroVector]
    exact sixNodePositiveFreeRecoveredQuadratic_zero hKbase
  have hdetArgument : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (sixNodeQuadraticGcdSameRight (d.root 0)))).det ≠ 0 := by
    change (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (sixNodeQuadraticGcdSameRight (d.root 0)))).det ≠ 0
    rw [← hfreeZero]
    change (finiteMomentGram 3 lam (W 0)).det ≠ 0
    exact hdetWzero
  have hmapZero := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root 0))
      hKbase henergy hfixedZero hdetArgument
  have hmapZero' : threeStepWeightMap lam (W 0) = W₁ 0 := by
    change threeStepWeightMap lam
      (sixNodeFixedFactorWeight lam
        (sixNodePositiveFreeRecoveredQuadratic lam base
          ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
            ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)])
        (sixNodeQuadraticGcdSameRight (d.root 0))) =
      sixNodeFixedFactorWeight lam
        (sixNodePositiveFreeRecoveredQuadratic lam base
          ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
            ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)])
        (sixNodeQuadraticGcdSameLeft (d.root 0))
    rw [hfreeZero]
    exact hmapZero
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hWzero] at hmapZero'
    exact hmapZero'.symm
  have hdetEvent : ∀ᶠ p in nhds (0 : SixNodePositiveQuadraticGcdAxisParameter),
      (finiteMomentGram 3 lam (W p)).det ≠ 0 := by
    have ht : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam (W 0)).det) := by
      simpa only [W, Function.comp_def] using
        (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
          (d.positiveSameFreeKWeight_contDiffAt lam base).continuousAt.tendsto
    have ht' : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam base).det) := by
      simpa only [hWzero] using ht
    exact ht'.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ p in nhds (0 : SixNodePositiveQuadraticGcdAxisParameter),
      (finiteMomentGram 3 lam (W₁ p)).det ≠ 0 := by
    have ht : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W₁ p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam (W₁ 0)).det) := by
      simpa only [W₁, Function.comp_def] using
        (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
          (d.positiveSameFreeKWeightSwap_contDiffAt lam base).continuousAt.tendsto
    have ht' : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W₁ p)).det)
        (nhds 0)
        (nhds (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det) := by
      simpa only [hW₁zero] using ht
    exact ht'.eventually (eventually_ne_nhds hdetNext)
  have henergyEvent : ∀ᶠ p in nhds (0 : SixNodePositiveQuadraticGcdAxisParameter),
      threeStepWeightEnergy lam base - p.2 ^ 2 ≠ 0 := by
    have hc : ContinuousAt (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
        threeStepWeightEnergy lam base - p.2 ^ 2) 0 := by fun_prop
    exact hc.tendsto.eventually (eventually_ne_nhds (by simpa using henergy))
  have hproj : Tendsto
      (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦ p.2)
      (nhds 0) (nhds 0) := continuousAt_snd.tendsto
  have hfixedEvent := hproj.eventually d.eventually_allocations_fixedProduct
  filter_upwards [hdetEvent, hdetSwapEvent, henergyEvent, hfixedEvent] with
      p hdetp hdetSwapp hCp hfp
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root p.2))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root p.2))
      (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree
        lam base ![p.1.1, p.1.2]) hCp hfp.1
      (by simpa only [W, positiveSameFreeKWeight] using hdetp)
      (by simpa only [W₁, positiveSameFreeKWeightSwap] using hdetSwapp)
  rcases hactual with ⟨_, _, hcanonical, _, _, _, _, hKactual, _, hnormal⟩
  exact ⟨hcanonical, hKactual, hnormal⟩

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
