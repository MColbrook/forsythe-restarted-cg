module

public import ProofProject.SixNodeTwoBlockFactorState
public import ProofProject.ThreeStepWeightMap

@[expose] public section


/-!
# Canonical six-node factor chains

This file connects the exact six-node factor-state algebra to the canonical
restart-three map on squared spectral weights.  Starting from a positive
probability weight, regularity means only that the canonical cubic does not
vanish at a spectral node during the four displayed phases.  Positivity,
normalization, Gram nonsingularity, and nonzero cubic energies at all four
phases then follow rather than being assumed.

The recovered monic quadratics are produced by
`sixNode_cubic_recovery_exists`.  Consequently every factor-normal identity
in the final `IsSixNodeTwoBlockFactorChain` is tied to an actual
`threeStepWeightMap` update.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- Polynomial representation of the canonical monic cubic of a weight. -/
def sixNodeCanonicalCubic (lam w : Fin 6 → ℝ) : Polynomial ℝ :=
  let a := generalMonicCoefficients 3 lam w
  Polynomial.X ^ 3 + Polynomial.C (a 2) * Polynomial.X ^ 2 +
    Polynomial.C (a 1) * Polynomial.X + Polynomial.C (a 0)

@[simp]
theorem sixNodeCanonicalCubic_eval
    (lam w : Fin 6 → ℝ) (t : ℝ) :
    (sixNodeCanonicalCubic lam w).eval t = threeStepWeightEval lam w t := by
  simp [sixNodeCanonicalCubic, threeStepWeightEval, generalMonicEval,
    lowerPolynomialEval, Fin.sum_univ_three]
  ring

theorem sixNodeCanonicalCubic_isMonicOfDegree (lam w : Fin 6 → ℝ) :
    Polynomial.IsMonicOfDegree (sixNodeCanonicalCubic lam w) 3 := by
  let a := generalMonicCoefficients 3 lam w
  rw [show sixNodeCanonicalCubic lam w = Polynomial.X ^ 3 +
      (Polynomial.C (a 2) * Polynomial.X ^ 2 +
        Polynomial.C (a 1) * Polynomial.X + Polynomial.C (a 0)) by
    simp [sixNodeCanonicalCubic, a, add_assoc]]
  apply (Polynomial.isMonicOfDegree_X_pow ℝ 3).add_right
  calc
    (Polynomial.C (a 2) * Polynomial.X ^ 2 +
          Polynomial.C (a 1) * Polynomial.X +
          Polynomial.C (a 0)).natDegree ≤ 2 := by
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            (Polynomial.natDegree_X_pow_le 2)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            Polynomial.natDegree_X_le |>.trans (by omega)
      · simp
    _ < 3 := by omega

/-- Polynomial representation of a recovered monic quadratic. -/
def sixNodeRecoveredQuadratic (k : Fin 2 → ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 + Polynomial.C (k 1) * Polynomial.X +
    Polynomial.C (k 0)

@[simp]
theorem sixNodeRecoveredQuadratic_eval (k : Fin 2 → ℝ) (t : ℝ) :
    (sixNodeRecoveredQuadratic k).eval t = generalMonicEval 2 k t := by
  simp [sixNodeRecoveredQuadratic, generalMonicEval, lowerPolynomialEval,
    Fin.sum_univ_two]
  ring

theorem sixNodeRecoveredQuadratic_isMonicOfDegree (k : Fin 2 → ℝ) :
    Polynomial.IsMonicOfDegree (sixNodeRecoveredQuadratic k) 2 := by
  rw [show sixNodeRecoveredQuadratic k = Polynomial.X ^ 2 +
      (Polynomial.C (k 1) * Polynomial.X + Polynomial.C (k 0)) by
    simp [sixNodeRecoveredQuadratic, add_assoc]]
  apply (Polynomial.isMonicOfDegree_X_pow ℝ 2).add_right
  calc
    (Polynomial.C (k 1) * Polynomial.X + Polynomial.C (k 0)).natDegree ≤ 1 := by
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          Polynomial.natDegree_X_le
      · simp
    _ < 2 := by omega

/-- Successive canonical squared-weight phases. -/
def sixNodeCanonicalWeightOrbit
    (lam w : Fin 6 → ℝ) : ℕ → Fin 6 → ℝ
  | 0 => w
  | n + 1 => threeStepWeightMap lam (sixNodeCanonicalWeightOrbit lam w n)

@[simp]
theorem sixNodeCanonicalWeightOrbit_zero (lam w : Fin 6 → ℝ) :
    sixNodeCanonicalWeightOrbit lam w 0 = w := rfl

@[simp]
theorem sixNodeCanonicalWeightOrbit_succ
    (lam w : Fin 6 → ℝ) (n : ℕ) :
    sixNodeCanonicalWeightOrbit lam w (n + 1) =
      threeStepWeightMap lam (sixNodeCanonicalWeightOrbit lam w n) := rfl

/-- The canonical energy is positive when every weight and every displayed
cubic evaluation is nonzero with the expected positive weight sign. -/
theorem sixNode_threeStepWeightEnergy_pos
    {lam w : Fin 6 → ℝ}
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    0 < threeStepWeightEnergy lam w := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (hw i).le (sq_nonneg _)
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    exact mul_pos (hw 0) (sq_pos_of_ne_zero (heval 0))

/-- On six distinct nodes, positivity of all weights already makes the
canonical cubic energy positive.  Indeed, a monic cubic cannot vanish at all
six nodes. -/
theorem sixNode_threeStepWeightEnergy_pos_of_positive
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    0 < threeStepWeightEnergy lam w := by
  let P := sixNodeCanonicalCubic lam w
  have hP : Polynomial.IsMonicOfDegree P 3 := by
    simpa [P] using sixNodeCanonicalCubic_isMonicOfDegree lam w
  have hnotall : ¬ ∀ i : Fin 6, P.eval (lam i) = 0 := by
    intro hall
    have hPzero : P = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hlam hall
      rw [hP.natDegree_eq]
      norm_num
    exact hP.monic.ne_zero hPzero
  push Not at hnotall
  obtain ⟨i, hi⟩ := hnotall
  unfold threeStepWeightEnergy cubicMonicEnergy
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hw j).le (sq_nonneg _)
  · refine ⟨i, Finset.mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero ?_)⟩
    simpa [P, threeStepWeightEval] using hi

/-- The degree-three moment Gram matrix is nonsingular at a positive
six-node weight. -/
theorem sixNode_finiteMomentGram_three_det_ne_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    (finiteMomentGram 3 lam w).det ≠ 0 := by
  let node : Fin 3 → Fin 6 := fun j ↦ ⟨j, by omega⟩
  have hnode : Function.Injective node := by
    intro j k h
    apply Fin.ext
    exact congrArg (fun x : Fin 6 ↦ x.val) h
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
  · exact hlam.comp hnode
  · exact fun i ↦ (hw i).le
  · exact fun j ↦ hw (node j)

/-- A recovered factor phase whose weight, cubic, and energy are exactly the
canonical data of `w`.  The second-kind quadratic remains the recovery
witness carried by `SixNodeFactorPhase`. -/
structure IsSixNodeCanonicalFactorPhase
    (lam w : Fin 6 → ℝ) (phase : SixNodeFactorPhase lam) : Prop where
  weight_eq : phase.weight = w
  cubic_eq : phase.cubic = sixNodeCanonicalCubic lam w
  energy_eq : phase.energy = threeStepWeightEnergy lam w

/-- Positive regular canonical data produce an actual recovered factor
phase.  Its monic quadratic is obtained directly from six-node Lagrange
recovery. -/
theorem exists_sixNodeCanonicalFactorPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) :
    ∃ phase : SixNodeFactorPhase lam,
      IsSixNodeCanonicalFactorPhase lam w phase := by
  let a := generalMonicCoefficients 3 lam w
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    exact generalMonicCoefficients_orthogonal 3 lam w hdet j
  have hHpos : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hHgeneral : generalMonicEnergy 3 lam w a ≠ 0 := by
    simpa [a, threeStepWeightEnergy, cubicMonicEnergy,
      generalMonicEnergy] using hHpos.ne'
  obtain ⟨k, hrecover⟩ :=
    sixNode_cubic_recovery_exists hlam horth hHgeneral
  let phase : SixNodeFactorPhase lam := {
    weight := w
    cubic := sixNodeCanonicalCubic lam w
    secondKind := sixNodeRecoveredQuadratic k
    energy := threeStepWeightEnergy lam w
    cubic_monic := sixNodeCanonicalCubic_isMonicOfDegree lam w
    secondKind_monic := sixNodeRecoveredQuadratic_isMonicOfDegree k
    energy_ne := hHpos.ne'
    recovery := by
      intro i
      simpa [a, threeStepWeightEval, threeStepWeightEnergy, cubicMonicEnergy,
        generalMonicEnergy] using hrecover i }
  exact ⟨phase, ⟨rfl, rfl, rfl⟩⟩

/-- Canonical phases over `w` and its exact weight-map image satisfy the
recovered weight-step relation definitionally. -/
theorem IsSixNodeCanonicalFactorPhase.weightStep
    {lam w : Fin 6 → ℝ}
    {current : SixNodeFactorPhase lam}
    {next : SixNodeFactorPhase lam}
    (hcurrent : IsSixNodeCanonicalFactorPhase lam w current)
    (hnext : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam w) next) :
    IsSixNodeRecoveredWeightStep current next := by
  intro i
  rw [hnext.weight_eq, hcurrent.weight_eq, hcurrent.cubic_eq,
    hcurrent.energy_eq]
  simp [threeStepWeightMap]

/-- A positive probability weight with three regular canonical cubic phases
produces the complete three-update factor chain needed to compare the
incoming normal with the returned normal after two blocks.

No Gram determinant or energy nonvanishing is assumed: these follow from
the displayed positivity and regularity hypotheses. -/
theorem exists_canonical_sixNodeTwoBlockFactorChain
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hregular : ∀ n : Fin 3, ∀ i : Fin 6,
      threeStepWeightEval lam
          (sixNodeCanonicalWeightOrbit lam w (n : ℕ)) (lam i) ≠ 0) :
    ∃ phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam,
      ∃ U₀ U₁ U₂ : Polynomial ℝ,
        IsSixNodeCanonicalFactorPhase lam
            (sixNodeCanonicalWeightOrbit lam w 0) phase0 ∧
        IsSixNodeCanonicalFactorPhase lam
            (sixNodeCanonicalWeightOrbit lam w 1) phase1 ∧
        IsSixNodeCanonicalFactorPhase lam
            (sixNodeCanonicalWeightOrbit lam w 2) phase2 ∧
        IsSixNodeCanonicalFactorPhase lam
            (sixNodeCanonicalWeightOrbit lam w 3) phase3 ∧
        (∀ n : Fin 4, ∀ i : Fin 6,
          0 < sixNodeCanonicalWeightOrbit lam w (n : ℕ) i) ∧
        (∀ n : Fin 4,
          ∑ i : Fin 6, sixNodeCanonicalWeightOrbit lam w (n : ℕ) i = 1) ∧
        IsSixNodeRecoveredWeightStep phase0 phase1 ∧
        IsSixNodeRecoveredWeightStep phase1 phase2 ∧
        IsSixNodeRecoveredWeightStep phase2 phase3 ∧
        IsSixNodeTwoBlockFactorChain
          phase0 phase1 phase2 phase3 U₀ U₁ U₂ := by
  let w₀ := sixNodeCanonicalWeightOrbit lam w 0
  let w₁ := sixNodeCanonicalWeightOrbit lam w 1
  let w₂ := sixNodeCanonicalWeightOrbit lam w 2
  let w₃ := sixNodeCanonicalWeightOrbit lam w 3
  have hw₀ : ∀ i, 0 < w₀ i := by
    simpa [w₀] using hw
  have heval₀ : ∀ i, threeStepWeightEval lam w₀ (lam i) ≠ 0 := by
    simpa [w₀] using hregular (0 : Fin 3)
  have hH₀ : 0 < threeStepWeightEnergy lam w₀ :=
    sixNode_threeStepWeightEnergy_pos hw₀ heval₀
  have hw₁ : ∀ i, 0 < w₁ i := by
    intro i
    change 0 < threeStepWeightMap lam w₀ i
    exact threeStepWeightMap_pos (hw₀ i) (heval₀ i) hH₀
  have heval₁ : ∀ i, threeStepWeightEval lam w₁ (lam i) ≠ 0 := by
    simpa [w₁] using hregular (1 : Fin 3)
  have hH₁ : 0 < threeStepWeightEnergy lam w₁ :=
    sixNode_threeStepWeightEnergy_pos hw₁ heval₁
  have hw₂ : ∀ i, 0 < w₂ i := by
    intro i
    change 0 < threeStepWeightMap lam w₁ i
    exact threeStepWeightMap_pos (hw₁ i) (heval₁ i) hH₁
  have heval₂ : ∀ i, threeStepWeightEval lam w₂ (lam i) ≠ 0 := by
    simpa [w₂] using hregular (2 : Fin 3)
  have hH₂ : 0 < threeStepWeightEnergy lam w₂ :=
    sixNode_threeStepWeightEnergy_pos hw₂ heval₂
  have hw₃ : ∀ i, 0 < w₃ i := by
    intro i
    change 0 < threeStepWeightMap lam w₂ i
    exact threeStepWeightMap_pos (hw₂ i) (heval₂ i) hH₂
  have hsum₀ : ∑ i : Fin 6, w₀ i = 1 := by
    simpa [w₀] using hsum
  have hsum₁ : ∑ i : Fin 6, w₁ i = 1 := by
    change ∑ i : Fin 6, threeStepWeightMap lam w₀ i = 1
    exact threeStepWeightMap_sum hH₀.ne'
  have hsum₂ : ∑ i : Fin 6, w₂ i = 1 := by
    change ∑ i : Fin 6, threeStepWeightMap lam w₁ i = 1
    exact threeStepWeightMap_sum hH₁.ne'
  have hsum₃ : ∑ i : Fin 6, w₃ i = 1 := by
    change ∑ i : Fin 6, threeStepWeightMap lam w₂ i = 1
    exact threeStepWeightMap_sum hH₂.ne'
  obtain ⟨phase0, hphase0⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hw₀
  obtain ⟨phase1, hphase1⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hw₁
  obtain ⟨phase2, hphase2⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hw₂
  obtain ⟨phase3, hphase3⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hw₃
  have hstep01 : IsSixNodeRecoveredWeightStep phase0 phase1 := by
    apply hphase0.weightStep
    simpa [w₀, w₁] using hphase1
  have hstep12 : IsSixNodeRecoveredWeightStep phase1 phase2 := by
    apply hphase1.weightStep
    simpa [w₁, w₂] using hphase2
  have hstep23 : IsSixNodeRecoveredWeightStep phase2 phase3 := by
    apply hphase2.weightStep
    simpa [w₂, w₃] using hphase3
  obtain ⟨U₀, U₁, U₂, hchain⟩ :=
    exists_sixNodeTwoBlockFactorChain hlam phase0 phase1 phase2 phase3
      hstep01 hstep12 hstep23
  refine ⟨phase0, phase1, phase2, phase3, U₀, U₁, U₂,
    ?_, ?_, ?_, ?_, ?_, ?_, hstep01, hstep12, hstep23, hchain⟩
  · simpa [w₀] using hphase0
  · simpa [w₁] using hphase1
  · simpa [w₂] using hphase2
  · simpa [w₃] using hphase3
  · intro n i
    fin_cases n
    · simpa [w₀] using hw₀ i
    · simpa [w₁] using hw₁ i
    · simpa [w₂] using hw₂ i
    · simpa [w₃] using hw₃ i
  · intro n
    fin_cases n
    · simpa [w₀] using hsum₀
    · simpa [w₁] using hsum₁
    · simpa [w₂] using hsum₂
    · simpa [w₃] using hsum₃

end

end ProofProject
