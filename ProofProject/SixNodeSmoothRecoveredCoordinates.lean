module

public import ProofProject.SixNodeCanonicalFactorChain
public import ProofProject.ThreeStepSmoothness

@[expose] public section


/-!
# Explicit smooth recovered coordinates on a regular six-node chart

The second-kind quadratic is recovered without an opaque choice: interpolate
its three values at the first three fixed spectral nodes.  The factor
quotient is likewise represented by the three top coefficients in division
by the fixed monic nodal sextic.  These formulas make coefficientwise
smoothness transparent and agree with the exact relational factor states.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- The fixed inclusion of the first three labelled nodes. -/
def sixNodeRecoveryIndex (j : Fin 3) : Fin 6 := ⟨j, by omega⟩

theorem sixNodeRecoveryIndex_injective :
    Function.Injective sixNodeRecoveryIndex := by
  intro j k h
  apply Fin.ext
  exact congrArg (fun x : Fin 6 ↦ x.val) h

theorem sixNodeRecoveryNodes_injective
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam) :
    Function.Injective (lam ∘ sixNodeRecoveryIndex) :=
  hlam.comp sixNodeRecoveryIndex_injective

/-- The recovered quadratic value `w_i P(lam_i)/(H c_i)`. -/
def sixNodeRecoveredNodalValue
    (lam w : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  w i * threeStepWeightEval lam w (lam i) /
    (threeStepWeightEnergy lam w * sixNodeNodalWeight lam i)

/-- Explicit second-kind quadratic, interpolated at three fixed nodes. -/
def sixNodeExplicitRecoveredQuadratic
    (lam w : Fin 6 → ℝ) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ (lam ∘ sixNodeRecoveryIndex)
    (fun j ↦ sixNodeRecoveredNodalValue lam w (sixNodeRecoveryIndex j))

/-- The explicit nodal quotient is the evaluation of any canonically
recovered second-kind quadratic. -/
theorem sixNodeRecoveredNodalValue_eq_secondKind_eval
    {lam w : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    (hlam : Function.Injective lam)
    (hphase : IsSixNodeCanonicalFactorPhase lam w phase)
    (i : Fin 6) :
    sixNodeRecoveredNodalValue lam w i =
      phase.secondKind.eval (lam i) := by
  have hH : threeStepWeightEnergy lam w ≠ 0 := by
    rw [← hphase.energy_eq]
    exact phase.energy_ne
  have hc : sixNodeNodalWeight lam i ≠ 0 :=
    sixNode_nodalWeight_ne_zero hlam i
  apply (div_eq_iff (mul_ne_zero hH hc)).2
  have hrec := phase.recovery i
  rw [hphase.weight_eq, hphase.cubic_eq, hphase.energy_eq,
    sixNodeCanonicalCubic_eval] at hrec
  simpa [sixNodeRecoveredNodalValue, mul_comm, mul_left_comm, mul_assoc]
    using hrec

/-- Fixed-node interpolation agrees with the recovery witness in every
canonical factor phase.  In particular it removes all `Classical.choose`
opacity from the second-kind coordinate. -/
theorem sixNodeExplicitRecoveredQuadratic_eq_secondKind
    {lam w : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    (hlam : Function.Injective lam)
    (hphase : IsSixNodeCanonicalFactorPhase lam w phase) :
    sixNodeExplicitRecoveredQuadratic lam w = phase.secondKind := by
  have hnodes : Set.InjOn (lam ∘ sixNodeRecoveryIndex)
      (Finset.univ : Finset (Fin 3)) :=
    (sixNodeRecoveryNodes_injective hlam).injOn
  have hdegree : phase.secondKind.degree <
      ((Finset.univ : Finset (Fin 3)).card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree phase.secondKind_monic.monic.ne_zero,
      phase.secondKind_monic.natDegree_eq]
    norm_num
  have hinterp := Lagrange.eq_interpolate
    (f := phase.secondKind) hnodes hdegree
  calc
    sixNodeExplicitRecoveredQuadratic lam w =
        Lagrange.interpolate Finset.univ (lam ∘ sixNodeRecoveryIndex)
          (fun j ↦ phase.secondKind.eval
            ((lam ∘ sixNodeRecoveryIndex) j)) := by
      unfold sixNodeExplicitRecoveredQuadratic
      congr 1
      funext j
      exact sixNodeRecoveredNodalValue_eq_secondKind_eval hlam hphase _
    _ = phase.secondKind := hinterp.symm

/-- Coefficientwise smoothness of the recovered nodal quotient. -/
theorem contDiffAt_sixNodeRecoveredNodalValue
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (i : Fin 6) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ sixNodeRecoveredNodalValue lam v i) w := by
  have hc : sixNodeNodalWeight lam i ≠ 0 :=
    sixNode_nodalWeight_ne_zero hlam i
  have hnum : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        v i * threeStepWeightEval lam v (lam i)) w :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) i w).mul
      (contDiffAt_threeStepWeightEval lam hdet (lam i))
  have hden : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        threeStepWeightEnergy lam v * sixNodeNodalWeight lam i) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).mul contDiffAt_const
  exact hnum.div hden (mul_ne_zero hH hc)

/-- Every coefficient of the explicit recovered quadratic is smooth at a
nonsingular, nonzero-energy weight. -/
theorem contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (n : ℕ) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff n) w := by
  unfold sixNodeExplicitRecoveredQuadratic
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  apply ContDiffAt.sum
  intro j _
  exact (contDiffAt_sixNodeRecoveredNodalValue hlam hdet hH
    (sixNodeRecoveryIndex j)).mul contDiffAt_const

/-- The three top coefficients of division by a fixed monic sextic.

For `G = D * S + R`, with `D,S` monic of degrees six and two and
`natDegree R ≤ 2`, these are exactly the coefficients of `S`. -/
def sixNodeMonicSexticTopQuotient
    (D G : Polynomial ℝ) : Polynomial ℝ :=
  let q₂ := G.coeff 8
  let q₁ := G.coeff 7 - D.coeff 5 * q₂
  let q₀ := G.coeff 6 - D.coeff 5 * q₁ - D.coeff 4 * q₂
  Polynomial.C q₂ * Polynomial.X ^ 2 +
    Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀

@[simp]
theorem sixNodeMonicSexticTopQuotient_coeff_two
    (D G : Polynomial ℝ) :
    (sixNodeMonicSexticTopQuotient D G).coeff 2 = G.coeff 8 := by
  simp [sixNodeMonicSexticTopQuotient]

@[simp]
theorem sixNodeMonicSexticTopQuotient_coeff_one
    (D G : Polynomial ℝ) :
    (sixNodeMonicSexticTopQuotient D G).coeff 1 =
      G.coeff 7 - D.coeff 5 * G.coeff 8 := by
  simp [sixNodeMonicSexticTopQuotient]

@[simp]
theorem sixNodeMonicSexticTopQuotient_coeff_zero
    (D G : Polynomial ℝ) :
    (sixNodeMonicSexticTopQuotient D G).coeff 0 =
      G.coeff 6 - D.coeff 5 *
        (G.coeff 7 - D.coeff 5 * G.coeff 8) -
          D.coeff 4 * G.coeff 8 := by
  simp [sixNodeMonicSexticTopQuotient]

theorem sixNodeMonicSexticTopQuotient_isMonicOfDegree
    {D G : Polynomial ℝ} (hG8 : G.coeff 8 = 1) :
    Polynomial.IsMonicOfDegree (sixNodeMonicSexticTopQuotient D G) 2 := by
  rw [show sixNodeMonicSexticTopQuotient D G =
      Polynomial.X ^ 2 +
        (Polynomial.C (G.coeff 7 - D.coeff 5 * G.coeff 8) * Polynomial.X +
          Polynomial.C (G.coeff 6 - D.coeff 5 *
            (G.coeff 7 - D.coeff 5 * G.coeff 8) -
              D.coeff 4 * G.coeff 8)) by
    simp [sixNodeMonicSexticTopQuotient, hG8, add_assoc]]
  apply (Polynomial.isMonicOfDegree_X_pow ℝ 2).add_right
  calc
    (Polynomial.C (G.coeff 7 - D.coeff 5 * G.coeff 8) * Polynomial.X +
        Polynomial.C (G.coeff 6 - D.coeff 5 *
          (G.coeff 7 - D.coeff 5 * G.coeff 8) -
            D.coeff 4 * G.coeff 8)).natDegree ≤ 1 := by
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          Polynomial.natDegree_X_le
      · rw [Polynomial.natDegree_C]
        omega
    _ < 2 := by omega

theorem sixNode_coeff_monicSix_mul_monicTwo_eight
    {D S : Polynomial ℝ}
    (hD : Polynomial.IsMonicOfDegree D 6)
    (hS : Polynomial.IsMonicOfDegree S 2) :
    (D * S).coeff 8 = 1 := by
  have hD6 : D.coeff 6 = 1 :=
    (Polynomial.isMonicOfDegree_iff D 6).mp hD |>.2
  have hS2 : S.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff S 2).mp hS |>.2
  have hDzero (n : ℕ) (hn : 6 < n) : D.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hD.natDegree_eq.trans_lt hn)
  have hSzero (n : ℕ) (hn : 2 < n) : S.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hS.natDegree_eq.trans_lt hn)
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, hDzero, hSzero, hD6, hS2]

theorem sixNode_coeff_monicSix_mul_monicTwo_seven
    {D S : Polynomial ℝ}
    (hD : Polynomial.IsMonicOfDegree D 6)
    (hS : Polynomial.IsMonicOfDegree S 2) :
    (D * S).coeff 7 = D.coeff 5 + S.coeff 1 := by
  have hD6 : D.coeff 6 = 1 :=
    (Polynomial.isMonicOfDegree_iff D 6).mp hD |>.2
  have hS2 : S.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff S 2).mp hS |>.2
  have hDzero (n : ℕ) (hn : 6 < n) : D.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hD.natDegree_eq.trans_lt hn)
  have hSzero (n : ℕ) (hn : 2 < n) : S.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hS.natDegree_eq.trans_lt hn)
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, hDzero, hSzero, hD6, hS2]

theorem sixNode_coeff_monicSix_mul_monicTwo_six
    {D S : Polynomial ℝ}
    (hD : Polynomial.IsMonicOfDegree D 6)
    (hS : Polynomial.IsMonicOfDegree S 2) :
    (D * S).coeff 6 =
      D.coeff 4 + D.coeff 5 * S.coeff 1 + S.coeff 0 := by
  have hD6 : D.coeff 6 = 1 :=
    (Polynomial.isMonicOfDegree_iff D 6).mp hD |>.2
  have hS2 : S.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff S 2).mp hS |>.2
  have hSzero (n : ℕ) (hn : 2 < n) : S.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hS.natDegree_eq.trans_lt hn)
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, hSzero, hD6, hS2]

/-- The top-coefficient formula exactly recovers a monic quadratic quotient
even in the presence of an additive term of degree at most two. -/
theorem sixNodeMonicSexticTopQuotient_eq_of_factor
    {D G S R : Polynomial ℝ}
    (hD : Polynomial.IsMonicOfDegree D 6)
    (hS : Polynomial.IsMonicOfDegree S 2)
    (hR : R.natDegree ≤ 2)
    (hfactor : G = D * S + R) :
    sixNodeMonicSexticTopQuotient D G = S := by
  have hR6 : R.coeff 6 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hR7 : R.coeff 7 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hR8 : R.coeff 8 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hG8 : G.coeff 8 = 1 := by
    rw [hfactor, Polynomial.coeff_add, hR8, add_zero,
      sixNode_coeff_monicSix_mul_monicTwo_eight hD hS]
  have hG7 : G.coeff 7 = D.coeff 5 + S.coeff 1 := by
    rw [hfactor, Polynomial.coeff_add, hR7, add_zero,
      sixNode_coeff_monicSix_mul_monicTwo_seven hD hS]
  have hG6 : G.coeff 6 =
      D.coeff 4 + D.coeff 5 * S.coeff 1 + S.coeff 0 := by
    rw [hfactor, Polynomial.coeff_add, hR6, add_zero,
      sixNode_coeff_monicSix_mul_monicTwo_six hD hS]
  apply Polynomial.ext
  intro n
  by_cases h0 : n = 0
  · subst n
    simp [hG6, hG7, hG8]
    ring
  by_cases h1 : n = 1
  · subst n
    simp [hG7, hG8]
  by_cases h2 : n = 2
  · subst n
    simp [hG8]
    exact (Polynomial.isMonicOfDegree_iff S 2).mp hS |>.2.symm
  · have htop :
        (sixNodeMonicSexticTopQuotient D G).natDegree ≤ 2 :=
      (sixNodeMonicSexticTopQuotient_isMonicOfDegree hG8).natDegree_eq.le
    have hn : 2 < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (htop.trans_lt hn),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (hS.natDegree_eq.trans_lt hn)]

/-- The explicit factor product whose top three quotient coefficients define
the completion factor. -/
def sixNodeExplicitFactorProduct
    (lam w : Fin 6 → ℝ) : Polynomial ℝ :=
  sixNodeExplicitRecoveredQuadratic lam w *
    sixNodeCanonicalCubic lam w *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w)

/-- The exact numerator divided by the fixed nodal sextic.  The subtracted
term has degree at most two and therefore does not affect the top-coefficient
formula for the quotient. -/
def sixNodeExplicitFactorNumerator
    (lam w : Fin 6 → ℝ) : Polynomial ℝ :=
  sixNodeExplicitFactorProduct lam w -
    Polynomial.C (threeStepWeightEnergy lam (threeStepWeightMap lam w)) *
      sixNodeExplicitRecoveredQuadratic lam (threeStepWeightMap lam w)

/-- Explicit completion quotient `Sigma`. -/
def sixNodeExplicitFactorQuotient
    (lam w : Fin 6 → ℝ) : Polynomial ℝ :=
  sixNodeMonicSexticTopQuotient (sixNodeNodalPolynomial lam)
    (sixNodeExplicitFactorProduct lam w)

/-- Explicit affine factor normal `U = Sigma - K`. -/
def sixNodeExplicitFactorNormal
    (lam w : Fin 6 → ℝ) : Polynomial ℝ :=
  sixNodeExplicitFactorQuotient lam w -
    sixNodeExplicitRecoveredQuadratic lam w

/-- On an actual canonical recovered step, the explicit top-coefficient
quotient is exactly `K + U` from the relational factor identity. -/
theorem sixNodeExplicitFactorQuotient_eq_secondKind_add_normal
    {lam w : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hlam : Function.Injective lam)
    (hcurrent : IsSixNodeCanonicalFactorPhase lam w current)
    (hnext : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam w) next)
    (hstep : IsSixNodeFactorNormalStep current next U) :
    sixNodeExplicitFactorQuotient lam w = current.secondKind + U := by
  have hK := sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hcurrent
  have hS : Polynomial.IsMonicOfDegree (current.secondKind + U) 2 := by
    apply current.secondKind_monic.add_right
    exact hstep.1.trans_lt (by norm_num)
  have hR :
      (Polynomial.C next.energy * next.secondKind).natDegree ≤ 2 := by
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      next.secondKind_monic.natDegree_eq.le
  have hfactor : sixNodeExplicitFactorProduct lam w =
      sixNodeNodalPolynomial lam * (current.secondKind + U) +
        Polynomial.C next.energy * next.secondKind := by
    unfold sixNodeExplicitFactorProduct
    rw [hK, ← hcurrent.cubic_eq, ← hnext.cubic_eq]
    exact hstep.2
  exact sixNodeMonicSexticTopQuotient_eq_of_factor
    (sixNodeNodalPolynomial_isMonicOfDegree lam) hS hR hfactor

/-- Thus the explicit quotient is also the Mathlib monic
polynomial quotient of the exact factor numerator. -/
theorem sixNodeExplicitFactorQuotient_eq_divByMonic
    {lam w : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hlam : Function.Injective lam)
    (hcurrent : IsSixNodeCanonicalFactorPhase lam w current)
    (hnext : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam w) next)
    (hstep : IsSixNodeFactorNormalStep current next U) :
    sixNodeExplicitFactorQuotient lam w =
      sixNodeExplicitFactorNumerator lam w /ₘ sixNodeNodalPolynomial lam := by
  have hK₀ := sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hcurrent
  have hK₁ := sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hnext
  have hSigma := sixNodeExplicitFactorQuotient_eq_secondKind_add_normal
    hlam hcurrent hnext hstep
  have hnum : sixNodeExplicitFactorNumerator lam w =
      sixNodeNodalPolynomial lam * (current.secondKind + U) := by
    unfold sixNodeExplicitFactorNumerator sixNodeExplicitFactorProduct
    rw [hK₀, hK₁, ← hcurrent.cubic_eq, ← hnext.cubic_eq,
      ← hnext.energy_eq]
    rw [hstep.2]
    ring
  rw [hSigma, hnum]
  exact (Polynomial.mul_divByMonic_cancel_left
    (current.secondKind + U)
      (sixNodeNodalPolynomial_isMonicOfDegree lam).monic).symm

/-- The explicit affine normal equals the unique relational normal. -/
theorem sixNodeExplicitFactorNormal_eq
    {lam w : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hlam : Function.Injective lam)
    (hcurrent : IsSixNodeCanonicalFactorPhase lam w current)
    (hnext : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam w) next)
    (hstep : IsSixNodeFactorNormalStep current next U) :
    sixNodeExplicitFactorNormal lam w = U := by
  rw [sixNodeExplicitFactorNormal,
    sixNodeExplicitFactorQuotient_eq_secondKind_add_normal
      hlam hcurrent hnext hstep,
    sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hcurrent]
  ring

theorem sixNodeExplicitFactorNormal_natDegree_le_one
    {lam w : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    (hlam : Function.Injective lam)
    (hcurrent : IsSixNodeCanonicalFactorPhase lam w current)
    (hnext : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam w) next)
    (hstep : IsSixNodeFactorNormalStep current next U) :
    (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 := by
  rw [sixNodeExplicitFactorNormal_eq hlam hcurrent hnext hstep]
  exact hstep.1

/-- Every coefficient of the canonical cubic is smooth on the nonsingular
moment-Gram locus. -/
theorem contDiffAt_sixNodeCanonicalCubic_coeff
    {lam w : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (n : ℕ) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam v).coeff n) w := by
  have ha : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ generalMonicCoefficients 3 lam v) w :=
    contDiffAt_generalMonicCoefficients_three lam hdet
  have haj (j : Fin 3) : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ generalMonicCoefficients 3 lam v j) w :=
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) j _).comp w ha
  by_cases h0 : n = 0
  · subst n
    simpa [sixNodeCanonicalCubic] using haj (0 : Fin 3)
  by_cases h1 : n = 1
  · subst n
    simpa [sixNodeCanonicalCubic] using haj (1 : Fin 3)
  by_cases h2 : n = 2
  · subst n
    simpa [sixNodeCanonicalCubic] using haj (2 : Fin 3)
  by_cases h3 : n = 3
  · subst n
    simpa [sixNodeCanonicalCubic] using
      (contDiffAt_const : ContDiffAt ℝ ⊤ (fun _ : Fin 6 → ℝ ↦ (1 : ℝ)) w)
  · have h0' : 0 ≠ n := Ne.symm h0
    have h1' : 1 ≠ n := Ne.symm h1
    have h2' : 2 ≠ n := Ne.symm h2
    have h3' : 3 ≠ n := Ne.symm h3
    simpa [sixNodeCanonicalCubic, Polynomial.coeff_X, Polynomial.coeff_C,
      h0, h1, h2, h3, h0', h1', h2', h3'] using
      (contDiffAt_const : ContDiffAt ℝ ⊤ (fun _ : Fin 6 → ℝ ↦ (0 : ℝ)) w)

/-- Coefficientwise smoothness of the explicit cubic product used for
division by the fixed nodal sextic. -/
theorem contDiffAt_sixNodeExplicitFactorProduct_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (n : ℕ) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorProduct lam v).coeff n) w := by
  have hmap : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ threeStepWeightMap lam v) w :=
    contDiffAt_threeStepWeightMap lam hdet hH
  have hK (k : ℕ) : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff k) w :=
    contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff hlam hdet hH k
  have hP (k : ℕ) : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam v).coeff k) w :=
    contDiffAt_sixNodeCanonicalCubic_coeff hdet k
  have hQ (k : ℕ) : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff k) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdetNext k).comp w hmap
  unfold sixNodeExplicitFactorProduct
  simp only [Polynomial.coeff_mul]
  apply ContDiffAt.sum
  intro ab _
  apply ContDiffAt.mul
  · apply ContDiffAt.sum
    intro cd _
    exact (hK cd.1).mul (hP cd.2)
  · exact hQ ab.2

/-- Each of the three explicit quotient coefficients is smooth. -/
theorem contDiffAt_sixNodeExplicitFactorQuotient_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (j : Fin 3) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorQuotient lam v).coeff (j : ℕ)) w := by
  have hG (n : ℕ) : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorProduct lam v).coeff n) w :=
    contDiffAt_sixNodeExplicitFactorProduct_coeff
      hlam hdet hH hdetNext n
  fin_cases j
  · simp only [sixNodeExplicitFactorQuotient,
      sixNodeMonicSexticTopQuotient_coeff_zero]
    fun_prop
  · simp only [sixNodeExplicitFactorQuotient,
      sixNodeMonicSexticTopQuotient_coeff_one]
    fun_prop
  · simp only [sixNodeExplicitFactorQuotient,
      sixNodeMonicSexticTopQuotient_coeff_two]
    exact hG 8

/-- Both affine coefficients of the explicit factor normal are smooth. -/
theorem contDiffAt_sixNodeExplicitFactorNormal_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (j : Fin 2) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w := by
  unfold sixNodeExplicitFactorNormal
  simp only [Polynomial.coeff_sub]
  exact (contDiffAt_sixNodeExplicitFactorQuotient_coeff
      hlam hdet hH hdetNext (Fin.castLE (by omega) j)).sub
    (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff hlam hdet hH j)

/-- Positive six-node weights automatically supply the determinant and
energy hypotheses for smooth recovered quadratic coefficients. -/
theorem contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) (n : ℕ) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff n) w := by
  exact contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff hlam
    (sixNode_finiteMomentGram_three_det_ne_zero hlam hw)
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne' n

/-- On the positive regular chart, every completion-quotient coefficient is
smooth with no separately supplied Gram or energy hypotheses. -/
theorem contDiffAt_sixNodeExplicitFactorQuotient_coeff_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (j : Fin 3) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorQuotient lam v).coeff (j : ℕ)) w := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hnext : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  exact contDiffAt_sixNodeExplicitFactorQuotient_coeff hlam
    (sixNode_finiteMomentGram_three_det_ne_zero hlam hw) hHpos.ne'
    (sixNode_finiteMomentGram_three_det_ne_zero hlam hnext) j

/-- Both coefficients of the actual affine factor normal are smooth on the
positive regular chart. -/
theorem contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (j : Fin 2) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hnext : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  exact contDiffAt_sixNodeExplicitFactorNormal_coeff hlam
    (sixNode_finiteMomentGram_three_det_ne_zero hlam hw) hHpos.ne'
    (sixNode_finiteMomentGram_three_det_ne_zero hlam hnext) j

/-- The two free coefficients of the explicitly recovered monic quadratic. -/
def sixNodeExplicitRecoveredQuadraticCoefficients
    (lam w : Fin 6 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ)

/-- The two coefficients of the explicit affine factor normal. -/
def sixNodeExplicitFactorNormalCoefficients
    (lam w : Fin 6 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)

/-- Finite-dimensional canonical coordinates: energy, the two free
coefficients of the recovered monic quadratic, and the two affine normal
coefficients. -/
def sixNodeExplicitFactorCoordinates
    (lam w : Fin 6 → ℝ) : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (threeStepWeightEnergy lam w,
    sixNodeExplicitRecoveredQuadraticCoefficients lam w,
    sixNodeExplicitFactorNormalCoefficients lam w)

/-- The actual canonical coordinate map is smooth on the positive regular
chart.  Its derivative is the finite-dimensional map whose invertibility is
needed to turn the formal factor-chain linearization into an actual-map
first-jet statement. -/
theorem contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    ContDiffAt ℝ ⊤ (sixNodeExplicitFactorCoordinates lam) w := by
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have henergy : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦ threeStepWeightEnergy lam v) w :=
    contDiffAt_threeStepWeightEnergy lam hdet
  have hK : ContDiffAt ℝ ⊤
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hw j
  have hU : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorNormalCoefficients lam) w := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
      hlam hw heval j
  change ContDiffAt ℝ ⊤
    (fun v : Fin 6 → ℝ ↦
      (threeStepWeightEnergy lam v,
        sixNodeExplicitRecoveredQuadraticCoefficients lam v,
        sixNodeExplicitFactorNormalCoefficients lam v)) w
  exact henergy.prodMk (hK.prodMk hU)

end

end ProofProject
