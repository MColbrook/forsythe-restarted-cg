module

public import ProofProject.SixNodeActualReturnFirstJet

@[expose] public section


/-!
# The actual quadratic shear in the clean six-node first return

The normal first-return theorem does not assert that the full
factor-coordinate derivative is the identity. This module gives the
remaining triangular `K`-shear explicitly.
-/

namespace ProofProject

noncomputable section

/-- Abstract degree-separation and polynomial-division step used by the
actual six-node shear proof.  Keeping it independent of the analytic phase
construction prevents the derivative chain-rule term from being duplicated
inside the polynomial algebra. -/
theorem sixNode_quadraticVariation_phaseAlgebra
    {H eta₁ eta₂ : ℝ}
    {D K A k₀ k₁ k₂ u₀ u₁ : Polynomial ℝ}
    (hHne : H ≠ 0)
    (hDmonic : Polynomial.IsMonicOfDegree D 6)
    (hKmonic : Polynomial.IsMonicOfDegree K 2)
    (hkdeg₀ : k₀.natDegree ≤ 1) (hkdeg₁ : k₁.natDegree ≤ 1)
    (hkdeg₂ : k₂.natDegree ≤ 1)
    (hphase₀ : Polynomial.C H * k₀ + K * A =
      D * u₀ + Polynomial.C eta₁ * K + Polynomial.C H * k₁)
    (hphase₁ : Polynomial.C H * k₁ + K * A =
      D * u₁ + Polynomial.C eta₂ * K + Polynomial.C H * k₂) :
    sixNodeFactorRemainder K (D * u₀) =
        Polynomial.C H * (k₀ - k₁) ∧
      k₂ - k₁ = k₁ - k₀ := by
  have hcompare : D * (u₁ - u₀) =
      Polynomial.C H * ((k₁ - k₂) - (k₀ - k₁)) +
        Polynomial.C (eta₁ - eta₂) * K := by
    simp only [map_sub]
    linear_combination hphase₀ - hphase₁
  have hrightDeg :
      (Polynomial.C H * ((k₁ - k₂) - (k₀ - k₁)) +
        Polynomial.C (eta₁ - eta₂) * K).natDegree ≤ 2 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      exact ((Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le hkdeg₁ hkdeg₂))
        ((Polynomial.natDegree_sub_le _ _).trans (max_le hkdeg₀ hkdeg₁)))).trans
        (by omega)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hKmonic.natDegree_eq.le
  have hDne : D ≠ 0 := hDmonic.monic.ne_zero
  have huEq : u₁ = u₀ := by
    apply sub_eq_zero.mp
    by_contra hne
    have hdegree := Polynomial.natDegree_mul hDne hne
    have hge : 6 ≤ (D * (u₁ - u₀)).natDegree := by
      rw [hdegree, hDmonic.natDegree_eq]
      omega
    rw [hcompare] at hge
    omega
  have hetaEq : eta₂ = eta₁ := by
    rw [huEq, sub_self, mul_zero] at hcompare
    have hlowdeg :
        (Polynomial.C H * ((k₁ - k₂) - (k₀ - k₁))).natDegree ≤ 1 := by
      apply (Polynomial.natDegree_C_mul_le _ _).trans
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le hkdeg₁ hkdeg₂))
        ((Polynomial.natDegree_sub_le _ _).trans (max_le hkdeg₀ hkdeg₁)))
    have hlowCoeff :
        (Polynomial.C H * ((k₁ - k₂) - (k₀ - k₁))).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hlowdeg.trans_lt (by omega))
    have hcoeff := congrArg (fun F : Polynomial ℝ ↦ F.coeff 2) hcompare
    have hKcoeff : K.coeff 2 = 1 := by
      rw [← hKmonic.natDegree_eq]
      exact hKmonic.monic.coeff_natDegree
    simp only [Polynomial.coeff_add, hlowCoeff, zero_add,
      Polynomial.coeff_C_mul, hKcoeff, mul_one] at hcoeff
    have heta : eta₁ - eta₂ = 0 := by
      simpa using hcoeff.symm
    linarith
  have hkRecurrence : k₂ - k₁ = k₁ - k₀ := by
    rw [huEq, sub_self, mul_zero, hetaEq, sub_self, Polynomial.C_0,
      zero_mul, add_zero] at hcompare
    apply (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hHne))
    linear_combination hcompare
  let S := A - Polynomial.C eta₁
  let r := Polynomial.C H * (k₀ - k₁)
  have hdivision : D * u₀ = K * S + r := by
    dsimp [S, r]
    simp only [mul_sub]
    linear_combination -hphase₀
  have hrdeg : r.natDegree ≤ 1 := by
    dsimp [r]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hkdeg₀ hkdeg₁))
  have hrDegree : r.degree < K.degree := by
    rw [Polynomial.degree_eq_natDegree hKmonic.monic.ne_zero,
      hKmonic.natDegree_eq]
    by_cases hrzero : r = 0
    · rw [hrzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt hrzero).mp
        (hrdeg.trans_lt (by omega))
  have hrem : sixNodeFactorRemainder K (D * u₀) = r := by
    have hdecomp : r + K * S = D * u₀ := by
      rw [hdivision]
      ring
    have huq := Polynomial.div_modByMonic_unique S r hKmonic.monic
      ⟨hdecomp, hrDegree⟩
    exact huq.2
  exact ⟨by simpa [r] using hrem, hkRecurrence⟩

/-- Chain rule for one cubic phase step, with all regularity discharged from
positivity and the fixed-sheet identity. -/
theorem sixNode_cubicVariation_fixedSheet_tangentStep
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeCubicDirectionalVariation
          (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) w z =
      sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam)
        (threeStepWeightMap lam w)
        ((fderiv ℝ (threeStepWeightMap lam) w) z) := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hw hfixed
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  simpa only [Function.comp_def] using sixNodeCubicDirectionalVariation_comp
    (G := threeStepWeightMap lam) (P := sixNodeCanonicalCubic lam)
    (w := w) (z := z)
    ((contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne').differentiableAt
      (by simp))
    (fun j ↦ (contDiffAt_sixNodeCanonicalCubic_coeff hdet₁ j).differentiableAt
      (by simp))

/-- Chain rule for one recovered-quadratic phase step. -/
theorem sixNode_quadraticVariation_fixedSheet_tangentStep
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightMap lam v)) w z =
      sixNodeMonicQuadraticDirectionalVariation
        (sixNodeExplicitRecoveredQuadratic lam)
        (threeStepWeightMap lam w)
        ((fderiv ℝ (threeStepWeightMap lam) w) z) := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hw hfixed
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  simpa only [Function.comp_def] using
    sixNodeMonicQuadraticDirectionalVariation_comp
    (G := threeStepWeightMap lam) (K := sixNodeExplicitRecoveredQuadratic lam)
    (w := w) (z := z)
    ((contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne').differentiableAt
      (by simp))
    (fun j ↦
      (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
        hlam hw₁ j).differentiableAt (by simp))

/-- Chain rule for one affine-normal phase step. -/
theorem sixNode_normalVariation_fixedSheet_tangentStep
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeAffinePolynomialDirectionalVariation
          (fun v ↦ sixNodeExplicitFactorNormal lam
            (threeStepWeightMap lam v)) w z =
      sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam)
        (threeStepWeightMap lam w)
        ((fderiv ℝ (threeStepWeightMap lam) w) z) := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hw hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  have heval₁ :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw₁ hfixed₁
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  simpa only [Function.comp_def] using
    sixNodeAffinePolynomialDirectionalVariation_comp
    (G := threeStepWeightMap lam) (U := sixNodeExplicitFactorNormal lam)
    (w := w) (z := z)
    ((contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne').differentiableAt
      (by simp))
    (fun j ↦
      (contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
        hlam hw₁ heval₁ j).differentiableAt (by simp))

/-- Chain rule for one energy phase step. -/
theorem sixNode_energyVariation_fixedSheet_tangentStep
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (fderiv ℝ
        (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w) z =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v)
        (threeStepWeightMap lam w))
        ((fderiv ℝ (threeStepWeightMap lam) w) z) := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hw hfixed
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  simpa only [Function.comp_def] using fderiv_comp_apply_sixNode
    (G := threeStepWeightMap lam)
    (H := fun v ↦ threeStepWeightEnergy lam v) (w := w) (z := z)
    ((contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne').differentiableAt
      (by simp))
    ((contDiffAt_threeStepWeightEnergy lam hdet₁).differentiableAt (by simp))

/-- The differentiated factor identity at tangent-orbit phase zero. -/
theorem sixNode_tangentOrbit_factorPhase_zero_identity
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeTangentOrbitQuadraticVariation lam w z 0 +
        sixNodeExplicitRecoveredQuadratic lam w *
          (sixNodeTangentOrbitCubicVariation lam w z 0 *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
            sixNodeCanonicalCubic lam w *
              sixNodeTangentOrbitCubicVariation lam w z 1) =
      sixNodeNodalPolynomial lam *
          sixNodeTangentOrbitNormalVariation lam w z 0 +
        Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z 1) *
          sixNodeExplicitRecoveredQuadratic lam w +
        Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeTangentOrbitQuadraticVariation lam w z 1 := by
  have hraw := sixNode_fixedSheet_factor_directional_identity
    (z := z) hlam hw hfixed
  rw [sixNode_cubicVariation_fixedSheet_tangentStep
        (z := z) hlam hw hfixed,
      sixNode_quadraticVariation_fixedSheet_tangentStep
        (z := z) hlam hw hfixed,
      sixNode_energyVariation_fixedSheet_tangentStep
        (z := z) hlam hw hfixed] at hraw
  simpa [sixNodeTangentOrbitCubicVariation,
    sixNodeTangentOrbitQuadraticVariation,
    sixNodeTangentOrbitNormalVariation, sixNodeTangentOrbitEnergyVariation,
    sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using hraw

set_option maxHeartbeats 400000 in
/-- The differentiated factor identity at tangent-orbit phase one, reduced
back to the phase-zero base values on the two-cycle. -/
theorem sixNode_tangentOrbit_factorPhase_one_identity
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeTangentOrbitQuadraticVariation lam w z 1 +
        sixNodeExplicitRecoveredQuadratic lam w *
          (sixNodeTangentOrbitCubicVariation lam w z 1 *
              sixNodeCanonicalCubic lam w +
            sixNodeCanonicalCubic lam (threeStepWeightMap lam w) *
              sixNodeTangentOrbitCubicVariation lam w z 2) =
      sixNodeNodalPolynomial lam *
          sixNodeTangentOrbitNormalVariation lam w z 1 +
        Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z 2) *
          sixNodeExplicitRecoveredQuadratic lam w +
        Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeTangentOrbitQuadraticVariation lam w z 2 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let w₁ := T w
  let z₁ := (fderiv ℝ T w) z
  have hw₁ : ∀ i, 0 < w₁ i := by
    simpa [w₁, T] using
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hw hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  have hreturn : threeStepWeightMap lam w₁ = w := by
    simpa [w₁, T, threeStepWeightReturn] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  have hraw := sixNode_fixedSheet_factor_directional_identity
    (lam := lam) (w := w₁) (z := z₁) hlam hw₁ hfixed₁
  rw [hHnext, hKnext, hreturn,
      sixNode_cubicVariation_fixedSheet_tangentStep
        (lam := lam) (w := w₁) (z := z₁) hlam hw₁ hfixed₁,
      sixNode_quadraticVariation_fixedSheet_tangentStep
        (lam := lam) (w := w₁) (z := z₁) hlam hw₁ hfixed₁,
      sixNode_energyVariation_fixedSheet_tangentStep
        (lam := lam) (w := w₁) (z := z₁) hlam hw₁ hfixed₁] at hraw
  simpa [w₁, z₁, T, sixNodeTangentOrbitCubicVariation,
    sixNodeTangentOrbitQuadraticVariation,
    sixNodeTangentOrbitNormalVariation, sixNodeTangentOrbitEnergyVariation,
    sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using hraw

/-- The one-step remainder identity and its phase-to-phase recurrence are
the two exact polynomial relations behind the triangular `K`-shear. -/
theorem sixNode_quadraticVariation_tangentPhase_relations
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeFactorRemainder (sixNodeExplicitRecoveredQuadratic lam w)
          (sixNodeNodalPolynomial lam *
            sixNodeTangentOrbitNormalVariation lam w z 0) =
        Polynomial.C (threeStepWeightEnergy lam w) *
          (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
            sixNodeTangentOrbitQuadraticVariation lam w z 1) ∧
      sixNodeTangentOrbitQuadraticVariation lam w z 2 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1 =
        sixNodeTangentOrbitQuadraticVariation lam w z 1 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0 := by
  let A := sixNodeTangentOrbitCubicVariation lam w z 0 *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
    sixNodeCanonicalCubic lam w *
      sixNodeTangentOrbitCubicVariation lam w z 1
  have hphase₀ := sixNode_tangentOrbit_factorPhase_zero_identity
    (z := z) hlam hw hfixed
  have hphase₁raw := sixNode_tangentOrbit_factorPhase_one_identity
    (z := z) hlam hw hfixed
  rw [sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase
        (z := z) hlam hw hfixed] at hphase₁raw
  have hphase₁ :
      Polynomial.C (threeStepWeightEnergy lam w) *
            sixNodeTangentOrbitQuadraticVariation lam w z 1 +
          sixNodeExplicitRecoveredQuadratic lam w * A =
        sixNodeNodalPolynomial lam *
            sixNodeTangentOrbitNormalVariation lam w z 1 +
          Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z 2) *
            sixNodeExplicitRecoveredQuadratic lam w +
          Polynomial.C (threeStepWeightEnergy lam w) *
            sixNodeTangentOrbitQuadraticVariation lam w z 2 := by
    simpa only [A, mul_comm, add_comm] using hphase₁raw
  exact sixNode_quadraticVariation_phaseAlgebra
    (hHne := (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne')
    (sixNodeNodalPolynomial_isMonicOfDegree lam)
    (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive hlam hw)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    (by simpa only [A] using hphase₀) hphase₁

/-- Named projection of the one-step remainder identity. -/
theorem sixNode_quadraticVariation_tangentOneStep_remainder
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeFactorRemainder (sixNodeExplicitRecoveredQuadratic lam w)
          (sixNodeNodalPolynomial lam *
            sixNodeTangentOrbitNormalVariation lam w z 0) =
      Polynomial.C (threeStepWeightEnergy lam w) *
        (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1) :=
  (sixNode_quadraticVariation_tangentPhase_relations
    (z := z) hlam hw hfixed).1

/-- Named projection of the recovered-quadratic phase recurrence. -/
theorem sixNode_quadraticVariation_tangentPhase_recurrence
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitQuadraticVariation lam w z 2 -
        sixNodeTangentOrbitQuadraticVariation lam w z 1 =
      sixNodeTangentOrbitQuadraticVariation lam w z 1 -
        sixNodeTangentOrbitQuadraticVariation lam w z 0 :=
  (sixNode_quadraticVariation_tangentPhase_relations
    (z := z) hlam hw hfixed).2

/-- The two-step tangent-orbit shear, with the exact factor `-2/H`. -/
theorem sixNode_quadraticVariation_tangentOrbitTwoStep_shear
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitQuadraticVariation lam w z 2 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0 =
      Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        sixNodeFactorRemainder (sixNodeExplicitRecoveredQuadratic lam w)
          (sixNodeNodalPolynomial lam *
            sixNodeTangentOrbitNormalVariation lam w z 0) := by
  have hrem := sixNode_quadraticVariation_tangentOneStep_remainder
    (z := z) hlam hw hfixed
  have hrec := sixNode_quadraticVariation_tangentPhase_recurrence
    (z := z) hlam hw hfixed
  have hHne := (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  have hscale :
      Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          Polynomial.C (threeStepWeightEnergy lam w) =
        Polynomial.C (-(2 : ℝ)) := by
    rw [← Polynomial.C_mul]
    congr 1
    field_simp [hHne]
  calc
    _ = (sixNodeTangentOrbitQuadraticVariation lam w z 2 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1) +
        (sixNodeTangentOrbitQuadraticVariation lam w z 1 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0) := by abel
    _ = (sixNodeTangentOrbitQuadraticVariation lam w z 1 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0) +
        (sixNodeTangentOrbitQuadraticVariation lam w z 1 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0) := by rw [hrec]
    _ = Polynomial.C (-(2 : ℝ)) *
        (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1) := by
      rw [show Polynomial.C (-(2 : ℝ)) = -(2 : Polynomial ℝ) by
        simp only [map_neg, Polynomial.C_ofNat]]
      ring
    _ = (Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          Polynomial.C (threeStepWeightEnergy lam w)) *
        (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1) := by rw [hscale]
    _ = Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        (Polynomial.C (threeStepWeightEnergy lam w) *
          (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
            sixNodeTangentOrbitQuadraticVariation lam w z 1)) := by
      rw [mul_assoc]
    _ = _ := by rw [← hrem]

/-- The derivative of the two-block recovered-quadratic composite is the
quadratic tangent-orbit jet at phase two. -/
theorem sixNode_quadraticVariation_return_eq_tangentOrbit_two
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightReturn lam v)) w z =
      sixNodeTangentOrbitQuadraticVariation lam w z 2 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let KF : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let w₁ := T w
  let z₁ := (fderiv ℝ T w) z
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ : ∀ i, 0 < w₁ i := by
    simpa [w₁, T] using
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hw hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  have hreturn : T w₁ = w := by
    simpa [w₁, T, threeStepWeightReturn] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hT₀ : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne').differentiableAt
      (by simp)
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hT₁ : DifferentiableAt ℝ T w₁ :=
    (contDiffAt_threeStepWeightMap lam hdet₁ hH₁pos.ne').differentiableAt
      (by simp)
  have hKT₁ (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ ((KF ∘ T) v).coeff (j : ℕ)) w₁ := by
    change DifferentiableAt ℝ
      ((fun v ↦ (KF v).coeff (j : ℕ)) ∘ T) w₁
    have houter : DifferentiableAt ℝ
        (fun v ↦ (KF v).coeff (j : ℕ)) (T w₁) := by
      rw [hreturn]
      exact
        (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
          hlam hw j).differentiableAt (by simp)
    exact houter.comp w₁ hT₁
  have hchain := sixNodeMonicQuadraticDirectionalVariation_comp
    (G := T) (K := KF ∘ T) (w := w) (z := z) hT₀ hKT₁
  have hnext := sixNode_quadraticVariation_fixedSheet_tangentStep
    (lam := lam) (w := w₁) (z := z₁) hlam hw₁ hfixed₁
  calc
    _ = sixNodeMonicQuadraticDirectionalVariation ((KF ∘ T) ∘ T) w z := by
      rfl
    _ = sixNodeMonicQuadraticDirectionalVariation
        (fun v ↦ KF (T v)) w₁ z₁ := by
      simpa only [Function.comp_def] using hchain
    _ = sixNodeMonicQuadraticDirectionalVariation KF (T w₁)
        ((fderiv ℝ T w₁) z₁) := by simpa [KF, T] using hnext
    _ = _ := by
      rfl

/-- The actual recovered-quadratic derivative has the triangular
two-block shear from the linearized factor identity. -/
theorem sixNode_quadraticVariation_tangentTwoStep_shear
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let K := sixNodeExplicitRecoveredQuadratic lam w
    let u := sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w z
    sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightReturn lam v)) w z -
        sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) w z =
      Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        sixNodeFactorRemainder K (sixNodeNodalPolynomial lam * u) := by
  dsimp only
  rw [sixNode_quadraticVariation_return_eq_tangentOrbit_two
    (z := z) hlam hw hfixed]
  simpa [sixNodeTangentOrbitQuadraticVariation,
    sixNodeTangentOrbitNormalVariation, sixNodeCanonicalWeightOrbit,
    sixNodeCanonicalWeightTangentOrbit] using
      sixNode_quadraticVariation_tangentOrbitTwoStep_shear
        (z := z) hlam hw hfixed

end

end ProofProject
