module

public import ProofProject.SixNodeCoordinateKernel
public import ProofProject.SixNodeFixedSheet

@[expose] public section


/-!
# The actual clean six-node coordinate differential

This file connects the explicit smooth `(H,K,U)` coordinate map to the exact
polynomial kernel theorem.  All differentiation is performed along affine
lines in weight space, which keeps the coefficient calculations finite and
transparent.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- Canonical recovery written using the explicit interpolated quadratic. -/
theorem sixNode_explicit_recovery_identity_of_positive
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (i : Fin 6) :
    w i * (sixNodeCanonicalCubic lam w).eval (lam i) =
      threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) := by
  obtain ⟨phase, hphase⟩ := exists_sixNodeCanonicalFactorPhase hlam hw
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
  simpa [hphase.weight_eq, hphase.cubic_eq, hphase.energy_eq] using
    phase.recovery i

/-- The explicit recovered quadratic is monic of degree two at every
positive six-node weight. -/
theorem sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    Polynomial.IsMonicOfDegree
      (sixNodeExplicitRecoveredQuadratic lam w) 2 := by
  obtain ⟨phase, hphase⟩ := exists_sixNodeCanonicalFactorPhase hlam hw
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
  exact phase.secondKind_monic

/-- The explicit completion normal is affine at every positive regular
weight. -/
theorem sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hnext : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  obtain ⟨current, hcurrent⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hw
  obtain ⟨next, hnextPhase⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hnext
  have hweightStep : IsSixNodeRecoveredWeightStep current next :=
    hcurrent.weightStep hnextPhase
  obtain ⟨U, hU⟩ :=
    exists_sixNodeFactorNormalStep hlam current next hweightStep
  exact sixNodeExplicitFactorNormal_natDegree_le_one
    hlam hcurrent hnextPhase hU

/-- The canonical finite-moment data satisfy the exact explicit factor
identity on the positive regular chart. -/
theorem sixNode_explicit_factor_identity_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    sixNodeExplicitRecoveredQuadratic lam w *
          sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam *
          (sixNodeExplicitRecoveredQuadratic lam w +
            sixNodeExplicitFactorNormal lam w) +
        Polynomial.C
            (threeStepWeightEnergy lam (threeStepWeightMap lam w)) *
          sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightMap lam w) := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hnext : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  obtain ⟨current, hcurrent⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hw
  obtain ⟨next, hnextPhase⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hnext
  have hweightStep : IsSixNodeRecoveredWeightStep current next :=
    hcurrent.weightStep hnextPhase
  obtain ⟨U, hU⟩ :=
    exists_sixNodeFactorNormalStep hlam current next hweightStep
  have hK := sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hcurrent
  have hKnext :=
    sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hnextPhase
  have hUnormal := sixNodeExplicitFactorNormal_eq
    hlam hcurrent hnextPhase hU
  rw [hK, hKnext, hUnormal, ← hcurrent.cubic_eq,
    ← hnextPhase.cubic_eq, ← hnextPhase.energy_eq]
  exact hU.2

/-- On a positive canonical fixed sheet, the current cubic is nonzero at
every spectral node.  Thus the next weight remains in the positive chart. -/
theorem sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  intro i hi
  have hnode := sixNode_product_at_nodes_of_fixedSheet hfixed i
  rw [sixNodeCanonicalCubic_eval, sixNodeCanonicalCubic_eval, hi,
    zero_mul] at hnode
  exact hHpos.ne' hnode.symm

/-- Exact base values of the recovered coordinates on a positive fixed
sheet.  The next energy and recovered quadratic agree with the current
ones, and the affine completion normal vanishes.

The proof uses only the exact factor identity and degree separation:
`D * U` has degree at least six if `U ≠ 0`, whereas the remaining
difference of scaled quadratics has degree at most two. -/
theorem sixNode_explicit_fixedSheet_base_coordinates
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    threeStepWeightEnergy lam (threeStepWeightMap lam w) =
        threeStepWeightEnergy lam w ∧
      sixNodeExplicitRecoveredQuadratic lam (threeStepWeightMap lam w) =
        sixNodeExplicitRecoveredQuadratic lam w ∧
      sixNodeExplicitFactorNormal lam w = 0 := by
  let H := threeStepWeightEnergy lam w
  let H₁ := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let K₁ := sixNodeExplicitRecoveredQuadratic lam (threeStepWeightMap lam w)
  let U := sixNodeExplicitFactorNormal lam w
  let D := sixNodeNodalPolynomial lam
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  have hHpos : 0 < H := by
    simpa [H] using sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  have hnext : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hK : Polynomial.IsMonicOfDegree K 2 := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive hlam hw
  have hK₁ : Polynomial.IsMonicOfDegree K₁ 2 := by
    simpa [K₁] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive hlam hnext
  have hUdeg : U.natDegree ≤ 1 := by
    simpa [U] using
      sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
        hlam hw heval
  have hfactor : K * P * Q = D * (K + U) + Polynomial.C H₁ * K₁ := by
    simpa [K, P, Q, D, U, H₁] using
      sixNode_explicit_factor_identity_of_positive_regular hlam hw heval
  have hfixed' : P * Q = D + Polynomial.C H := by
    simpa [P, Q, D, H] using hfixed
  have hDU : D * U = Polynomial.C H * K - Polynomial.C H₁ * K₁ := by
    calc
      D * U = D * (K + U) - D * K := by ring
      _ = K * P * Q - Polynomial.C H₁ * K₁ - D * K := by
        rw [hfactor]
        ring
      _ = K * (P * Q) - Polynomial.C H₁ * K₁ - D * K := by ring
      _ = K * (D + Polynomial.C H) - Polynomial.C H₁ * K₁ - D * K := by
        rw [hfixed']
      _ = Polynomial.C H * K - Polynomial.C H₁ * K₁ := by
        ring
  have hUzero : U = 0 := by
    by_contra hUne
    have hDne : D ≠ 0 := by
      exact (sixNodeNodalPolynomial_isMonicOfDegree lam).monic.ne_zero
    have hDUdegree : (D * U).natDegree = D.natDegree + U.natDegree :=
      Polynomial.natDegree_mul hDne hUne
    have hrightDegree :
        (Polynomial.C H * K - Polynomial.C H₁ * K₁).natDegree ≤ 2 := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · exact (Polynomial.natDegree_C_mul_le H K).trans
          hK.natDegree_eq.le
      · exact (Polynomial.natDegree_C_mul_le H₁ K₁).trans
          hK₁.natDegree_eq.le
    have hge : 6 ≤ (D * U).natDegree := by
      rw [hDUdegree,
        (sixNodeNodalPolynomial_isMonicOfDegree lam).natDegree_eq]
      omega
    rw [hDU] at hge
    omega
  have hscaled : Polynomial.C H * K = Polynomial.C H₁ * K₁ := by
    rw [hUzero, mul_zero] at hDU
    exact sub_eq_zero.mp hDU.symm
  have hHeq : H₁ = H := by
    have hcoeff := congrArg (fun F : Polynomial ℝ ↦ F.coeff 2) hscaled
    have hKcoeff : K.coeff 2 = 1 := by
      rw [← hK.natDegree_eq]
      exact hK.monic.coeff_natDegree
    have hK₁coeff : K₁.coeff 2 = 1 := by
      rw [← hK₁.natDegree_eq]
      exact hK₁.monic.coeff_natDegree
    simpa [Polynomial.coeff_C_mul, hKcoeff, hK₁coeff] using hcoeff.symm
  have hKeq : K₁ = K := by
    rw [hHeq] at hscaled
    exact (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hHpos.ne')
      hscaled).symm
  exact ⟨by simpa [H, H₁] using hHeq,
    by simpa [K, K₁] using hKeq,
    by simpa [U] using hUzero⟩

/-- Probability normalization in recovered fixed-sheet coordinates. -/
theorem sixNode_explicit_fixedSheet_mass
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    ∑ i : Fin 6, sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (lam i) = 1 := by
  have hH :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  calc
    (∑ i : Fin 6, sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (lam i)) =
        ∑ i : Fin 6, w i := by
      apply Finset.sum_congr rfl
      intro i _
      have hrec := sixNode_explicit_recovery_identity_of_positive hlam hw i
      have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
      apply mul_left_cancel₀ hH
      calc
        threeStepWeightEnergy lam w *
            (sixNodeNodalWeight lam i *
              (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) *
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval (lam i)) =
            (threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
              (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i)) *
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval (lam i) := by ring
        _ = (w i * (sixNodeCanonicalCubic lam w).eval (lam i)) *
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval (lam i) := by rw [← hrec]
        _ = w i * ((sixNodeCanonicalCubic lam w).eval (lam i) *
              (sixNodeCanonicalCubic lam
                (threeStepWeightMap lam w)).eval (lam i)) := by ring
        _ = w i * threeStepWeightEnergy lam w := by rw [hprod]
        _ = threeStepWeightEnergy lam w * w i := by ring
    _ = 1 := hsum

/-- The affine line through a weight in a displayed tangent direction. -/
def sixNodeAffineWeightLine
    (w z : Fin 6 → ℝ) (s : ℝ) : Fin 6 → ℝ :=
  fun i ↦ w i + s * z i

theorem hasDerivAt_sixNodeAffineWeightLine (w z : Fin 6 → ℝ) :
    HasDerivAt (sixNodeAffineWeightLine w z) z 0 := by
  apply hasDerivAt_pi.2
  intro i
  convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1 <;>
      simp [sixNodeAffineWeightLine]
  funext x
  rfl

theorem hasDerivAt_sixNodeAffineWeightLine_apply
    (w z : Fin 6 → ℝ) (i : Fin 6) :
    HasDerivAt (fun s ↦ sixNodeAffineWeightLine w z s i) (z i) 0 := by
  have hi := hasFDerivAt_pi'.1
    (hasDerivAt_sixNodeAffineWeightLine w z).hasFDerivAt i
  simpa using hi.hasDerivAt

@[simp]
theorem sixNodeAffineWeightLine_zero (w z : Fin 6 → ℝ) :
    sixNodeAffineWeightLine w z 0 = w := by
  funext i
  simp [sixNodeAffineWeightLine]

theorem eventually_sixNodeAffineWeightLine_positive
    {w z : Fin 6 → ℝ} (hw : ∀ i, 0 < w i) :
    ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < sixNodeAffineWeightLine w z s i := by
  rw [Filter.eventually_all]
  intro i
  have hline : Filter.Tendsto (sixNodeAffineWeightLine w z)
      (nhds 0) (nhds w) := by
    simpa using
      (hasDerivAt_sixNodeAffineWeightLine w z).continuousAt.tendsto
  have hi : Filter.Tendsto (fun s ↦ sixNodeAffineWeightLine w z s i)
      (nhds 0) (nhds (w i)) := by
    simpa only [Function.comp_def] using
      (continuousAt_apply i w).tendsto.comp hline
  exact hi.eventually (eventually_gt_nhds (hw i))

theorem eventually_sixNodeAffineWeightLine_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      threeStepWeightEval lam (sixNodeAffineWeightLine w z s) (lam i) ≠ 0 := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  rw [Filter.eventually_all]
  intro i
  have hline : Filter.Tendsto (sixNodeAffineWeightLine w z)
      (nhds 0) (nhds w) := by
    simpa using
      (hasDerivAt_sixNodeAffineWeightLine w z).continuousAt.tendsto
  have hi : Filter.Tendsto
      (fun s ↦ threeStepWeightEval lam
        (sixNodeAffineWeightLine w z s) (lam i))
      (nhds 0) (nhds (threeStepWeightEval lam w (lam i))) := by
    simpa only [Function.comp_def] using
      (contDiffAt_threeStepWeightEval lam hdet (lam i)).continuousAt.tendsto.comp
        hline
  exact hi.eventually (eventually_ne_nhds (heval i))

/-- Restriction of an actual Fréchet derivative to an affine weight line. -/
theorem DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 6 → ℝ) → F} {w z : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun s ↦ f (sixNodeAffineWeightLine w z s))
      ((fderiv ℝ f w) z) 0 := by
  simpa only [Function.comp_def] using
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_sixNodeAffineWeightLine w z) (by simp)

/-- The lower-degree variation of a monic cubic family. -/
def sixNodeCubicDirectionalVariation
    (F : (Fin 6 → ℝ) → Polynomial ℝ)
    (w z : Fin 6 → ℝ) : Polynomial ℝ :=
  Polynomial.C ((fderiv ℝ (fun v ↦ (F v).coeff 2) w) z) *
      Polynomial.X ^ 2 +
    Polynomial.C ((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) *
      Polynomial.X +
    Polynomial.C ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)

/-- The affine variation of a monic quadratic family. -/
def sixNodeMonicQuadraticDirectionalVariation
    (F : (Fin 6 → ℝ) → Polynomial ℝ)
    (w z : Fin 6 → ℝ) : Polynomial ℝ :=
  Polynomial.C ((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) *
      Polynomial.X +
    Polynomial.C ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)

/-- Directional variation of an affine polynomial family. -/
def sixNodeAffinePolynomialDirectionalVariation
    (F : (Fin 6 → ℝ) → Polynomial ℝ)
    (w z : Fin 6 → ℝ) : Polynomial ℝ :=
  Polynomial.C ((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) *
      Polynomial.X +
    Polynomial.C ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)

theorem sixNodeMonicQuadraticDirectionalVariation_eq_zero
    {F : (Fin 6 → ℝ) → Polynomial ℝ} {w z : Fin 6 → ℝ}
    (hzero : ∀ j : Fin 2,
      (fderiv ℝ (fun v ↦ (F v).coeff (j : ℕ)) w) z = 0) :
    sixNodeMonicQuadraticDirectionalVariation F w z = 0 := by
  have h0 : (fderiv ℝ (fun v ↦ (F v).coeff 0) w) z = 0 := by
    simpa using hzero (0 : Fin 2)
  have h1 : (fderiv ℝ (fun v ↦ (F v).coeff 1) w) z = 0 := by
    simpa using hzero (1 : Fin 2)
  simp [sixNodeMonicQuadraticDirectionalVariation, h0, h1]

theorem sixNodeAffinePolynomialDirectionalVariation_eq_zero
    {F : (Fin 6 → ℝ) → Polynomial ℝ} {w z : Fin 6 → ℝ}
    (hzero : ∀ j : Fin 2,
      (fderiv ℝ (fun v ↦ (F v).coeff (j : ℕ)) w) z = 0) :
    sixNodeAffinePolynomialDirectionalVariation F w z = 0 := by
  have h0 : (fderiv ℝ (fun v ↦ (F v).coeff 0) w) z = 0 := by
    simpa using hzero (0 : Fin 2)
  have h1 : (fderiv ℝ (fun v ↦ (F v).coeff 1) w) z = 0 := by
    simpa using hzero (1 : Fin 2)
  simp [sixNodeAffinePolynomialDirectionalVariation, h0, h1]

theorem sixNodeCubicDirectionalVariation_natDegree_le_two
    (F : (Fin 6 → ℝ) → Polynomial ℝ) (w z : Fin 6 → ℝ) :
    (sixNodeCubicDirectionalVariation F w z).natDegree ≤ 2 := by
  exact Polynomial.natDegree_quadratic_le

theorem sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one
    (F : (Fin 6 → ℝ) → Polynomial ℝ) (w z : Fin 6 → ℝ) :
    (sixNodeMonicQuadraticDirectionalVariation F w z).natDegree ≤ 1 := by
  exact Polynomial.natDegree_linear_le

theorem sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one
    (F : (Fin 6 → ℝ) → Polynomial ℝ) (w z : Fin 6 → ℝ) :
    (sixNodeAffinePolynomialDirectionalVariation F w z).natDegree ≤ 1 := by
  exact Polynomial.natDegree_linear_le

theorem monicCubic_eval_eq_coefficients
    {P : Polynomial ℝ} (hP : Polynomial.IsMonicOfDegree P 3) (t : ℝ) :
    P.eval t = t ^ 3 + P.coeff 2 * t ^ 2 + P.coeff 1 * t + P.coeff 0 := by
  have hdeg : P.natDegree < 4 := by rw [hP.natDegree_eq]; omega
  have hc3 : P.coeff 3 = 1 := by
    rw [← hP.natDegree_eq]
    exact hP.monic.coeff_natDegree
  rw [Polynomial.eval_eq_sum_range' hdeg]
  norm_num [Finset.sum_range_succ, hc3]
  ring

theorem monicQuadratic_eval_eq_coefficients
    {K : Polynomial ℝ} (hK : Polynomial.IsMonicOfDegree K 2) (t : ℝ) :
    K.eval t = t ^ 2 + K.coeff 1 * t + K.coeff 0 := by
  have hdeg : K.natDegree < 3 := by rw [hK.natDegree_eq]; omega
  have hc2 : K.coeff 2 = 1 := by
    rw [← hK.natDegree_eq]
    exact hK.monic.coeff_natDegree
  rw [Polynomial.eval_eq_sum_range' hdeg]
  norm_num [Finset.sum_range_succ, hc2]
  ring

theorem affinePolynomial_eval_eq_coefficients
    {U : Polynomial ℝ} (hU : U.natDegree ≤ 1) (t : ℝ) :
    U.eval t = U.coeff 1 * t + U.coeff 0 := by
  have hdeg : U.natDegree < 2 := hU.trans_lt (by omega)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  norm_num [Finset.sum_range_succ]
  ring

/-- Evaluation of the cubic directional-variation polynomial is the actual
derivative of evaluation along the affine weight line. -/
theorem hasDerivAt_monicCubicFamily_eval_alongLine
    {F : (Fin 6 → ℝ) → Polynomial ℝ} {w z : Fin 6 → ℝ}
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (F (sixNodeAffineWeightLine w z s)) 3)
    (hdiff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun v ↦ (F v).coeff (j : ℕ)) w)
    (t : ℝ) :
    HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).eval t)
      ((sixNodeCubicDirectionalVariation F w z).eval t) 0 := by
  have h0 : HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 0)
      ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z) 0 := by
    simpa using DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) (hdiff (0 : Fin 3))
  have h1 : HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 1)
      ((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) 0 := by
    simpa using DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) (hdiff (1 : Fin 3))
  have h2 : HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 2)
      ((fderiv ℝ (fun v ↦ (F v).coeff 2) w) z) 0 := by
    simpa using DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) (hdiff (2 : Fin 3))
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 3 +
        (F (sixNodeAffineWeightLine w z s)).coeff 2 * t ^ 2 +
        (F (sixNodeAffineWeightLine w z s)).coeff 1 * t +
        (F (sixNodeAffineWeightLine w z s)).coeff 0)
      (((fderiv ℝ (fun v ↦ (F v).coeff 2) w) z) * t ^ 2 +
        ((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * t +
        ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 := by
    convert (((hasDerivAt_const (x := (0 : ℝ)) (t ^ 3)).add
      (h2.mul_const (t ^ 2))).add (h1.mul_const t)).add h0 using 1 <;>
        first | subsingleton | rfl | ring
  have heq :
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ t ^ 3 +
        (F (sixNodeAffineWeightLine w z s)).coeff 2 * t ^ 2 +
        (F (sixNodeAffineWeightLine w z s)).coeff 1 * t +
        (F (sixNodeAffineWeightLine w z s)).coeff 0) := by
    filter_upwards [hmono] with s hs
    exact monicCubic_eval_eq_coefficients hs t
  apply (hexplicit.congr_of_eventuallyEq heq).congr_deriv
  simp [sixNodeCubicDirectionalVariation]

/-- The analogous evaluation derivative for a locally monic quadratic. -/
theorem hasDerivAt_monicQuadraticFamily_eval_alongLine
    {F : (Fin 6 → ℝ) → Polynomial ℝ} {w z : Fin 6 → ℝ}
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (F (sixNodeAffineWeightLine w z s)) 2)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun v ↦ (F v).coeff (j : ℕ)) w)
    (t : ℝ) :
    HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).eval t)
      ((sixNodeMonicQuadraticDirectionalVariation F w z).eval t) 0 := by
  have h0 : HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 0)
      ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z) 0 := by
    simpa using DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) (hdiff (0 : Fin 2))
  have h1 : HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 1)
      ((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) 0 := by
    simpa using DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) (hdiff (1 : Fin 2))
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 2 +
        (F (sixNodeAffineWeightLine w z s)).coeff 1 * t +
        (F (sixNodeAffineWeightLine w z s)).coeff 0)
      (((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * t +
        ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (t ^ 2)).add
      (h1.mul_const t)).add h0 using 1 <;>
        first | subsingleton | rfl | ring
  have heq :
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ t ^ 2 +
        (F (sixNodeAffineWeightLine w z s)).coeff 1 * t +
        (F (sixNodeAffineWeightLine w z s)).coeff 0) := by
    filter_upwards [hmono] with s hs
    exact monicQuadratic_eval_eq_coefficients hs t
  apply (hexplicit.congr_of_eventuallyEq heq).congr_deriv
  simp [sixNodeMonicQuadraticDirectionalVariation]

/-- Evaluation derivative for a locally affine polynomial family. -/
theorem hasDerivAt_affinePolynomialFamily_eval_alongLine
    {F : (Fin 6 → ℝ) → Polynomial ℝ} {w z : Fin 6 → ℝ}
    (haffine : ∀ᶠ s in nhds (0 : ℝ),
      (F (sixNodeAffineWeightLine w z s)).natDegree ≤ 1)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun v ↦ (F v).coeff (j : ℕ)) w)
    (t : ℝ) :
    HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).eval t)
      ((sixNodeAffinePolynomialDirectionalVariation F w z).eval t) 0 := by
  have h0 : HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 0)
      ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z) 0 := by
    simpa using DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) (hdiff (0 : Fin 2))
  have h1 : HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 1)
      ((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) 0 := by
    simpa using DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) (hdiff (1 : Fin 2))
  have hexplicit : HasDerivAt
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 1 * t +
        (F (sixNodeAffineWeightLine w z s)).coeff 0)
      (((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * t +
        ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 := by
    exact (h1.mul_const t).add h0
  have heq :
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ (F (sixNodeAffineWeightLine w z s)).coeff 1 * t +
        (F (sixNodeAffineWeightLine w z s)).coeff 0) := by
    filter_upwards [haffine] with s hs
    exact affinePolynomial_eval_eq_coefficients hs t
  apply (hexplicit.congr_of_eventuallyEq heq).congr_deriv
  simp [sixNodeAffinePolynomialDirectionalVariation]

/-- Coefficientwise differentiation of the exact six-node recovery identity
along an arbitrary affine weight line. -/
theorem sixNode_explicit_recovery_directional_identity
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (i : Fin 6) :
    z i * (sixNodeCanonicalCubic lam w).eval (lam i) +
        w i *
          (sixNodeCubicDirectionalVariation
            (sixNodeCanonicalCubic lam) w z).eval (lam i) =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z *
          sixNodeNodalWeight lam i *
          (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) +
        threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
          (sixNodeMonicQuadraticDirectionalVariation
            (sixNodeExplicitRecoveredQuadratic lam) w z).eval (lam i) := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hpos := eventually_sixNodeAffineWeightLine_positive (z := z) hw
  have hPmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeCanonicalCubic lam (sixNodeAffineWeightLine w z s)) 3 :=
    Filter.Eventually.of_forall fun s ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hKmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeAffineWeightLine w z s)) 2 := by
    filter_upwards [hpos] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs
  have hPdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt (by simp)
  have hKdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦
        (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hw j).differentiableAt (by simp)
  have hPline := hasDerivAt_monicCubicFamily_eval_alongLine
    hPmono hPdiff (lam i)
  have hKline := hasDerivAt_monicQuadraticFamily_eval_alongLine
    hKmono hKdiff (lam i)
  have hHdiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt (by simp)
  have hHline :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hHdiff
  have hleft :=
    (hasDerivAt_sixNodeAffineWeightLine_apply w z i).mul hPline
  have hright :=
    (hHline.mul_const (sixNodeNodalWeight lam i)).mul hKline
  have heq :
      (fun s ↦ sixNodeAffineWeightLine w z s i *
        (sixNodeCanonicalCubic lam
          (sixNodeAffineWeightLine w z s)).eval (lam i)) =ᶠ[nhds 0]
      (fun s ↦ threeStepWeightEnergy lam
          (sixNodeAffineWeightLine w z s) * sixNodeNodalWeight lam i *
        (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeAffineWeightLine w z s)).eval (lam i)) := by
    filter_upwards [hpos] with s hs
    exact sixNode_explicit_recovery_identity_of_positive hlam hs i
  have hderiv := hleft.unique (hright.congr_of_eventuallyEq heq)
  simpa [sixNodeAffineWeightLine_zero] using hderiv

/-- Coefficientwise differentiation of the exact canonical factor identity.
This is the actual-map counterpart of the abstract linearized factor
relation; no choice-based recovered coordinate occurs. -/
theorem sixNode_explicit_factor_directional_identity
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (t : ℝ) :
    (sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) w z).eval t *
          (sixNodeCanonicalCubic lam w).eval t *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval t +
        (sixNodeExplicitRecoveredQuadratic lam w).eval t *
          (sixNodeCubicDirectionalVariation
            (sixNodeCanonicalCubic lam) w z).eval t *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval t +
        (sixNodeExplicitRecoveredQuadratic lam w).eval t *
          (sixNodeCanonicalCubic lam w).eval t *
          (sixNodeCubicDirectionalVariation
            (fun v ↦ sixNodeCanonicalCubic lam
              (threeStepWeightMap lam v)) w z).eval t =
      (sixNodeNodalPolynomial lam).eval t *
        ((sixNodeMonicQuadraticDirectionalVariation
            (sixNodeExplicitRecoveredQuadratic lam) w z).eval t +
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval t) +
        (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
          (threeStepWeightMap lam v)) w) z *
          (sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightMap lam w)).eval t +
        threeStepWeightEnergy lam (threeStepWeightMap lam w) *
          (sixNodeMonicQuadraticDirectionalVariation
            (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
              (threeStepWeightMap lam v)) w z).eval t := by
  let line := sixNodeAffineWeightLine w z
  let w₁ := threeStepWeightMap lam w
  let P : (Fin 6 → ℝ) → Polynomial ℝ := sixNodeCanonicalCubic lam
  let Q : (Fin 6 → ℝ) → Polynomial ℝ :=
    fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)
  let K : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let K₁ : (Fin 6 → ℝ) → Polynomial ℝ :=
    fun v ↦ sixNodeExplicitRecoveredQuadratic lam (threeStepWeightMap lam v)
  let U : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitFactorNormal lam
  let H₁ : (Fin 6 → ℝ) → ℝ :=
    fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ : ∀ i, 0 < w₁ i := fun i ↦ by
    dsimp [w₁]
    exact threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) w :=
    contDiffAt_threeStepWeightMap lam hdet hHpos.ne'
  have hpos := eventually_sixNodeAffineWeightLine_positive (z := z) hw
  have hregular := eventually_sixNodeAffineWeightLine_regular
    (z := z) hlam hw heval
  have hnextPos : ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      0 < threeStepWeightMap lam (line s) i := by
    filter_upwards [hpos, hregular] with s hs hr
    have hHs := sixNode_threeStepWeightEnergy_pos_of_positive hlam hs
    exact fun i ↦ threeStepWeightMap_pos (hs i) (hr i) hHs
  have hPmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (P (line s)) 3 :=
    Filter.Eventually.of_forall fun s ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hQmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (Q (line s)) 3 :=
    Filter.Eventually.of_forall fun s ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hKmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K (line s)) 2 := by
    filter_upwards [hpos] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs
  have hK₁mono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K₁ (line s)) 2 := by
    filter_upwards [hnextPos] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs
  have hUaffine : ∀ᶠ s in nhds (0 : ℝ), (U (line s)).natDegree ≤ 1 := by
    filter_upwards [hpos, hregular] with s hs hr
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
      hlam hs hr
  have hPdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (P v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt (by simp)
  have hQdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (Q v).coeff (j : ℕ)) w :=
    by
      change DifferentiableAt ℝ
        ((fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) ∘
          threeStepWeightMap lam) w
      exact ContDiffAt.differentiableAt
        ((contDiffAt_sixNodeCanonicalCubic_coeff hdet₁ j).comp w hmap)
        (by simp)
  have hKdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (K v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hw j).differentiableAt (by simp)
  have hK₁diff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (K₁ v).coeff (j : ℕ)) w :=
    by
      change DifferentiableAt ℝ
        ((fun v ↦ (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) ∘
          threeStepWeightMap lam) w
      exact ContDiffAt.differentiableAt
        ((contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
          hlam hw₁ j).comp w hmap) (by simp)
  have hUdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (U v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
      hlam hw heval j).differentiableAt (by simp)
  have hH₁diff : DifferentiableAt ℝ H₁ w :=
    by
      change DifferentiableAt ℝ
        ((fun v ↦ threeStepWeightEnergy lam v) ∘ threeStepWeightMap lam) w
      exact ContDiffAt.differentiableAt
        ((contDiffAt_threeStepWeightEnergy lam hdet₁).comp w hmap)
        (by simp)
  have hPline := hasDerivAt_monicCubicFamily_eval_alongLine
    hPmono hPdiff t
  have hQline := hasDerivAt_monicCubicFamily_eval_alongLine
    hQmono hQdiff t
  have hKline := hasDerivAt_monicQuadraticFamily_eval_alongLine
    hKmono hKdiff t
  have hK₁line := hasDerivAt_monicQuadraticFamily_eval_alongLine
    hK₁mono hK₁diff t
  have hUline := hasDerivAt_affinePolynomialFamily_eval_alongLine
    hUaffine hUdiff t
  have hH₁line :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hH₁diff
  have hleft := (hKline.mul hPline).mul hQline
  have hright :=
    ((hasDerivAt_const (x := (0 : ℝ))
        ((sixNodeNodalPolynomial lam).eval t)).mul (hKline.add hUline)).add
      (hH₁line.mul hK₁line)
  have heq :
      (fun s ↦ (K (line s)).eval t * (P (line s)).eval t *
        (Q (line s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ (sixNodeNodalPolynomial lam).eval t *
          ((K (line s)).eval t + (U (line s)).eval t) +
        H₁ (line s) * (K₁ (line s)).eval t) := by
    filter_upwards [hpos, hregular] with s hs hr
    have hfactor := sixNode_explicit_factor_identity_of_positive_regular
      hlam hs hr
    have := congrArg (fun F : Polynomial ℝ ↦ F.eval t) hfactor
    simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      P, Q, K, K₁, U, H₁, line] using this
  have hderiv := hleft.unique (hright.congr_of_eventuallyEq heq)
  dsimp [P, Q, K, K₁, U, H₁, line] at hderiv
  simp only [sixNodeAffineWeightLine_zero] at hderiv
  convert hderiv using 1 <;> ring

/-- Vanishing of the actual coordinate derivative is exactly vanishing of
the energy, the two free recovered-quadratic coefficients, and the two
affine-normal coefficients. -/
theorem sixNodeExplicitFactorCoordinates_fderiv_kernel_components
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (hker : (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z = 0) :
    (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z = 0 ∧
      (∀ j : Fin 2,
        (fderiv ℝ (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z = 0) ∧
      (∀ j : Fin 2,
        (fderiv ℝ (fun v ↦
          (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z = 0) := by
  let H : (Fin 6 → ℝ) → ℝ := fun v ↦ threeStepWeightEnergy lam v
  let KC : (Fin 6 → ℝ) → Fin 2 → ℝ :=
    sixNodeExplicitRecoveredQuadraticCoefficients lam
  let UC : (Fin 6 → ℝ) → Fin 2 → ℝ :=
    sixNodeExplicitFactorNormalCoefficients lam
  have hcoord : DifferentiableAt ℝ
      (sixNodeExplicitFactorCoordinates lam) w :=
    (contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hlam hw heval).differentiableAt (by simp)
  have hcoord' : DifferentiableAt ℝ (fun v ↦ (H v, KC v, UC v)) w := by
    change DifferentiableAt ℝ (sixNodeExplicitFactorCoordinates lam) w
    exact hcoord
  have hHdiff : DifferentiableAt ℝ H w := hcoord'.fst
  have hKCdiff : DifferentiableAt ℝ KC w := hcoord'.snd.fst
  have hUCdiff : DifferentiableAt ℝ UC w := hcoord'.snd.snd
  have hfderiv :
      fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w =
        (fderiv ℝ H w).prod
          ((fderiv ℝ KC w).prod (fderiv ℝ UC w)) := by
    have hKU := hKCdiff.fderiv_prodMk hUCdiff
    have hfull := hHdiff.fderiv_prodMk (hKCdiff.prodMk hUCdiff)
    rw [hKU] at hfull
    rw [show sixNodeExplicitFactorCoordinates lam =
        (fun v ↦ (H v, KC v, UC v)) by
      funext v
      rfl]
    exact hfull
  rw [hfderiv] at hker
  have hH : (fderiv ℝ H w) z = 0 := by
    exact congrArg Prod.fst hker
  have hKC : (fderiv ℝ KC w) z = 0 := by
    exact congrArg (fun x ↦ x.2.1) hker
  have hUC : (fderiv ℝ UC w) z = 0 := by
    exact congrArg (fun x ↦ x.2.2) hker
  refine ⟨by simpa [H] using hH, ?_, ?_⟩
  · intro j
    have hj := congrFun hKC j
    calc
      (fderiv ℝ (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z =
          ((ContinuousLinearMap.proj j).comp (fderiv ℝ KC w)) z := by
        exact congrArg (fun L ↦ L z) (fderiv_apply hKCdiff j)
      _ = (fderiv ℝ KC w) z j := rfl
      _ = 0 := by simpa using hj
  · intro j
    have hj := congrFun hUC j
    calc
      (fderiv ℝ (fun v ↦
          (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z =
          ((ContinuousLinearMap.proj j).comp (fderiv ℝ UC w)) z := by
        exact congrArg (fun L ↦ L z) (fderiv_apply hUCdiff j)
      _ = (fderiv ℝ UC w) z j := rfl
      _ = 0 := by simpa using hj

/-- The actual restricted coordinate derivative has trivial kernel at a
positive clean coprime fixed sheet. -/
theorem sixNodeExplicitFactorCoordinateTangentFDeriv_ker_eq_zero_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (z : SixNodeProbabilityTangent)
    (hker : sixNodeExplicitFactorCoordinateTangentFDeriv lam w z = 0) :
    z = 0 := by
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) w z.1
  let q := sixNodeCubicDirectionalVariation
    (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) w z.1
  let k₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam v)) w z.1
  let eta := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
    (threeStepWeightMap lam v)) w) z.1
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hH : threeStepWeightEnergy lam w ≠ 0 := hHpos.ne'
  have heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  have hker' :
      (fderiv ℝ (sixNodeExplicitFactorCoordinates lam) w) z.1 = 0 := by
    simpa [sixNodeExplicitFactorCoordinateTangentFDeriv] using hker
  obtain ⟨hdH, hdK, hdU⟩ :=
    sixNodeExplicitFactorCoordinates_fderiv_kernel_components
      hlam hw heval hker'
  have hkzero : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w z.1 = 0 :=
    sixNodeMonicQuadraticDirectionalVariation_eq_zero hdK
  have huzero : sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w z.1 = 0 :=
    sixNodeAffinePolynomialDirectionalVariation_eq_zero hdU
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  have hPne (i : Fin 6) : P.eval (lam i) ≠ 0 := by
    simpa [P, sixNodeCanonicalCubic_eval] using heval i
  have hrecDir (i : Fin 6) :
      z.1 i * P.eval (lam i) + w i * p.eval (lam i) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity
      (z := z.1) hlam hw i
    rw [hdH, hkzero] at hi
    simpa [P, p] using hi
  have hzsum : ∑ i : Fin 6, z.1 i = 0 := by
    exact z.2
  have hmassTangent :
      ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        p.eval (lam i) / P.eval (lam i) ^ 2 = 0 := by
    have hterm (i : Fin 6) :
        sixNodeNodalWeight lam i * K.eval (lam i) * p.eval (lam i) /
            P.eval (lam i) ^ 2 =
          -(z.1 i) / threeStepWeightEnergy lam w := by
      have hrec := sixNode_explicit_recovery_identity_of_positive hlam hw i
      change w i * P.eval (lam i) =
        threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
          K.eval (lam i) at hrec
      field_simp [hPne i, hH]
      linear_combination -(p.eval (lam i)) * hrec +
        P.eval (lam i) * hrecDir i
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hzsum]
    simp
  have hmass :
      ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        Q.eval (lam i) = 1 := by
    simpa [K, Q] using
      sixNode_explicit_fixedSheet_mass hlam hw hsum hfixed
  have hfactor : K * (Q * p + P * q) =
      Polynomial.C eta * K +
        Polynomial.C (threeStepWeightEnergy lam w) * k₁ := by
    apply Polynomial.funext
    intro t
    have ht := sixNode_explicit_factor_directional_identity
      (z := z.1) hlam hw heval t
    rw [hkzero, huzero, hHnext, hKnext] at ht
    simp only [Polynomial.eval_zero, zero_mul, zero_add] at ht
    dsimp [P, Q, K, p, q, k₁, eta]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    convert ht using 1 <;> ring
  have hkernel := sixNode_cleanFixedSheet_coordinateKernel hlam
    (sixNodeCanonicalCubic_isMonicOfDegree lam w)
    (sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam w))
    hcoprime
    (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive hlam hw)
    (sixNodeCubicDirectionalVariation_natDegree_le_two _ _ _)
    (sixNodeCubicDirectionalVariation_natDegree_le_two _ _ _)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    hH hfixed hmass hmassTangent hfactor
  have hpzero : p = 0 := hkernel.1
  apply Subtype.ext
  funext i
  have hi := hrecDir i
  rw [hpzero] at hi
  simpa using (mul_eq_zero.mp (by simpa using hi)).resolve_right (hPne i)

/-- Injectivity of the actual `(H,K,U)` coordinate differential on the
probability tangent at a positive clean coprime fixed sheet. -/
theorem sixNodeExplicitFactorCoordinateTangentFDeriv_injective_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    Function.Injective
      (sixNodeExplicitFactorCoordinateTangentFDeriv lam w) := by
  intro x y hxy
  have hsub : sixNodeExplicitFactorCoordinateTangentFDeriv lam w (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hzero :=
    sixNodeExplicitFactorCoordinateTangentFDeriv_ker_eq_zero_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime (x - y) hsub
  exact sub_eq_zero.mp hzero

/-- The resulting actual coordinate derivative as a linear equivalence. -/
noncomputable def sixNodeExplicitFactorCoordinateTangentLinearEquiv_of_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeProbabilityTangent ≃ₗ[ℝ] SixNodeFactorCoordinateSpace :=
  sixNodeExplicitFactorCoordinateTangentLinearEquiv lam w
    (sixNodeExplicitFactorCoordinateTangentFDeriv_injective_of_cleanFixedSheet
      hlam hw hsum hfixed hcoprime)

end

end ProofProject
