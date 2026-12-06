module

public import ProofProject.SixNodeWeightRootIncrementShear

@[expose] public section


/-!
# Moving-root increments of the exact weight return
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Exact lower-root current-to-return derivative in an arbitrary weight
direction at a positive fixed-sheet state. -/
theorem fderiv_sixNodeWeightLowerRootIncrement_apply_exact
    {lam w z : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    (fderiv ℝ
      (fun v : Fin 6 → ℝ ↦
        sixNodeLowerRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam
              (threeStepWeightReturn lam v)) -
          sixNodeLowerRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) w) z =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho *
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval rho) /
        (sigma - rho)) := by
  let line := sixNodeAffineWeightLine w z
  let KF : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let KR : (Fin 6 → ℝ) → Polynomial ℝ :=
    fun v ↦ KF (threeStepWeightReturn lam v)
  let cF : ℝ → (Fin 2 → ℝ) :=
    fun s j ↦ (KF (line s)).coeff (j : ℕ)
  let cR : ℝ → (Fin 2 → ℝ) :=
    fun s j ↦ (KR (line s)).coeff (j : ℕ)
  let dcF : Fin 2 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (KF v).coeff (j : ℕ)) w) z
  let dcR : Fin 2 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (KR v).coeff (j : ℕ)) w) z
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hwNext : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hHNextPos :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hwNext
  have hreturn : threeStepWeightReturn lam w = w :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hreturnDiff : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw) hHpos.ne'
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hwNext)
      hHNextPos.ne').differentiableAt (by simp)
  have hKFDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ)) w := by
    exact (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hw j).differentiableAt (by simp)
  have hKRDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (KR v).coeff (j : ℕ)) w := by
    change DifferentiableAt ℝ
      ((fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ)) ∘
        threeStepWeightReturn lam) w
    have houter : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ))
        (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact hKFDiff j
    exact houter.comp w hreturnDiff
  have hcF : HasDerivAt cF dcF 0 := by
    rw [hasDerivAt_pi]
    intro j
    exact ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (hKFDiff j)
  have hcR : HasDerivAt cR dcR 0 := by
    rw [hasDerivAt_pi]
    intro j
    exact ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (hKRDiff j)
  have hcF0 : cF 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    ext j
    simp [cF, KF, line, sixNodeAffineWeightLine,
      sixNodeExplicitRecoveredQuadraticCoefficients]
  have hcR0 : cR 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    ext j
    simp [cR, KR, KF, line, hreturn,
      sixNodeExplicitRecoveredQuadraticCoefficients]
  have hk0F : cF 0 0 = rho * sigma := by
    rw [hcF0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1F : cF 0 1 = -(rho + sigma) := by
    rw [hcF0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hk0R : cR 0 0 = rho * sigma := by
    rw [hcR0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1R : cR 0 1 = -(rho + sigma) := by
    rw [hcR0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hrootF := ProofProject.HasDerivAt.sixNodeLowerRootOfCoefficients
    hcF hk0F hk1F hrs
  have hrootR := ProofProject.HasDerivAt.sixNodeLowerRootOfCoefficients
    hcR hk0R hk1R hrs
  have hKrho : (sixNodeExplicitRecoveredQuadratic lam w).eval rho = 0 := by
    rw [hK]
    simp
  have hshear := sixNode_quadraticVariation_tangentTwoStep_shear
    (lam := lam) (w := w) (z := z) hlam hw hfixed
  have hshearEval := congrArg (fun P : Polynomial ℝ ↦ P.eval rho) hshear
  rw [Polynomial.eval_sub, Polynomial.eval_mul,
    sixNodeFactorRemainder_eval_of_root hKrho,
    Polynomial.eval_mul] at hshearEval
  have hjet :
      (dcR 1 * rho + dcR 0) - (dcF 1 * rho + dcF 0) =
        (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho *
            (sixNodeAffinePolynomialDirectionalVariation
              (sixNodeExplicitFactorNormal lam) w z).eval rho := by
    simpa [dcR, dcF, KR, KF, mul_assoc,
      sixNodeMonicQuadraticDirectionalVariation] using hshearEval
  have hlineExact : HasDerivAt
      (fun s ↦ sixNodeLowerRootOfCoefficients (cR s) -
        sixNodeLowerRootOfCoefficients (cF s))
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho *
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval rho) /
        (sigma - rho)) 0 := by
    have hsub : HasDerivAt
        (fun s : ℝ ↦ sixNodeLowerRootOfCoefficients (cR s) -
          sixNodeLowerRootOfCoefficients (cF s))
        ((dcR 1 * rho + dcR 0) / (sigma - rho) -
          (dcF 1 * rho + dcF 0) / (sigma - rho)) 0 :=
      hrootR.sub hrootF
    have hderiv :
        (dcR 1 * rho + dcR 0) / (sigma - rho) -
            (dcF 1 * rho + dcF 0) / (sigma - rho) =
          ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
              (sixNodeNodalPolynomial lam).eval rho *
              (sixNodeAffinePolynomialDirectionalVariation
                (sixNodeExplicitFactorNormal lam) w z).eval rho) /
            (sigma - rho) := by
      rw [← sub_div, hjet]
    rw [hderiv] at hsub
    exact hsub
  let rootF : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
  let rootR : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v))
  have hcoeffF : DifferentiableAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [differentiableAt_pi]
    exact hKFDiff
  have hcoeffR : DifferentiableAt ℝ
      (fun v ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v)) w := by
    rw [differentiableAt_pi]
    exact hKRDiff
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ≠ 0 := by
    have hb0 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 0 =
        rho * sigma := by
      change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
      rw [hK]
      exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    have hb1 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 =
        -(rho + sigma) := by
      change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
      rw [hK]
      exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    have heq : sixNodeQuadraticDiscriminant
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
          (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hb0, hb1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hrootOuter : DifferentiableAt ℝ
      sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) :=
    (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).differentiableAt
      (by simp)
  have hrootFDiff : DifferentiableAt ℝ rootF w := by
    exact hrootOuter.comp w hcoeffF
  have hrootRDiff : DifferentiableAt ℝ rootR w := by
    have houter : DifferentiableAt ℝ
        sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) := by
      rw [hreturn]
      exact hrootOuter
    exact houter.comp w hcoeffR
  let delta : (Fin 6 → ℝ) → ℝ := fun v ↦ rootR v - rootF v
  have hdeltaDiff : DifferentiableAt ℝ delta w :=
    hrootRDiff.sub hrootFDiff
  have hlineActual : HasDerivAt (fun s ↦ delta (line s))
      ((fderiv ℝ delta w) z) 0 :=
    ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      hdeltaDiff
  have heqLine : (fun s ↦ delta (line s)) =
      (fun s ↦ sixNodeLowerRootOfCoefficients (cR s) -
        sixNodeLowerRootOfCoefficients (cF s)) := by
    rfl
  have hexact : (fderiv ℝ delta w) z =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho *
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval rho) /
        (sigma - rho) := by
    apply hlineActual.unique
    rw [heqLine]
    exact hlineExact
  exact hexact

/-- Exact upper-root current-to-return derivative in an arbitrary weight
direction at a positive fixed-sheet state. -/
theorem fderiv_sixNodeWeightUpperRootIncrement_apply_exact
    {lam w z : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    (fderiv ℝ
      (fun v : Fin 6 → ℝ ↦
        sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam
              (threeStepWeightReturn lam v)) -
          sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) w) z =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma *
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval sigma) /
        (rho - sigma)) := by
  let line := sixNodeAffineWeightLine w z
  let KF : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let KR : (Fin 6 → ℝ) → Polynomial ℝ :=
    fun v ↦ KF (threeStepWeightReturn lam v)
  let cF : ℝ → (Fin 2 → ℝ) :=
    fun s j ↦ (KF (line s)).coeff (j : ℕ)
  let cR : ℝ → (Fin 2 → ℝ) :=
    fun s j ↦ (KR (line s)).coeff (j : ℕ)
  let dcF : Fin 2 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (KF v).coeff (j : ℕ)) w) z
  let dcR : Fin 2 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (KR v).coeff (j : ℕ)) w) z
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hwNext : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hHNextPos :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hwNext
  have hreturn : threeStepWeightReturn lam w = w :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hreturnDiff : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw) hHpos.ne'
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hwNext)
      hHNextPos.ne').differentiableAt (by simp)
  have hKFDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ)) w := by
    exact (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hw j).differentiableAt (by simp)
  have hKRDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (KR v).coeff (j : ℕ)) w := by
    change DifferentiableAt ℝ
      ((fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ)) ∘
        threeStepWeightReturn lam) w
    have houter : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ))
        (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact hKFDiff j
    exact houter.comp w hreturnDiff
  have hcF : HasDerivAt cF dcF 0 := by
    rw [hasDerivAt_pi]
    intro j
    exact ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (hKFDiff j)
  have hcR : HasDerivAt cR dcR 0 := by
    rw [hasDerivAt_pi]
    intro j
    exact ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (hKRDiff j)
  have hcF0 : cF 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    ext j
    simp [cF, KF, line, sixNodeAffineWeightLine,
      sixNodeExplicitRecoveredQuadraticCoefficients]
  have hcR0 : cR 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    ext j
    simp [cR, KR, KF, line, hreturn,
      sixNodeExplicitRecoveredQuadraticCoefficients]
  have hk0F : cF 0 0 = rho * sigma := by
    rw [hcF0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1F : cF 0 1 = -(rho + sigma) := by
    rw [hcF0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hk0R : cR 0 0 = rho * sigma := by
    rw [hcR0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1R : cR 0 1 = -(rho + sigma) := by
    rw [hcR0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hrootF := ProofProject.HasDerivAt.sixNodeUpperRootOfCoefficients
    hcF hk0F hk1F hrs
  have hrootR := ProofProject.HasDerivAt.sixNodeUpperRootOfCoefficients
    hcR hk0R hk1R hrs
  have hKsigma : (sixNodeExplicitRecoveredQuadratic lam w).eval sigma = 0 := by
    rw [hK]
    simp
  have hshear := sixNode_quadraticVariation_tangentTwoStep_shear
    (lam := lam) (w := w) (z := z) hlam hw hfixed
  have hshearEval := congrArg (fun P : Polynomial ℝ ↦ P.eval sigma) hshear
  rw [Polynomial.eval_sub, Polynomial.eval_mul,
    sixNodeFactorRemainder_eval_of_root hKsigma,
    Polynomial.eval_mul] at hshearEval
  have hjet :
      (dcR 1 * sigma + dcR 0) - (dcF 1 * sigma + dcF 0) =
        (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma *
            (sixNodeAffinePolynomialDirectionalVariation
              (sixNodeExplicitFactorNormal lam) w z).eval sigma := by
    simpa [dcR, dcF, KR, KF, mul_assoc,
      sixNodeMonicQuadraticDirectionalVariation] using hshearEval
  have hlineExact : HasDerivAt
      (fun s ↦ sixNodeUpperRootOfCoefficients (cR s) -
        sixNodeUpperRootOfCoefficients (cF s))
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma *
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval sigma) /
        (rho - sigma)) 0 := by
    have hsub : HasDerivAt
        (fun s : ℝ ↦ sixNodeUpperRootOfCoefficients (cR s) -
          sixNodeUpperRootOfCoefficients (cF s))
        ((dcR 1 * sigma + dcR 0) / (rho - sigma) -
          (dcF 1 * sigma + dcF 0) / (rho - sigma)) 0 :=
      hrootR.sub hrootF
    have hderiv :
        (dcR 1 * sigma + dcR 0) / (rho - sigma) -
            (dcF 1 * sigma + dcF 0) / (rho - sigma) =
          ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
              (sixNodeNodalPolynomial lam).eval sigma *
              (sixNodeAffinePolynomialDirectionalVariation
                (sixNodeExplicitFactorNormal lam) w z).eval sigma) /
            (rho - sigma) := by
      rw [← sub_div, hjet]
    rw [hderiv] at hsub
    exact hsub
  let rootF : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
  let rootR : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v))
  have hcoeffF : DifferentiableAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [differentiableAt_pi]
    exact hKFDiff
  have hcoeffR : DifferentiableAt ℝ
      (fun v ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v)) w := by
    rw [differentiableAt_pi]
    exact hKRDiff
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ≠ 0 := by
    have hb0 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 0 =
        rho * sigma := by
      change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
      rw [hK]
      exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    have hb1 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 =
        -(rho + sigma) := by
      change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
      rw [hK]
      exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    have heq : sixNodeQuadraticDiscriminant
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
          (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hb0, hb1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hrootOuter : DifferentiableAt ℝ
      sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) :=
    (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).differentiableAt
      (by simp)
  have hrootFDiff : DifferentiableAt ℝ rootF w := by
    exact hrootOuter.comp w hcoeffF
  have hrootRDiff : DifferentiableAt ℝ rootR w := by
    have houter : DifferentiableAt ℝ
        sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) := by
      rw [hreturn]
      exact hrootOuter
    exact houter.comp w hcoeffR
  let delta : (Fin 6 → ℝ) → ℝ := fun v ↦ rootR v - rootF v
  have hdeltaDiff : DifferentiableAt ℝ delta w :=
    hrootRDiff.sub hrootFDiff
  have hlineActual : HasDerivAt (fun s ↦ delta (line s))
      ((fderiv ℝ delta w) z) 0 :=
    ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      hdeltaDiff
  have heqLine : (fun s ↦ delta (line s)) =
      (fun s ↦ sixNodeUpperRootOfCoefficients (cR s) -
        sixNodeUpperRootOfCoefficients (cF s)) := by
    rfl
  have hexact : (fderiv ℝ delta w) z =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma *
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval sigma) /
        (rho - sigma) := by
    apply hlineActual.unique
    rw [heqLine]
    exact hlineExact
  exact hexact

end

end ProofProject
