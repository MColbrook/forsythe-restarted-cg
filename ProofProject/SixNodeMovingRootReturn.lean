module

public import ProofProject.SixNodeQuadraticRoots
public import ProofProject.SixNodeRootValueBarrier

@[expose] public section


/-!
# The actual normal return evaluated at the moved roots

The Taylor barriers in `SixNodeRootValueTaylorBarrier` initially evaluate
the returned affine normal at the two roots of the base quadratic. The
source evaluates it at the roots of the returned quadratic. Since an
affine polynomial has an exact first-order evaluation formula, the
difference is one explicit product: returned slope times root displacement.
This module gives that identity before any estimate or sign argument.
-/

namespace ProofProject

noncomputable section

/-- Root-value coefficient reconstruction, followed by evaluation at the
lower interpolation node, is the first root value. -/
@[simp]
theorem sixNodeAffineCoefficientEval_rootValues_lower
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    sixNodeAffineCoefficientEval rho
        (sixNodeRootValuesToAffineCoefficients rho sigma z) = z 0 := by
  rw [sixNodeAffineCoefficientEval_apply]
  simp_rw [sixNodeRootValuesToAffineCoefficients_apply]
  norm_num
  rw [← affinePolynomial_eval_eq_coefficients
    (sixNodeAffineFromRootValues_natDegree_le_one rho sigma z)]
  exact sixNodeAffineFromRootValues_eval_rho hne z

/-- The corresponding upper-root evaluation is the second root value. -/
@[simp]
theorem sixNodeAffineCoefficientEval_rootValues_upper
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    sixNodeAffineCoefficientEval sigma
        (sixNodeRootValuesToAffineCoefficients rho sigma z) = z 1 := by
  rw [sixNodeAffineCoefficientEval_apply]
  simp_rw [sixNodeRootValuesToAffineCoefficients_apply]
  norm_num
  rw [← affinePolynomial_eval_eq_coefficients
    (sixNodeAffineFromRootValues_natDegree_le_one rho sigma z)]
  exact sixNodeAffineFromRootValues_eval_sigma hne z

/-- Exact affine change-of-evaluation identity in coefficient form. -/
theorem sixNodeAffineCoefficientEval_change
    (u : Fin 2 → ℝ) (x y : ℝ) :
    sixNodeAffineCoefficientEval y u =
      sixNodeAffineCoefficientEval x u + u 1 * (y - x) := by
  simp [sixNodeAffineCoefficientEval_apply]
  ring

/-- On a fixed sheet, the normal component of the root-value fibre is
exactly the reconstructed affine coefficient vector. -/
theorem sixNodeRootValueNormalFibre_normal
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) :
    (sixNodeRootValueNormalFibre lam w rho sigma z).2.2 =
      sixNodeRootValuesToAffineCoefficients rho sigma z := by
  have hnormal : sixNodeExplicitFactorNormal lam w = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed).2.2
  have hbase :
      (sixNodeExplicitFactorCoordinates lam w).2.2 = 0 := by
    funext j
    simp [sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hnormal]
  unfold sixNodeRootValueNormalFibre
  rw [sixNodeRootValueCoordinateDirection_apply]
  change (sixNodeExplicitFactorCoordinates lam w).2.2 +
      (fun j : Fin 2 ↦
        (sixNodeAffineFromRootValues rho sigma z).coeff (j : ℕ)) = _
  rw [hbase, zero_add]
  funext j
  exact (sixNodeRootValuesToAffineCoefficients_apply rho sigma z j).symm

/-- The returned free coefficients of the recovered monic quadratic on the
fixed `(H,K)` normal fibre. -/
noncomputable def sixNodeActualReturnedQuadraticCoefficients
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (sixNodeActualFactorCoordinateReturn
    hlam hw hsum hfixed hcoprime
      (sixNodeRootValueNormalFibre lam w rho sigma z)).2.1

/-- The returned affine-normal coefficients on the same fibre. -/
noncomputable def sixNodeActualReturnedNormalCoefficients
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (sixNodeActualFactorCoordinateReturn
    hlam hw hsum hfixed hcoprime
      (sixNodeRootValueNormalFibre lam w rho sigma z)).2.2

@[simp]
theorem sixNodeActualReturnedQuadraticCoefficients_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma 0 =
      sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
  unfold sixNodeActualReturnedQuadraticCoefficients
  rw [sixNodeRootValueNormalFibre_zero,
    sixNodeActualFactorCoordinateReturn_base]
  rfl

@[simp]
theorem sixNodeActualReturnedNormalCoefficients_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeActualReturnedNormalCoefficients
        hlam hw hsum hfixed hcoprime rho sigma 0 = 0 := by
  unfold sixNodeActualReturnedNormalCoefficients
  rw [sixNodeRootValueNormalFibre_zero,
    sixNodeActualFactorCoordinateReturn_base]
  have hnormal : sixNodeExplicitFactorNormal lam w = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed).2.2
  funext j
  simp [sixNodeExplicitFactorCoordinates,
    sixNodeExplicitFactorNormalCoefficients, hnormal]

/-- Lower root of the returned recovered quadratic. -/
noncomputable def sixNodeActualReturnedLowerRoot
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma z)

/-- Upper root of the returned recovered quadratic. -/
noncomputable def sixNodeActualReturnedUpperRoot
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma z)

@[simp]
theorem sixNodeActualReturnedLowerRoot_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma 0 = rho := by
  unfold sixNodeActualReturnedLowerRoot
  rw [sixNodeActualReturnedQuadraticCoefficients_zero]
  apply sixNodeLowerRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  · exact hrs

@[simp]
theorem sixNodeActualReturnedUpperRoot_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma 0 = sigma := by
  unfold sixNodeActualReturnedUpperRoot
  rw [sixNodeActualReturnedQuadraticCoefficients_zero]
  apply sixNodeUpperRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  · change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  · exact hrs

/-- The source's lower moving-root normal return. -/
noncomputable def sixNodeActualMovingLowerRootNormalReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  sixNodeAffineCoefficientEval
    (sixNodeActualReturnedLowerRoot
      hlam hw hsum hfixed hcoprime rho sigma z)
    (sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma z)

/-- The source's upper moving-root normal return. -/
noncomputable def sixNodeActualMovingUpperRootNormalReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  sixNodeAffineCoefficientEval
    (sixNodeActualReturnedUpperRoot
      hlam hw hsum hfixed hcoprime rho sigma z)
    (sixNodeActualReturnedNormalCoefficients
      hlam hw hsum hfixed hcoprime rho sigma z)

@[simp]
theorem sixNodeActualMovingLowerRootNormalReturn_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeActualMovingLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma 0 = 0 := by
  unfold sixNodeActualMovingLowerRootNormalReturn
  rw [sixNodeActualReturnedNormalCoefficients_zero]
  simp [sixNodeAffineCoefficientEval_apply]

@[simp]
theorem sixNodeActualMovingUpperRootNormalReturn_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeActualMovingUpperRootNormalReturn
      hlam hw hsum hfixed hcoprime rho sigma 0 = 0 := by
  unfold sixNodeActualMovingUpperRootNormalReturn
  rw [sixNodeActualReturnedNormalCoefficients_zero]
  simp [sixNodeAffineCoefficientEval_apply]

/-- The old-root lower return is exactly evaluation of the full returned
normal coefficient vector at the old lower root. -/
theorem sixNodeActualLowerRootNormalReturn_eq_returned_eval
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    sixNodeActualLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma z =
      sixNodeAffineCoefficientEval rho
        (sixNodeActualReturnedNormalCoefficients
          hlam hw hsum hfixed hcoprime rho sigma z) := by
  unfold sixNodeActualLowerRootNormalReturn
  unfold sixNodeActualReturnedNormalCoefficients
  unfold sixNodeActualFactorNormalIncrement
  rw [map_sub]
  rw [sixNodeRootValueNormalFibre_normal hlam hw hfixed]
  rw [sixNodeAffineCoefficientEval_rootValues_lower hne]
  ring

/-- The analogous exact identity at the old upper root. -/
theorem sixNodeActualUpperRootNormalReturn_eq_returned_eval
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    sixNodeActualUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma z =
      sixNodeAffineCoefficientEval sigma
        (sixNodeActualReturnedNormalCoefficients
          hlam hw hsum hfixed hcoprime rho sigma z) := by
  unfold sixNodeActualUpperRootNormalReturn
  unfold sixNodeActualReturnedNormalCoefficients
  unfold sixNodeActualFactorNormalIncrement
  rw [map_sub]
  rw [sixNodeRootValueNormalFibre_normal hlam hw hfixed]
  rw [sixNodeAffineCoefficientEval_rootValues_upper hne]
  ring

/-- Exact lower moving-root correction. -/
theorem sixNodeActualMovingLowerRootNormalReturn_eq
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    sixNodeActualMovingLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma z =
      sixNodeActualLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma z +
        (sixNodeActualReturnedNormalCoefficients
          hlam hw hsum hfixed hcoprime rho sigma z) 1 *
          (sixNodeActualReturnedLowerRoot
              hlam hw hsum hfixed hcoprime rho sigma z - rho) := by
  unfold sixNodeActualMovingLowerRootNormalReturn
  rw [sixNodeAffineCoefficientEval_change]
  rw [← sixNodeActualLowerRootNormalReturn_eq_returned_eval
    hlam hw hsum hfixed hcoprime hne z]

/-- Exact upper moving-root correction. -/
theorem sixNodeActualMovingUpperRootNormalReturn_eq
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ} (hne : rho ≠ sigma) (z : Fin 2 → ℝ) :
    sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma z =
      sixNodeActualUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma z +
        (sixNodeActualReturnedNormalCoefficients
          hlam hw hsum hfixed hcoprime rho sigma z) 1 *
          (sixNodeActualReturnedUpperRoot
              hlam hw hsum hfixed hcoprime rho sigma z - sigma) := by
  unfold sixNodeActualMovingUpperRootNormalReturn
  rw [sixNodeAffineCoefficientEval_change]
  rw [← sixNodeActualUpperRootNormalReturn_eq_returned_eval
    hlam hw hsum hfixed hcoprime hne z]

/-! ## Smoothness of the moved-root return on a separated clean chart -/

theorem contDiffAt_sixNodeRootValueNormalFibre
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤ (sixNodeRootValueNormalFibre lam w rho sigma) 0 := by
  have hconst : ContDiffAt ℝ ⊤
      (fun _ : Fin 2 → ℝ ↦ sixNodeExplicitFactorCoordinates lam w) 0 :=
    contDiffAt_const
  have hlinear : ContDiffAt ℝ ⊤
      (sixNodeRootValueCoordinateDirection rho sigma) 0 :=
    (sixNodeRootValueCoordinateDirection rho sigma).contDiff.contDiffAt
  exact hconst.add hlinear

theorem contDiffAt_sixNodeActualReturnedQuadraticCoefficients
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  have hreturn := contDiffAt_sixNodeActualFactorCoordinateReturn
    hlam hw hsum hfixed hcoprime
  have houter : ContDiffAt ℝ ⊤
      (sixNodeActualFactorCoordinateReturn
        hlam hw hsum hfixed hcoprime)
      (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
    simpa using hreturn
  have hcomp := houter.comp 0
    (contDiffAt_sixNodeRootValueNormalFibre lam w rho sigma)
  exact hcomp.snd.fst

theorem contDiffAt_sixNodeActualReturnedNormalCoefficients
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualReturnedNormalCoefficients
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  have hreturn := contDiffAt_sixNodeActualFactorCoordinateReturn
    hlam hw hsum hfixed hcoprime
  have houter : ContDiffAt ℝ ⊤
      (sixNodeActualFactorCoordinateReturn
        hlam hw hsum hfixed hcoprime)
      (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
    simpa using hreturn
  have hcomp := houter.comp 0
    (contDiffAt_sixNodeRootValueNormalFibre lam w rho sigma)
  exact hcomp.snd.snd

theorem contDiffAt_sixNodeActualReturnedLowerRoot
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
      (sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  let Kc := sixNodeActualReturnedQuadraticCoefficients
    hlam hw hsum hfixed hcoprime rho sigma
  have hKc := contDiffAt_sixNodeActualReturnedQuadraticCoefficients
    hlam hw hsum hfixed hcoprime rho sigma
  have hk0 : Kc 0 0 = rho * sigma := by
    rw [show Kc 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w by
      exact sixNodeActualReturnedQuadraticCoefficients_zero
        hlam hw hsum hfixed hcoprime rho sigma]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : Kc 0 1 = -(rho + sigma) := by
    rw [show Kc 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w by
      exact sixNodeActualReturnedQuadraticCoefficients_zero
        hlam hw hsum hfixed hcoprime rho sigma]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant (Kc 0) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (Kc 0) =
        (sigma - rho) ^ 2 := by
      simp [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  exact (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).comp 0 hKc

theorem contDiffAt_sixNodeActualReturnedUpperRoot
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
      (sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  let Kc := sixNodeActualReturnedQuadraticCoefficients
    hlam hw hsum hfixed hcoprime rho sigma
  have hKc := contDiffAt_sixNodeActualReturnedQuadraticCoefficients
    hlam hw hsum hfixed hcoprime rho sigma
  have hk0 : Kc 0 0 = rho * sigma := by
    rw [show Kc 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w by
      exact sixNodeActualReturnedQuadraticCoefficients_zero
        hlam hw hsum hfixed hcoprime rho sigma]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : Kc 0 1 = -(rho + sigma) := by
    rw [show Kc 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w by
      exact sixNodeActualReturnedQuadraticCoefficients_zero
        hlam hw hsum hfixed hcoprime rho sigma]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant (Kc 0) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (Kc 0) =
        (sigma - rho) ^ 2 := by
      simp [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  exact (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).comp 0 hKc

theorem contDiffAt_sixNodeActualMovingLowerRootNormalReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
      (sixNodeActualMovingLowerRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  let U := sixNodeActualReturnedNormalCoefficients
    hlam hw hsum hfixed hcoprime rho sigma
  let r := sixNodeActualReturnedLowerRoot
    hlam hw hsum hfixed hcoprime rho sigma
  have hU := contDiffAt_sixNodeActualReturnedNormalCoefficients
    hlam hw hsum hfixed hcoprime rho sigma
  have hr := contDiffAt_sixNodeActualReturnedLowerRoot
    hlam hw hsum hfixed hcoprime hK hrs
  have hU0 := (contDiffAt_apply ℝ (fun _ ↦ ℝ) 0 (U 0)).comp 0 hU
  have hU1 := (contDiffAt_apply ℝ (fun _ ↦ ℝ) 1 (U 0)).comp 0 hU
  unfold sixNodeActualMovingLowerRootNormalReturn
  simp only [sixNodeAffineCoefficientEval_apply]
  exact hU1.mul hr |>.add hU0

theorem contDiffAt_sixNodeActualMovingUpperRootNormalReturn
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
      (sixNodeActualMovingUpperRootNormalReturn
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  let U := sixNodeActualReturnedNormalCoefficients
    hlam hw hsum hfixed hcoprime rho sigma
  let r := sixNodeActualReturnedUpperRoot
    hlam hw hsum hfixed hcoprime rho sigma
  have hU := contDiffAt_sixNodeActualReturnedNormalCoefficients
    hlam hw hsum hfixed hcoprime rho sigma
  have hr := contDiffAt_sixNodeActualReturnedUpperRoot
    hlam hw hsum hfixed hcoprime hK hrs
  have hU0 := (contDiffAt_apply ℝ (fun _ ↦ ℝ) 0 (U 0)).comp 0 hU
  have hU1 := (contDiffAt_apply ℝ (fun _ ↦ ℝ) 1 (U 0)).comp 0 hU
  unfold sixNodeActualMovingUpperRootNormalReturn
  simp only [sixNodeAffineCoefficientEval_apply]
  exact hU1.mul hr |>.add hU0

end

end ProofProject
