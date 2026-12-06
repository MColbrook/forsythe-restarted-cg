module

public import ProofProject.SpectralPositiveHopfElevationPoint
public import ProofProject.OneStepDegreeElevationFactorPartition

@[expose] public section


/-!
# Exact root factorization at the selected Hopf elevation

The Hopf selection and the scalar root continuation must use the same
positive inverse distance and displaced parameter. This file converts both
parametric far-root equations into elevated-polynomial equations and
then recovers the complete monic equality-sheet factorization from the
continued old roots and the two new roots.

-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 2000000

/-- The old equality roots followed by the new root next to `R` and the new
root next to `R+1`, all at the one common Hopf-selected point. -/
def SpectralPositiveHopfElevationPoint.allEqualityRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Fin (2 * r + 2) → ℝ :=
  Fin.snoc
    (Fin.snoc
      (spectralParametricEqualityRoot source
        (point.parameter, point.epsilon))
      (spectralParametricLeftNewRoot source
        (point.parameter, point.epsilon)))
    (spectralParametricRightNewRoot source
      (point.parameter, point.epsilon))

theorem SpectralPositiveHopfElevationPoint.left_new_root_sheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    oneStepParametricElevationSheetResidual
        (parameterizedPolynomialEval source.P)
        (parameterizedPolynomialEval source.Q) source.C0 1
        ((point.parameter, point.epsilon),
          spectralParametricLeftNewRoot source
            (point.parameter, point.epsilon)) = 0 := by
  have hfixed : oneStepLeftNewRootResidual r
      (source.P point.parameter) (source.Q point.parameter) source.C0 1
      (point.epsilon,
        spectralParametricLeftNewRootDisplacement source
          (point.parameter, point.epsilon)) = 0 := by
    simpa [oneStepLeftNewRootResidual,
      oneStepParametricLeftNewRootResidual,
      spectralParametricHomogenizedEvalP,
      spectralParametricHomogenizedEvalQ] using
        point.left_new_root_residual
  have hnormalized :=
    (oneStepLeftNewRootResidual_zero_iff_sheetResidual_zero
      source.restart_ge_two
      (source.P_monic_on point.parameter point.parameter_mem).natDegree_eq.le
      (source.Q_monic_on point.parameter point.parameter_mem).natDegree_eq.le
      source.C0 1 point.epsilon
      (spectralParametricLeftNewRootDisplacement source
        (point.parameter, point.epsilon))
      point.epsilon_pos.ne' (by linarith [point.epsilon_pos])).mp hfixed
  change oneStepNormalizedElevationSheetResidual
      (source.P point.parameter) (source.Q point.parameter) source.C0 1
      (point.epsilon, spectralParametricLeftNewRoot source
        (point.parameter, point.epsilon)) = 0
  simpa [spectralParametricLeftNewRoot] using hnormalized

theorem SpectralPositiveHopfElevationPoint.right_new_root_sheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    oneStepParametricElevationSheetResidual
        (parameterizedPolynomialEval source.P)
        (parameterizedPolynomialEval source.Q) source.C0 1
        ((point.parameter, point.epsilon),
          spectralParametricRightNewRoot source
            (point.parameter, point.epsilon)) = 0 := by
  have hfixed : oneStepRightNewRootResidual r
      (source.P point.parameter) (source.Q point.parameter) source.C0 1
      (point.epsilon,
        spectralParametricRightNewRootDisplacement source
          (point.parameter, point.epsilon)) = 0 := by
    simpa [oneStepRightNewRootResidual,
      oneStepParametricRightNewRootResidual,
      spectralParametricHomogenizedEvalP,
      spectralParametricHomogenizedEvalQ] using
        point.right_new_root_residual
  have hnormalized :=
    (oneStepRightNewRootResidual_zero_iff_sheetResidual_zero
      source.restart_ge_two
      (source.P_monic_on point.parameter point.parameter_mem).natDegree_eq.le
      (source.Q_monic_on point.parameter point.parameter_mem).natDegree_eq.le
      source.C0 1 point.epsilon
      (spectralParametricRightNewRootDisplacement source
        (point.parameter, point.epsilon))
      point.epsilon_pos.ne' (by linarith [point.epsilon_pos])).mp hfixed
  change oneStepNormalizedElevationSheetResidual
      (source.P point.parameter) (source.Q point.parameter) source.C0 1
      (point.epsilon, spectralParametricRightNewRoot source
        (point.parameter, point.epsilon)) = 0
  simpa [spectralParametricRightNewRoot] using hnormalized

theorem SpectralPositiveHopfElevationPoint.literal_left_new_root_sheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    (oneStepElevatedP point.epsilon⁻¹
        (source.P point.parameter)).eval
          (spectralParametricLeftNewRoot source
            (point.parameter, point.epsilon)) *
      (oneStepElevatedQ point.epsilon⁻¹
        (source.Q point.parameter)).eval
          (spectralParametricLeftNewRoot source
            (point.parameter, point.epsilon)) =
      oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  simpa using point.literal_sheet_of_normalized 1 _ point.left_new_root_sheet

theorem SpectralPositiveHopfElevationPoint.literal_right_new_root_sheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    (oneStepElevatedP point.epsilon⁻¹
        (source.P point.parameter)).eval
          (spectralParametricRightNewRoot source
            (point.parameter, point.epsilon)) *
      (oneStepElevatedQ point.epsilon⁻¹
        (source.Q point.parameter)).eval
          (spectralParametricRightNewRoot source
            (point.parameter, point.epsilon)) =
      oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  simpa using point.literal_sheet_of_normalized 1 _ point.right_new_root_sheet

theorem SpectralPositiveHopfElevationPoint.allEqualityRoot_injective
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Function.Injective point.allEqualityRoot := by
  unfold SpectralPositiveHopfElevationPoint.allEqualityRoot
  exact finSnocSnoc_injective_of_lt point.equality_root_injective
    point.old_root_lt_left_new_root point.left_new_root_lt_right_new_root

theorem SpectralPositiveHopfElevationPoint.allEqualityRoot_sheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (i) :
    (oneStepElevatedP point.epsilon⁻¹
        (source.P point.parameter)).eval (point.allEqualityRoot i) *
      (oneStepElevatedQ point.epsilon⁻¹
        (source.Q point.parameter)).eval (point.allEqualityRoot i) =
      oneStepElevatedC point.epsilon⁻¹ source.C0 := by
  induction i using Fin.lastCases with
  | last =>
      simpa [SpectralPositiveHopfElevationPoint.allEqualityRoot] using
        point.literal_right_new_root_sheet
  | cast i =>
      induction i using Fin.lastCases with
      | last =>
          simpa [SpectralPositiveHopfElevationPoint.allEqualityRoot] using
            point.literal_left_new_root_sheet
      | cast i =>
          simpa [SpectralPositiveHopfElevationPoint.allEqualityRoot] using
            point.literal_equality_sheet i

/-- Exact full equality-sheet factorization at the very same displaced
parameter and positive scale where the normalized critical and Hopf equations
hold. -/
theorem SpectralPositiveHopfElevationPoint.full_root_factorization
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    oneStepElevatedP point.epsilon⁻¹ (source.P point.parameter) *
          oneStepElevatedQ point.epsilon⁻¹ (source.Q point.parameter) -
        C (oneStepElevatedC point.epsilon⁻¹ source.C0) =
      ∏ i : Fin (2 * r + 2), (X - C (point.allEqualityRoot i)) := by
  let elevated :=
    oneStepElevatedP point.epsilon⁻¹ (source.P point.parameter) *
      oneStepElevatedQ point.epsilon⁻¹ (source.Q point.parameter) -
        C (oneStepElevatedC point.epsilon⁻¹ source.C0)
  have hdegree := oneStepElevatedMinusPolynomial_isMonicOfDegree
    (source.P_monic_on point.parameter point.parameter_mem)
    (source.Q_monic_on point.parameter point.parameter_mem)
    point.epsilon⁻¹ source.C0
  have hroot : ∀ i, elevated.eval (point.allEqualityRoot i) = 0 := by
    intro i
    have hi := point.allEqualityRoot_sheet i
    simpa [elevated, Polynomial.eval_sub, Polynomial.eval_mul] using
      sub_eq_zero.mpr hi
  exact monic_eq_finprod_X_sub_C_of_natDegree_eq elevated
    point.allEqualityRoot hdegree.monic hdegree.natDegree_eq
    point.allEqualityRoot_injective hroot

/-! ## The source-prescribed `Delta` / `H` allocation -/

/-- The continued bounded roots allocated to the successor core, followed by
the new root next to `R+1`. -/
def SpectralPositiveHopfElevationPoint.elevatedCoreRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Fin (r + 3) → ℝ :=
  Fin.snoc
    (spectralParametricCoreRoot source
      (point.parameter, point.epsilon))
    (spectralParametricRightNewRoot source
      (point.parameter, point.epsilon))

/-- The continued old `H` roots followed by the new root next to `R`. -/
def SpectralPositiveHopfElevationPoint.elevatedRemovedRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Fin ((r - 2) + 1) → ℝ :=
  let split : (r + 2) + (r - 2) = 2 * r := by
    have hr := source.restart_ge_four
    omega
  Fin.snoc
    (fun i : Fin (r - 2) ↦
      spectralParametricEqualityRoot source
        (point.parameter, point.epsilon)
        (Fin.cast split (Fin.natAdd (r + 2) i)))
    (spectralParametricLeftNewRoot source
      (point.parameter, point.epsilon))

def SpectralPositiveHopfElevationPoint.elevatedDelta
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) : ℝ[X] :=
  ∏ i : Fin (r + 3), (X - C (point.elevatedCoreRoot i))

def SpectralPositiveHopfElevationPoint.elevatedH
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) : ℝ[X] :=
  ∏ i : Fin ((r - 2) + 1), (X - C (point.elevatedRemovedRoot i))

theorem SpectralPositiveHopfElevationPoint.elevatedDelta_isMonicOfDegree
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    IsMonicOfDegree point.elevatedDelta (r + 3) := by
  unfold SpectralPositiveHopfElevationPoint.elevatedDelta
  exact isMonicOfDegree_finprod_X_sub_C _ _

theorem SpectralPositiveHopfElevationPoint.elevatedH_isMonicOfDegree
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    IsMonicOfDegree point.elevatedH (r - 1) := by
  unfold SpectralPositiveHopfElevationPoint.elevatedH
  convert isMonicOfDegree_finprod_X_sub_C ((r - 2) + 1)
    point.elevatedRemovedRoot using 1
  have hr := source.restart_ge_four
  omega

/-- Exact elevated-root factorization with the allocation, at the common selected
Hopf point. -/
theorem SpectralPositiveHopfElevationPoint.factorization
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    oneStepElevatedP point.epsilon⁻¹ (source.P point.parameter) *
          oneStepElevatedQ point.epsilon⁻¹ (source.Q point.parameter) -
        C (oneStepElevatedC point.epsilon⁻¹ source.C0) =
      point.elevatedDelta * point.elevatedH := by
  rw [point.full_root_factorization]
  unfold SpectralPositiveHopfElevationPoint.allEqualityRoot
    SpectralPositiveHopfElevationPoint.elevatedDelta
    SpectralPositiveHopfElevationPoint.elevatedH
    SpectralPositiveHopfElevationPoint.elevatedCoreRoot
    SpectralPositiveHopfElevationPoint.elevatedRemovedRoot
    spectralParametricCoreRoot
  let split : (r + 2) + (r - 2) = 2 * r := by
    have hr := source.restart_ge_four
    omega
  have hpartition := finprod_snoc_snoc_eq_split
    (M := ℝ[X]) split
    (fun i : Fin (2 * r) ↦ X - C
      (spectralParametricEqualityRoot source
        (point.parameter, point.epsilon) i))
    (X - C (spectralParametricLeftNewRoot source
      (point.parameter, point.epsilon)))
    (X - C (spectralParametricRightNewRoot source
      (point.parameter, point.epsilon)))
  have hcomp :
      (fun i : Fin (2 * r + 2) ↦ X - C
        (Fin.snoc
          (Fin.snoc
            (spectralParametricEqualityRoot source
              (point.parameter, point.epsilon))
            (spectralParametricLeftNewRoot source
              (point.parameter, point.epsilon)))
          (spectralParametricRightNewRoot source
            (point.parameter, point.epsilon)) i)) =
      Fin.snoc
        (Fin.snoc
          (fun i : Fin (2 * r) ↦ X - C
            (spectralParametricEqualityRoot source
              (point.parameter, point.epsilon) i))
          (X - C (spectralParametricLeftNewRoot source
            (point.parameter, point.epsilon))))
        (X - C (spectralParametricRightNewRoot source
          (point.parameter, point.epsilon))) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp
  rw [hcomp]
  have hcoreMap :
      (fun i : Fin ((r + 2) + 1) ↦
        X - C (Fin.snoc
          (fun j : Fin (r + 2) ↦
            spectralParametricEqualityRoot source
              (point.parameter, point.epsilon)
              (Fin.cast split (Fin.castAdd (r - 2) j)))
          (spectralParametricRightNewRoot source
            (point.parameter, point.epsilon)) i)) =
        Fin.snoc
          (fun j : Fin (r + 2) ↦
            X - C (spectralParametricEqualityRoot source
              (point.parameter, point.epsilon)
              (Fin.cast split (Fin.castAdd (r - 2) j))))
          (X - C (spectralParametricRightNewRoot source
            (point.parameter, point.epsilon))) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  have hhiddenMap :
      (fun i : Fin ((r - 2) + 1) ↦
        X - C (Fin.snoc
          (fun j : Fin (r - 2) ↦
            spectralParametricEqualityRoot source
              (point.parameter, point.epsilon)
              (Fin.cast split (Fin.natAdd (r + 2) j)))
          (spectralParametricLeftNewRoot source
            (point.parameter, point.epsilon)) i)) =
        Fin.snoc
          (fun j : Fin (r - 2) ↦
            X - C (spectralParametricEqualityRoot source
              (point.parameter, point.epsilon)
              (Fin.cast split (Fin.natAdd (r + 2) j))))
          (X - C (spectralParametricLeftNewRoot source
            (point.parameter, point.epsilon))) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [hcoreMap, hhiddenMap]
  simpa [split] using hpartition

/-! ## Exact scalar successor at the Hopf-selected point -/

private theorem SpectralPositiveHopfElevationPoint.oldCore_injective
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Function.Injective (spectralParametricCoreRoot source
      (point.parameter, point.epsilon)) := by
  intro i j hij
  unfold spectralParametricCoreRoot at hij
  have hindex := point.equality_root_injective hij
  apply Fin.ext
  have hval := congrArg Fin.val hindex
  simpa using hval

private theorem SpectralPositiveHopfElevationPoint.right_ne_oldCore
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) (j) :
    spectralParametricRightNewRoot source
        (point.parameter, point.epsilon) ≠
      spectralParametricCoreRoot source
        (point.parameter, point.epsilon) j := by
  have hsplit : (r + 2) + (r - 2) = 2 * r := by
    have hr := source.restart_ge_four
    omega
  have hlt := (point.old_root_lt_left_new_root
      (Fin.cast hsplit (Fin.castAdd (r - 2) j))).trans
    point.left_new_root_lt_right_new_root
  exact ne_of_gt (by
    simpa [spectralParametricCoreRoot] using hlt)

/-- The old-removed-plus-left list recast to the standard successor `H`
cardinality. -/
def SpectralPositiveHopfElevationPoint.successorRemovedRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Fin ((r + 1) - 2) → ℝ :=
  point.elevatedRemovedRoot ∘ Fin.cast (by
    have hr := source.restart_ge_four
    omega)

theorem SpectralPositiveHopfElevationPoint.elevatedCoreRoot_injective
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Function.Injective point.elevatedCoreRoot := by
  unfold SpectralPositiveHopfElevationPoint.elevatedCoreRoot
  apply Fin.snoc_injective_of_injective point.oldCore_injective
  rintro ⟨i, hi⟩
  exact point.right_ne_oldCore i hi.symm

theorem SpectralPositiveHopfElevationPoint.elevatedRemovedRoot_injective
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Function.Injective point.elevatedRemovedRoot := by
  unfold SpectralPositiveHopfElevationPoint.elevatedRemovedRoot
  apply Fin.snoc_injective_of_injective
  · intro i j hij
    have hindex := point.equality_root_injective hij
    apply Fin.ext
    have hval := congrArg Fin.val hindex
    simpa using hval
  · rintro ⟨i, hi⟩
    have hsplit : (r + 2) + (r - 2) = 2 * r := by
      have hr := source.restart_ge_four
      omega
    exact (ne_of_lt (point.old_root_lt_left_new_root
      (Fin.cast hsplit (Fin.natAdd (r + 2) i)))) hi

theorem SpectralPositiveHopfElevationPoint.successorRemovedRoot_injective
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Function.Injective point.successorRemovedRoot :=
  point.elevatedRemovedRoot_injective.comp (Fin.cast_injective _)

theorem SpectralPositiveHopfElevationPoint.core_removed_ne
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    ∀ i j, point.elevatedCoreRoot i ≠ point.elevatedRemovedRoot j := by
  intro i j
  induction i using Fin.lastCases with
  | last =>
      induction j using Fin.lastCases with
      | last =>
          simpa [SpectralPositiveHopfElevationPoint.elevatedCoreRoot,
            SpectralPositiveHopfElevationPoint.elevatedRemovedRoot]
            using ne_of_gt point.left_new_root_lt_right_new_root
      | cast j =>
          have hsplit : (r + 2) + (r - 2) = 2 * r := by
            have hr := source.restart_ge_four
            omega
          have hlt := (point.old_root_lt_left_new_root
              (Fin.cast hsplit (Fin.natAdd (r + 2) j))).trans
            point.left_new_root_lt_right_new_root
          simpa [SpectralPositiveHopfElevationPoint.elevatedCoreRoot,
            SpectralPositiveHopfElevationPoint.elevatedRemovedRoot]
            using ne_of_gt hlt
  | cast i =>
      induction j using Fin.lastCases with
      | last =>
          have hsplit : (r + 2) + (r - 2) = 2 * r := by
            have hr := source.restart_ge_four
            omega
          have hlt := point.old_root_lt_left_new_root
            (Fin.cast hsplit (Fin.castAdd (r - 2) i))
          simpa [SpectralPositiveHopfElevationPoint.elevatedCoreRoot,
            SpectralPositiveHopfElevationPoint.elevatedRemovedRoot,
            spectralParametricCoreRoot] using ne_of_lt hlt
      | cast j =>
          intro hij
          have hsplit : (r + 2) + (r - 2) = 2 * r := by
            have hr := source.restart_ge_four
            omega
          have hindex := point.equality_root_injective (by
            simpa [SpectralPositiveHopfElevationPoint.elevatedCoreRoot,
              SpectralPositiveHopfElevationPoint.elevatedRemovedRoot,
              spectralParametricCoreRoot] using hij)
          have hval := congrArg Fin.val hindex
          simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega

/-- The complete equality-root list in source order: successor core first,
then successor `H`. -/
def SpectralPositiveHopfElevationPoint.successorEqualityRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Fin (2 * (r + 1)) → ℝ :=
  Fin.append point.elevatedCoreRoot point.elevatedRemovedRoot ∘ Fin.cast (by
    have hr := source.restart_ge_four
    omega)

theorem SpectralPositiveHopfElevationPoint.successorEqualityRoot_injective
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Function.Injective point.successorEqualityRoot := by
  unfold SpectralPositiveHopfElevationPoint.successorEqualityRoot
  apply (Fin.append_injective_iff.mpr
    ⟨point.elevatedCoreRoot_injective,
      point.elevatedRemovedRoot_injective, point.core_removed_ne⟩).comp
  exact Fin.cast_injective _

/-- The monic scalar equality-factor configuration at the same
positive scale and displaced parameter as the Hopf point. -/
def SpectralPositiveHopfElevationPoint.scalarFactor
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    ScalarEqualityFactorConfiguration (r + 1) where
  P := oneStepElevatedP point.epsilon⁻¹ (source.P point.parameter)
  Q := oneStepElevatedQ point.epsilon⁻¹ (source.Q point.parameter)
  C0 := oneStepElevatedC point.epsilon⁻¹ source.C0
  root := point.successorEqualityRoot
  P_monic := oneStepElevatedP_isMonicOfDegree
    (source.P_monic_on point.parameter point.parameter_mem) point.epsilon⁻¹
  Q_monic := oneStepElevatedQ_isMonicOfDegree
    (source.Q_monic_on point.parameter point.parameter_mem) point.epsilon⁻¹
  C0_pos := by
    unfold oneStepElevatedC
    have hR : 0 < point.epsilon⁻¹ := inv_pos.mpr point.epsilon_pos
    exact mul_pos (mul_pos hR (by linarith)) source.C0_pos
  root_injective := point.successorEqualityRoot_injective
  factorization := by
    rw [point.factorization]
    unfold SpectralPositiveHopfElevationPoint.successorEqualityRoot
      SpectralPositiveHopfElevationPoint.elevatedDelta
      SpectralPositiveHopfElevationPoint.elevatedH
    let split : 2 * (r + 1) = (r + 3) + ((r - 2) + 1) := by
      have hr := source.restart_ge_four
      omega
    let joined := Fin.append point.elevatedCoreRoot point.elevatedRemovedRoot
    let factor : Fin ((r + 3) + ((r - 2) + 1)) → ℝ[X] :=
      fun i ↦ X - C (joined i)
    rw [show (∏ i : Fin (2 * (r + 1)),
          (X - C ((joined ∘ Fin.cast split) i))) =
        ∏ i : Fin ((r + 3) + ((r - 2) + 1)), factor i by
      exact Fin.prod_congr' factor split]
    symm
    simpa [factor, joined] using Fin.prod_univ_add
      (fun i : Fin ((r + 3) + ((r - 2) + 1)) ↦ factor i)

theorem SpectralPositiveHopfElevationPoint.scalarFactor_coreRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (i : Fin ((r + 1) + 2)) :
    point.scalarFactor.coreRoot source.restart_succ_ge_two i =
      point.elevatedCoreRoot i := by
  simp [ScalarEqualityFactorConfiguration.coreRoot,
    SpectralPositiveHopfElevationPoint.scalarFactor,
    SpectralPositiveHopfElevationPoint.successorEqualityRoot]

theorem SpectralPositiveHopfElevationPoint.scalarFactor_delta
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    point.scalarFactor.delta source.restart_succ_ge_two =
      point.elevatedDelta := by
  unfold ScalarEqualityFactorConfiguration.delta
    SpectralPositiveHopfElevationPoint.elevatedDelta
  apply Finset.prod_congr rfl
  intro i _hi
  change X - C (point.scalarFactor.coreRoot
    source.restart_succ_ge_two i) = X - C (point.elevatedCoreRoot i)
  rw [point.scalarFactor_coreRoot]

theorem SpectralPositiveHopfElevationPoint.scalarFactor_coreRoot_eq_literal
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    point.scalarFactor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source point.parameter
        point.epsilon := by
  funext i
  rw [point.scalarFactor_coreRoot i]
  rfl

theorem SpectralPositiveHopfElevationPoint.literalFullPhaseWeightP_pos
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (i : Fin (r + 3)) :
    0 < spectralParametricLiteralFullPhaseWeightP source
      point.parameter (point.critical (point.parameter, point.epsilon) 0)
      point.epsilon i := by
  induction i using Fin.lastCases with
  | cast i =>
      simp only [spectralParametricLiteralFullPhaseWeightP,
        adaptedSnocWeight, Fin.lastCases_castSucc]
      rw [← spectralParametricBoundedPhaseWeightP_eq_literal
        source point.parameter
          (point.critical (point.parameter, point.epsilon) 0) point.epsilon i
          point.epsilon_pos.ne' point.oldCore_injective
          point.right_ne_oldCore]
      exact point.bounded_phaseP_pos i
  | last =>
      simp only [spectralParametricLiteralFullPhaseWeightP,
        adaptedSnocWeight, Fin.lastCases_last]
      rw [spectralParametricFarPhaseWeightP_eq_pow_mul_scaled
        source point.parameter
          (point.critical (point.parameter, point.epsilon) 0) point.epsilon
          point.epsilon_pos.ne'
          (source.Q_monic_on point.parameter
            point.parameter_mem).natDegree_eq.le]
      exact mul_pos (pow_pos point.epsilon_pos _)
        point.scaled_far_phaseP_pos

theorem SpectralPositiveHopfElevationPoint.literalFullPhaseWeightQ_pos
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source)
    (i : Fin (r + 3)) :
    0 < spectralParametricLiteralFullPhaseWeightQ source
      point.parameter (point.critical (point.parameter, point.epsilon) 0)
      point.epsilon i := by
  induction i using Fin.lastCases with
  | cast i =>
      simp only [spectralParametricLiteralFullPhaseWeightQ,
        adaptedSnocWeight, Fin.lastCases_castSucc]
      rw [← spectralParametricBoundedPhaseWeightQ_eq_literal
        source point.parameter
          (point.critical (point.parameter, point.epsilon) 0) point.epsilon i
          point.epsilon_pos.ne' point.oldCore_injective
          point.right_ne_oldCore]
      exact point.bounded_phaseQ_pos i
  | last =>
      simp only [spectralParametricLiteralFullPhaseWeightQ,
        adaptedSnocWeight, Fin.lastCases_last]
      rw [spectralParametricFarPhaseWeightQ_eq_mul_scaled
        source point.parameter
          (point.critical (point.parameter, point.epsilon) 0) point.epsilon
          point.epsilon_pos.ne'
          (source.P_monic_on point.parameter
            point.parameter_mem).natDegree_eq.le]
      exact mul_pos point.epsilon_pos point.scaled_far_phaseQ_pos

theorem SpectralPositiveHopfElevationPoint.scalarFactor_phaseWeightP_eq_literal
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    point.scalarFactor.phaseWeightP source.restart_succ_ge_two
        (point.critical (point.parameter, point.epsilon) 0) =
      spectralParametricLiteralFullPhaseWeightP source
        point.parameter (point.critical (point.parameter, point.epsilon) 0)
        point.epsilon := by
  funext i
  rw [point.scalarFactor.phaseWeightP_eq_nodalWeight]
  rw [point.scalarFactor_coreRoot_eq_literal]
  induction i using Fin.lastCases with
  | cast i =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightP, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_castSucc, Fin.lastCases_castSucc]
      unfold spectralParametricLiteralBoundedPhaseWeightP
        SpectralPositiveHopfElevationPoint.scalarFactor
        oneStepElevatedQ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
  | last =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightP, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_last, Fin.lastCases_last]
      rw [lagrange_nodalWeight_fin_snoc_last_eq_prod]
      unfold spectralParametricFarPhaseWeightP
        SpectralPositiveHopfElevationPoint.scalarFactor
        oneStepElevatedQ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring

theorem SpectralPositiveHopfElevationPoint.scalarFactor_phaseWeightQ_eq_literal
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    point.scalarFactor.phaseWeightQ source.restart_succ_ge_two
        (point.critical (point.parameter, point.epsilon) 0) =
      spectralParametricLiteralFullPhaseWeightQ source
        point.parameter (point.critical (point.parameter, point.epsilon) 0)
        point.epsilon := by
  funext i
  rw [point.scalarFactor.phaseWeightQ_eq_nodalWeight]
  rw [point.scalarFactor_coreRoot_eq_literal]
  induction i using Fin.lastCases with
  | cast i =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightQ, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_castSucc, Fin.lastCases_castSucc]
      unfold spectralParametricLiteralBoundedPhaseWeightQ
        SpectralPositiveHopfElevationPoint.scalarFactor
        oneStepElevatedP
      simp only [Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
  | last =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightQ, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_last, Fin.lastCases_last]
      rw [lagrange_nodalWeight_fin_snoc_last_eq_prod]
      unfold spectralParametricFarPhaseWeightQ
        SpectralPositiveHopfElevationPoint.scalarFactor
        oneStepElevatedP
      simp only [Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring

/-- A positive scalar successor at exactly the displaced parameter
and positive inverse distance selected by the Hopf construction. -/
def SpectralPositiveHopfElevationPoint.positiveScalarPhase
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    PositiveScalarPhaseConfiguration (r + 1) where
  factor := point.scalarFactor
  degree_ge_two := source.restart_succ_ge_two
  recovery := point.critical (point.parameter, point.epsilon) 0
  phaseP_pos := by
    intro i
    rw [point.scalarFactor_phaseWeightP_eq_literal]
    exact point.literalFullPhaseWeightP_pos i
  phaseQ_pos := by
    intro i
    rw [point.scalarFactor_phaseWeightQ_eq_literal]
    exact point.literalFullPhaseWeightQ_pos i

end

end ProofProject
