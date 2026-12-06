module

public import ProofProject.OneStepScalarFactorConfiguration
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section


/-!
# Positivity in the one-step scalar phase elevation

This file proves the fixed-parameter positivity part of degree elevation for the
partition-preserving scalar successor. The bounded core weights are written
after cancelling the common distant linear factor; they converge to the old
strictly positive weights. The new right-core weight is positive directly
from its position beyond the continued core nodes and the two monic phase
polynomials.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

/-- Appending one node divides every old nodal weight by the new gap. -/
theorem lagrange_nodalWeight_fin_snoc_castSucc
    {n : ℕ} (v : Fin n → ℝ) (x : ℝ)
    (hv : Function.Injective v) (hx : ∀ i, x ≠ v i) (i : Fin n) :
    Lagrange.nodalWeight Finset.univ (Fin.snoc v x) i.castSucc =
      Lagrange.nodalWeight Finset.univ v i / (v i - x) := by
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ i.castSucc),
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]
  have hpoly :
      Lagrange.nodal Finset.univ (Fin.snoc v x) =
        Lagrange.nodal Finset.univ v * (X - C x) := by
    rw [Lagrange.nodal, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  rw [hpoly]
  simp only [Polynomial.derivative_mul, eval_add, eval_mul, derivative_X,
    derivative_C, sub_zero, eval_one, eval_sub, eval_X, eval_C,
    Fin.snoc_castSucc, Lagrange.eval_nodal_at_node (Finset.mem_univ i),
    zero_mul, add_zero]
  have hD :
      (Lagrange.nodal Finset.univ v).derivative.eval (v i) ≠ 0 := by
    have hw := Lagrange.nodalWeight_ne_zero hv.injOn
      (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ i)] at hw
    intro hzero
    exact hw (by simp [hzero])
  have hgap : v i - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (hx i))
  field_simp [hD, hgap]

/-- The nodal weight of an appended node is positive when it lies strictly
to the right of every old node. -/
theorem lagrange_nodalWeight_fin_snoc_last_pos
    {n : ℕ} (v : Fin n → ℝ) (x : ℝ) (hx : ∀ i, v i < x) :
    0 < Lagrange.nodalWeight Finset.univ (Fin.snoc v x) (Fin.last n) := by
  unfold Lagrange.nodalWeight
  apply Finset.prod_pos
  intro j hj
  have hjne : j ≠ Fin.last n := (Finset.mem_erase.mp hj).1
  induction j using Fin.lastCases with
  | last => exact (hjne rfl).elim
  | cast j =>
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
        inv_pos.mpr (sub_pos.mpr (hx j))

/-- The continued old core roots, before adjoining the new right root. -/
def ScalarEqualityFactorConfiguration.oneStepContinuedCoreRoot
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (epsilon : ℝ) (i : Fin (r + 2)) : ℝ :=
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  oneStepNormalizedElevationOldRootFamily
    data.P data.Q data.C0 1 data.root data.root_simple epsilon
      (Fin.cast split (Fin.castAdd (r - 2) i))

theorem ScalarEqualityFactorConfiguration.oneStepContinuedCoreRoot_tendsto
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) :
    Tendsto (data.oneStepContinuedCoreRoot hr) (nhds 0)
      (nhds (data.coreRoot hr)) := by
  rw [tendsto_pi_nhds]
  intro i
  exact oneStepNormalizedElevationRootBranch_tendsto
    data.P data.Q data.C0 1 (data.coreRoot hr i)
      (data.root_simple _)

/-- The bounded part of the elevated `P`-phase weight, after removing the
common distant linear factor. -/
def ScalarEqualityFactorConfiguration.oneStepContinuedPhaseWeightP
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a epsilon : ℝ) (i : Fin (r + 2)) : ℝ :=
  let root := data.oneStepContinuedCoreRoot hr epsilon
  (root i - a) * data.Q.eval (root i) *
    Lagrange.nodalWeight Finset.univ root i

/-- The bounded part of the elevated `Q`-phase weight. -/
def ScalarEqualityFactorConfiguration.oneStepContinuedPhaseWeightQ
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a epsilon : ℝ) (i : Fin (r + 2)) : ℝ :=
  let root := data.oneStepContinuedCoreRoot hr epsilon
  (root i - a) * data.P.eval (root i) *
    Lagrange.nodalWeight Finset.univ root i

theorem ScalarEqualityFactorConfiguration.phaseWeightP_eq_nodalWeight
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    data.phaseWeightP hr a i =
      (data.coreRoot hr i - a) * data.Q.eval (data.coreRoot hr i) *
        Lagrange.nodalWeight Finset.univ (data.coreRoot hr) i := by
  rw [ScalarEqualityFactorConfiguration.phaseWeightP, div_eq_mul_inv,
    data.delta_eq_nodal hr,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]

theorem ScalarEqualityFactorConfiguration.phaseWeightQ_eq_nodalWeight
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    data.phaseWeightQ hr a i =
      (data.coreRoot hr i - a) * data.P.eval (data.coreRoot hr i) *
        Lagrange.nodalWeight Finset.univ (data.coreRoot hr) i := by
  rw [ScalarEqualityFactorConfiguration.phaseWeightQ, div_eq_mul_inv,
    data.delta_eq_nodal hr,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)]

theorem ScalarEqualityFactorConfiguration.oneStepContinuedNodalWeight_tendsto
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (i : Fin (r + 2)) :
    Tendsto
      (fun epsilon ↦ Lagrange.nodalWeight Finset.univ
        (data.oneStepContinuedCoreRoot hr epsilon) i)
      (nhds 0)
      (nhds (Lagrange.nodalWeight Finset.univ (data.coreRoot hr) i)) := by
  unfold Lagrange.nodalWeight
  apply tendsto_finsetProd
  intro j hj
  have hi := tendsto_pi_nhds.mp
    (data.oneStepContinuedCoreRoot_tendsto hr) i
  have hjlim := tendsto_pi_nhds.mp
    (data.oneStepContinuedCoreRoot_tendsto hr) j
  have hij : i ≠ j := by
    exact (Finset.mem_erase.mp hj).1.symm
  have hgap : data.coreRoot hr i - data.coreRoot hr j ≠ 0 :=
    sub_ne_zero.mpr ((data.coreRoot_injective hr).ne hij)
  exact (hi.sub hjlim).inv₀ hgap

theorem ScalarEqualityFactorConfiguration.oneStepContinuedPhaseWeightP_tendsto
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    Tendsto (fun epsilon ↦ data.oneStepContinuedPhaseWeightP hr a epsilon i)
      (nhds 0) (nhds (data.phaseWeightP hr a i)) := by
  have hroot := tendsto_pi_nhds.mp
    (data.oneStepContinuedCoreRoot_tendsto hr) i
  have heval := data.Q.continuous.tendsto (data.coreRoot hr i) |>.comp hroot
  have hnodal := data.oneStepContinuedNodalWeight_tendsto hr i
  rw [data.phaseWeightP_eq_nodalWeight hr a i]
  simpa [ScalarEqualityFactorConfiguration.oneStepContinuedPhaseWeightP]
    using ((hroot.sub tendsto_const_nhds).mul heval).mul hnodal

theorem ScalarEqualityFactorConfiguration.oneStepContinuedPhaseWeightQ_tendsto
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    Tendsto (fun epsilon ↦ data.oneStepContinuedPhaseWeightQ hr a epsilon i)
      (nhds 0) (nhds (data.phaseWeightQ hr a i)) := by
  have hroot := tendsto_pi_nhds.mp
    (data.oneStepContinuedCoreRoot_tendsto hr) i
  have heval := data.P.continuous.tendsto (data.coreRoot hr i) |>.comp hroot
  have hnodal := data.oneStepContinuedNodalWeight_tendsto hr i
  rw [data.phaseWeightQ_eq_nodalWeight hr a i]
  simpa [ScalarEqualityFactorConfiguration.oneStepContinuedPhaseWeightQ]
    using ((hroot.sub tendsto_const_nhds).mul heval).mul hnodal

/-- All bounded successor weights, with the common distant factor removed,
are simultaneously positive for small positive inverse distance. -/
theorem PositiveScalarPhaseConfiguration.oneStepContinuedPhaseWeights_eventually_pos
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      (∀ i, 0 < data.factor.oneStepContinuedPhaseWeightP
        data.degree_ge_two data.recovery epsilon i) ∧
      (∀ i, 0 < data.factor.oneStepContinuedPhaseWeightQ
        data.degree_ge_two data.recovery epsilon i) := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  rw [Filter.eventually_and, Filter.eventually_all, Filter.eventually_all]
  constructor
  · intro i
    exact ((data.factor.oneStepContinuedPhaseWeightP_tendsto
      data.degree_ge_two data.recovery i).eventually_const_lt
        (data.phaseP_pos i)).filter_mono hwithin
  · intro i
    exact ((data.factor.oneStepContinuedPhaseWeightQ_tendsto
      data.degree_ge_two data.recovery i).eventually_const_lt
        (data.phaseQ_pos i)).filter_mono hwithin

/-! ## Identification with the partition-preserving successor -/

theorem oneStepFactorPartitionedMinusSheetRoots_core_eq
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 : ℝ) (root : Fin (2 * r) → ℝ)
    (hsimple : ∀ i, deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) (i : Fin (r + 3)) :
    oneStepFactorPartitionedMinusSheetRoots
        hr hP hQ C0 root hsimple epsilon
        (Fin.cast (show (r + 3) + (r - 1) = 2 * (r + 1) by omega)
          (Fin.castAdd (r - 1) i)) =
      (Fin.snoc
          (fun j : Fin (r + 2) ↦
            oneStepNormalizedElevationOldRootFamily
              P Q C0 1 root hsimple epsilon
                (Fin.cast (show (r + 2) + (r - 2) = 2 * r by omega)
                  (Fin.castAdd (r - 2) j)))
          (oneStepRightNewRoot hr hP hQ C0 1 epsilon) :
        Fin ((r + 2) + 1) → ℝ)
          (Fin.cast (show r + 3 = (r + 2) + 1 by omega) i) := by
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  let old : Fin (2 * r) → ℝ :=
    oneStepNormalizedElevationOldRootFamily
      P Q C0 1 root hsimple epsilon
  let coreSnoc : Fin ((r + 2) + 1) → ℝ := Fin.snoc
    (fun j : Fin (r + 2) ↦
      old (Fin.cast split (Fin.castAdd (r - 2) j)))
    (oneStepRightNewRoot hr hP hQ C0 1 epsilon)
  let hiddenSnoc : Fin ((r - 2) + 1) → ℝ := Fin.snoc
    (fun j : Fin (r - 2) ↦
      old (Fin.cast split (Fin.natAdd (r + 2) j)))
    (oneStepLeftNewRoot hr hP hQ C0 1 epsilon)
  let coreEq : r + 3 = (r + 2) + 1 := by omega
  let hiddenEq : r - 1 = (r - 2) + 1 := by omega
  let core : Fin (r + 3) → ℝ := fun j ↦ coreSnoc (Fin.cast coreEq j)
  let hidden : Fin (r - 1) → ℝ := fun j ↦
    hiddenSnoc (Fin.cast hiddenEq j)
  let inputEq : (r + 3) + (r - 1) = 2 * (r + 1) := by omega
  let totalEq : 2 * (r + 1) = (r + 3) + (r - 1) := by omega
  change Fin.append core hidden
      (Fin.cast totalEq (Fin.cast inputEq (Fin.castAdd (r - 1) i))) =
    core i
  have hindex :
      Fin.cast totalEq (Fin.cast inputEq (Fin.castAdd (r - 1) i)) =
        Fin.castAdd (r - 1) i := by
    apply Fin.ext
    rfl
  rw [hindex, Fin.append_left]

@[simp]
theorem ScalarEqualityFactorConfiguration.elevated_root
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (epsilon : ℝ)
    (hrootInjective : Function.Injective
      (oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0 data.root
          data.root_simple epsilon))
    (hfactorization :
      oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon (Fin.cast (by omega) i))))
    (hepsilon : 0 < epsilon) (i : Fin (2 * (r + 1))) :
    (data.elevated hr epsilon hrootInjective hfactorization hepsilon).root i =
      oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0 data.root
          data.root_simple epsilon i := by
  rfl

theorem ScalarEqualityFactorConfiguration.elevated_coreRoot_eq
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (epsilon : ℝ)
    (hrootInjective : Function.Injective
      (oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0 data.root
          data.root_simple epsilon))
    (hfactorization :
      oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon (Fin.cast (by omega) i))))
    (hepsilon : 0 < epsilon) (i : Fin (r + 3)) :
    (data.elevated hr epsilon hrootInjective hfactorization hepsilon).coreRoot
        (by omega) i =
      (Fin.snoc (data.oneStepContinuedCoreRoot hr epsilon)
          (oneStepRightNewRoot hr data.P_monic data.Q_monic data.C0 1 epsilon) :
        Fin ((r + 2) + 1) → ℝ)
          (Fin.cast (show r + 3 = (r + 2) + 1 by omega) i) := by
  unfold ScalarEqualityFactorConfiguration.coreRoot
  rw [data.elevated_root hr epsilon hrootInjective hfactorization hepsilon]
  exact oneStepFactorPartitionedMinusSheetRoots_core_eq
    hr data.P_monic data.Q_monic data.C0 data.root data.root_simple epsilon i

theorem ScalarEqualityFactorConfiguration.elevated_coreRoot_castSucc
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (epsilon : ℝ)
    (hrootInjective : Function.Injective
      (oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0 data.root
          data.root_simple epsilon))
    (hfactorization :
      oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon (Fin.cast (by omega) i))))
    (hepsilon : 0 < epsilon) (i : Fin (r + 2)) :
    (data.elevated hr epsilon hrootInjective hfactorization hepsilon).coreRoot
        (by omega) i.castSucc =
      data.oneStepContinuedCoreRoot hr epsilon i := by
  rw [data.elevated_coreRoot_eq hr epsilon hrootInjective
    hfactorization hepsilon]
  simp only [Fin.cast_eq_self, Fin.snoc_castSucc]

theorem ScalarEqualityFactorConfiguration.elevated_coreRoot_last
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (epsilon : ℝ)
    (hrootInjective : Function.Injective
      (oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0 data.root
          data.root_simple epsilon))
    (hfactorization :
      oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon (Fin.cast (by omega) i))))
    (hepsilon : 0 < epsilon) :
    (data.elevated hr epsilon hrootInjective hfactorization hepsilon).coreRoot
        (by omega) (Fin.last (r + 2)) =
      oneStepRightNewRoot hr data.P_monic data.Q_monic data.C0 1 epsilon := by
  rw [data.elevated_coreRoot_eq hr epsilon hrootInjective
    hfactorization hepsilon]
  simp only [Fin.cast_eq_self, Fin.snoc_last]

theorem ScalarEqualityFactorConfiguration.elevated_coreRoot_fun
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (epsilon : ℝ)
    (hrootInjective : Function.Injective
      (oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0 data.root
          data.root_simple epsilon))
    (hfactorization :
      oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon (Fin.cast (by omega) i))))
    (hepsilon : 0 < epsilon) :
    (data.elevated hr epsilon hrootInjective hfactorization hepsilon).coreRoot
        (by omega) =
      Fin.snoc (data.oneStepContinuedCoreRoot hr epsilon)
        (oneStepRightNewRoot hr data.P_monic data.Q_monic data.C0 1 epsilon) := by
  funext i
  exact data.elevated_coreRoot_eq hr epsilon hrootInjective
    hfactorization hepsilon i

/-- Exact cancellation formula for an old core weight in the elevated
`P` phase.  Both displayed distant gaps have the same sign. -/
theorem ScalarEqualityFactorConfiguration.elevated_phaseWeightP_castSucc_eq
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a epsilon : ℝ)
    (hrootInjective : Function.Injective
      (oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0 data.root
          data.root_simple epsilon))
    (hfactorization :
      oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon (Fin.cast (by omega) i))))
    (hepsilon : 0 < epsilon) (i : Fin (r + 2)) :
    let next := data.elevated hr epsilon hrootInjective
      hfactorization hepsilon
    let x := data.oneStepContinuedCoreRoot hr epsilon i
    let right := oneStepRightNewRoot
      hr data.P_monic data.Q_monic data.C0 1 epsilon
    next.phaseWeightP (by omega) a i.castSucc =
      data.oneStepContinuedPhaseWeightP hr a epsilon i *
        ((x - (epsilon⁻¹ + 1)) / (x - right)) := by
  dsimp only
  let next := data.elevated hr epsilon hrootInjective
    hfactorization hepsilon
  let roots := data.oneStepContinuedCoreRoot hr epsilon
  let right := oneStepRightNewRoot
    hr data.P_monic data.Q_monic data.C0 1 epsilon
  have hcore : next.coreRoot (by omega) = Fin.snoc roots right := by
    exact data.elevated_coreRoot_fun hr epsilon hrootInjective
      hfactorization hepsilon
  have hsnocInjective : Function.Injective (Fin.snoc roots right) := by
    rw [← hcore]
    exact next.coreRoot_injective (by omega)
  have hrootsInjective : Function.Injective roots := by
    intro i j hij
    apply Fin.castSucc_injective
    apply hsnocInjective
    simpa only [Fin.snoc_castSucc] using hij
  have hright : ∀ j, right ≠ roots j := by
    intro j
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
      hsnocInjective.ne (Fin.castSucc_ne_last j).symm
  have hnodal := lagrange_nodalWeight_fin_snoc_castSucc
    roots right hrootsInjective hright i
  rw [next.phaseWeightP_eq_nodalWeight (by omega) a i.castSucc, hcore]
  simp only [Fin.snoc_castSucc]
  rw [show next.Q = oneStepElevatedQ epsilon⁻¹ data.Q by rfl,
    oneStepElevatedQ, eval_mul, eval_sub, eval_X, eval_C, hnodal]
  unfold ScalarEqualityFactorConfiguration.oneStepContinuedPhaseWeightP
  dsimp only [roots, right]
  ring

/-- Exact cancellation formula for an old core weight in the elevated
`Q` phase. -/
theorem ScalarEqualityFactorConfiguration.elevated_phaseWeightQ_castSucc_eq
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r)
    (a epsilon : ℝ)
    (hrootInjective : Function.Injective
      (oneStepFactorPartitionedMinusSheetRoots
        hr data.P_monic data.Q_monic data.C0 data.root
          data.root_simple epsilon))
    (hfactorization :
      oneStepElevatedP epsilon⁻¹ data.P *
          oneStepElevatedQ epsilon⁻¹ data.Q -
          C (oneStepElevatedC epsilon⁻¹ data.C0) =
        ∏ i : Fin (2 * r + 2),
          (X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon (Fin.cast (by omega) i))))
    (hepsilon : 0 < epsilon) (i : Fin (r + 2)) :
    let next := data.elevated hr epsilon hrootInjective
      hfactorization hepsilon
    let x := data.oneStepContinuedCoreRoot hr epsilon i
    let right := oneStepRightNewRoot
      hr data.P_monic data.Q_monic data.C0 1 epsilon
    next.phaseWeightQ (by omega) a i.castSucc =
      data.oneStepContinuedPhaseWeightQ hr a epsilon i *
        ((x - epsilon⁻¹) / (x - right)) := by
  dsimp only
  let next := data.elevated hr epsilon hrootInjective
    hfactorization hepsilon
  let roots := data.oneStepContinuedCoreRoot hr epsilon
  let right := oneStepRightNewRoot
    hr data.P_monic data.Q_monic data.C0 1 epsilon
  have hcore : next.coreRoot (by omega) = Fin.snoc roots right := by
    exact data.elevated_coreRoot_fun hr epsilon hrootInjective
      hfactorization hepsilon
  have hsnocInjective : Function.Injective (Fin.snoc roots right) := by
    rw [← hcore]
    exact next.coreRoot_injective (by omega)
  have hrootsInjective : Function.Injective roots := by
    intro i j hij
    apply Fin.castSucc_injective
    apply hsnocInjective
    simpa only [Fin.snoc_castSucc] using hij
  have hright : ∀ j, right ≠ roots j := by
    intro j
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
      hsnocInjective.ne (Fin.castSucc_ne_last j).symm
  have hnodal := lagrange_nodalWeight_fin_snoc_castSucc
    roots right hrootsInjective hright i
  rw [next.phaseWeightQ_eq_nodalWeight (by omega) a i.castSucc, hcore]
  simp only [Fin.snoc_castSucc]
  rw [show next.P = oneStepElevatedP epsilon⁻¹ data.P by rfl,
    oneStepElevatedP, eval_mul, eval_sub, eval_X, eval_C, hnodal]
  unfold ScalarEqualityFactorConfiguration.oneStepContinuedPhaseWeightQ
  dsimp only [roots, right]
  ring

/-- A monic old phase polynomial is positive at the new right root once the
elevation distance is sufficiently large. -/
theorem oneStepRightNewRoot_eventually_monic_eval_pos
    {r : ℕ} (hr : 2 ≤ r) {P Q F : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (hF : IsMonicOfDegree F r) (C0 sheet : ℝ) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      0 < F.eval (oneStepRightNewRoot hr hP hQ C0 sheet epsilon) := by
  have hdegree : 0 < F.degree := by
    rw [Polynomial.degree_eq_natDegree hF.monic.ne_zero,
      hF.natDegree_eq]
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
  have hleading : 0 ≤ F.leadingCoeff := by
    rw [hF.monic.leadingCoeff]
    norm_num
  exact ((F.tendsto_atTop_of_leadingCoeff_nonneg hdegree hleading).comp
    (oneStepRightNewRoot_tendsto_atTop hr hP hQ C0 sheet)).eventually_gt_atTop 0

/-- The exact constructor data used by scalar elevation, retained as an
eventual statement so positivity can be imposed in the same neighbourhood. -/
theorem ScalarEqualityFactorConfiguration.oneStepElevationWitness_eventually
    {r : ℕ} (hr : 2 ≤ r) (data : ScalarEqualityFactorConfiguration r) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      Function.Injective
          (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon) ∧
        oneStepElevatedP epsilon⁻¹ data.P *
              oneStepElevatedQ epsilon⁻¹ data.Q -
              C (oneStepElevatedC epsilon⁻¹ data.C0) =
            ∏ i : Fin (2 * r + 2),
              (X - C (oneStepFactorPartitionedMinusSheetRoots
                hr data.P_monic data.Q_monic data.C0 data.root
                  data.root_simple epsilon (Fin.cast (by omega) i))) ∧
        0 < epsilon := by
  have hinjective :=
    oneStepFactorPartitionedMinusSheetRoots_eventually_injective
      hr data.P_monic data.Q_monic data.C0_pos data.root_simple
        data.root_injective
  have hfactorIdentity := oneStepElevated_factorIdentity_eventually
    hr data.P_monic data.Q_monic data.C0_pos data.root_eq
      data.root_simple data.root_injective
  have hfactorization : ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      oneStepElevatedP epsilon⁻¹ data.P *
            oneStepElevatedQ epsilon⁻¹ data.Q -
            C (oneStepElevatedC epsilon⁻¹ data.C0) =
          ∏ i : Fin (2 * r + 2),
            (X - C (oneStepFactorPartitionedMinusSheetRoots
              hr data.P_monic data.Q_monic data.C0 data.root
                data.root_simple epsilon (Fin.cast (by omega) i))) := by
    filter_upwards [hfactorIdentity] with epsilon hfactorIdentity
    have hproduct := oneStepFactorPartitionedMinusSheetRoots_product
      hr data.P_monic data.Q_monic data.C0 data.root data.root_simple epsilon
    exact hfactorIdentity.trans (by
      rw [← hproduct]
      exact (Fin.prod_congr'
        (fun i : Fin (2 * (r + 1)) ↦
          X - C (oneStepFactorPartitionedMinusSheetRoots
            hr data.P_monic data.Q_monic data.C0 data.root
              data.root_simple epsilon i)) (by omega)).symm)
  filter_upwards [hinjective, hfactorization, self_mem_nhdsWithin] with
    epsilon hinjective hfactorization hepsilon
  exact ⟨hinjective, hfactorization, hepsilon⟩

/-- Fixed-parameter: every positive scalar phase configuration has a
partition-preserving positive successor. -/
theorem PositiveScalarPhaseConfiguration.exists_elevated
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    Nonempty (PositiveScalarPhaseConfiguration (r + 1)) := by
  let factor := data.factor
  let hr := data.degree_ge_two
  have hwitness := factor.oneStepElevationWitness_eventually hr
  have hbounded := data.oneStepContinuedPhaseWeights_eventually_pos
  have holdLeft := oneStepOldRootFamily_eventually_lt_leftNewRoot
    hr factor.P_monic factor.Q_monic factor.C0 1 factor.root
      factor.root_simple
  have hstraddle := oneStepMinusNewRoots_eventually_straddle_phase_roots
    hr factor.P_monic factor.Q_monic factor.C0_pos
  have hrecovery :=
    (oneStepRightNewRoot_tendsto_atTop hr factor.P_monic factor.Q_monic
      factor.C0 1).eventually_gt_atTop data.recovery
  have hPright := oneStepRightNewRoot_eventually_monic_eval_pos
    hr factor.P_monic factor.Q_monic factor.P_monic factor.C0 1
  have hQright := oneStepRightNewRoot_eventually_monic_eval_pos
    hr factor.P_monic factor.Q_monic factor.Q_monic factor.C0 1
  have hall : ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      (Function.Injective
          (oneStepFactorPartitionedMinusSheetRoots
            hr factor.P_monic factor.Q_monic factor.C0 factor.root
              factor.root_simple epsilon) ∧
        oneStepElevatedP epsilon⁻¹ factor.P *
              oneStepElevatedQ epsilon⁻¹ factor.Q -
              C (oneStepElevatedC epsilon⁻¹ factor.C0) =
            ∏ i : Fin (2 * r + 2),
              (X - C (oneStepFactorPartitionedMinusSheetRoots
                hr factor.P_monic factor.Q_monic factor.C0 factor.root
                  factor.root_simple epsilon (Fin.cast (by omega) i))) ∧
        0 < epsilon) ∧
      ((∀ i, 0 < factor.oneStepContinuedPhaseWeightP
          hr data.recovery epsilon i) ∧
        (∀ i, 0 < factor.oneStepContinuedPhaseWeightQ
          hr data.recovery epsilon i)) ∧
      (∀ i, oneStepNormalizedElevationOldRootFamily
          factor.P factor.Q factor.C0 1 factor.root factor.root_simple
            epsilon i <
        oneStepLeftNewRoot hr factor.P_monic factor.Q_monic
          factor.C0 1 epsilon) ∧
      (oneStepLeftNewRoot hr factor.P_monic factor.Q_monic
          factor.C0 1 epsilon < epsilon⁻¹ ∧
        epsilon⁻¹ + 1 < oneStepRightNewRoot hr factor.P_monic
          factor.Q_monic factor.C0 1 epsilon) ∧
      data.recovery < oneStepRightNewRoot hr factor.P_monic
        factor.Q_monic factor.C0 1 epsilon ∧
      0 < factor.P.eval (oneStepRightNewRoot hr factor.P_monic
        factor.Q_monic factor.C0 1 epsilon) ∧
      0 < factor.Q.eval (oneStepRightNewRoot hr factor.P_monic
        factor.Q_monic factor.C0 1 epsilon) := by
    filter_upwards [hwitness, hbounded, holdLeft, hstraddle,
      hrecovery, hPright, hQright] with epsilon hwitness hbounded
        holdLeft hstraddle hrecovery hPright hQright
    exact ⟨hwitness, hbounded, holdLeft, hstraddle, hrecovery,
      hPright, hQright⟩
  rcases hall.exists with ⟨epsilon, hwitness, hbounded, holdLeft,
    hstraddle, hrecovery, hPright, hQright⟩
  rcases hwitness with ⟨hrootInjective, hfactorization, hepsilon⟩
  let next := factor.elevated hr epsilon hrootInjective
    hfactorization hepsilon
  let roots := factor.oneStepContinuedCoreRoot hr epsilon
  let left := oneStepLeftNewRoot hr factor.P_monic factor.Q_monic
    factor.C0 1 epsilon
  let right := oneStepRightNewRoot hr factor.P_monic factor.Q_monic
    factor.C0 1 epsilon
  have hcore : next.coreRoot (by omega) = Fin.snoc roots right := by
    exact factor.elevated_coreRoot_fun hr epsilon hrootInjective
      hfactorization hepsilon
  have hrootsLtLeft : ∀ i, roots i < left := by
    intro i
    let split : (r + 2) + (r - 2) = 2 * r := by omega
    exact holdLeft (Fin.cast split (Fin.castAdd (r - 2) i))
  have hrootsLtRight : ∀ i, roots i < right := by
    intro i
    exact ((hrootsLtLeft i).trans hstraddle.1).trans
      (lt_add_one epsilon⁻¹) |>.trans hstraddle.2
  have hnodalLast :
      0 < Lagrange.nodalWeight Finset.univ
        (Fin.snoc roots right) (Fin.last (r + 2)) :=
    lagrange_nodalWeight_fin_snoc_last_pos roots right hrootsLtRight
  refine ⟨{
    factor := next
    degree_ge_two := by omega
    recovery := data.recovery
    phaseP_pos := ?_
    phaseQ_pos := ?_ }⟩
  · intro k
    induction k using Fin.lastCases with
    | cast i =>
        rw [factor.elevated_phaseWeightP_castSucc_eq hr data.recovery
          epsilon hrootInjective hfactorization hepsilon i]
        apply mul_pos (hbounded.1 i)
        apply div_pos_of_neg_of_neg
        · exact sub_neg.mpr
            ((hrootsLtLeft i).trans hstraddle.1 |>.trans
              (lt_add_one epsilon⁻¹))
        · exact sub_neg.mpr (hrootsLtRight i)
    | last =>
        rw [next.phaseWeightP_eq_nodalWeight (by omega)
          data.recovery (Fin.last (r + 2)), hcore]
        simp only [Fin.snoc_last]
        rw [show next.Q = oneStepElevatedQ epsilon⁻¹ factor.Q by rfl,
          oneStepElevatedQ, eval_mul, eval_sub, eval_X, eval_C]
        exact mul_pos
          (mul_pos (sub_pos.mpr hrecovery)
            (mul_pos (sub_pos.mpr hstraddle.2) hQright))
          hnodalLast
  · intro k
    induction k using Fin.lastCases with
    | cast i =>
        rw [factor.elevated_phaseWeightQ_castSucc_eq hr data.recovery
          epsilon hrootInjective hfactorization hepsilon i]
        apply mul_pos (hbounded.2 i)
        apply div_pos_of_neg_of_neg
        · exact sub_neg.mpr ((hrootsLtLeft i).trans hstraddle.1)
        · exact sub_neg.mpr (hrootsLtRight i)
    | last =>
        rw [next.phaseWeightQ_eq_nodalWeight (by omega)
          data.recovery (Fin.last (r + 2)), hcore]
        simp only [Fin.snoc_last]
        rw [show next.P = oneStepElevatedP epsilon⁻¹ factor.P by rfl,
          oneStepElevatedP, eval_mul, eval_sub, eval_X, eval_C]
        have hrightR : epsilon⁻¹ < right := by linarith [hstraddle.2]
        exact mul_pos
          (mul_pos (sub_pos.mpr hrecovery)
            (mul_pos (sub_pos.mpr hrightR) hPright))
          hnodalLast

/-- The positive scalar phase carrier now has the concrete one-step
elevation interface required by the configuration induction. -/
def positiveScalarPhaseConfiguration_oneStepElevation :
    ForsytheConfigurationOneStepElevation
      PositiveScalarPhaseConfiguration := by
  intro r _hr data
  exact Classical.choice data.exists_elevated

/-- The certified restart-four positive phase seed elevates to every finite
restart length at least four.  This remains the scalar phase layer, before
external modes and transverse-Hopf persistence are attached. -/
theorem nonempty_positiveScalarPhaseConfiguration_all_ge_four
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ s : ℕ, 4 ≤ s → Nonempty (PositiveScalarPhaseConfiguration s) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨restartFourPositiveScalarPhaseConfiguration d hd⟩
  | succ r _hr ih =>
      rcases ih with ⟨data⟩
      exact data.exists_elevated

theorem nonempty_positiveScalarPhaseConfiguration_all_ge_four_of_certificate
    (hcertificate : RestartFourAlgebraicHopfCertificate) :
    ∀ s : ℕ, 4 ≤ s → Nonempty (PositiveScalarPhaseConfiguration s) := by
  rcases hcertificate with ⟨d, hd⟩
  exact nonempty_positiveScalarPhaseConfiguration_all_ge_four d hd

end

end ProofProject
