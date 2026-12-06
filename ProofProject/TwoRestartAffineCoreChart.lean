module

public import ProofProject.TwoRestartExactRescaling

@[expose] public section


/-!
# An arbitrary-restart affine weight chart for two-restart expansion

This file supplies the part of the coordinate construction which does
not use the nonlinear factor chart. At a fixed source parameter, use the
recovery coordinate to move along the exact positive `P` sheet, use `r`
affine coordinates in the first `r` complementary core-weight directions,
and retain the two external weights literally. The last core weight enforces
mass one.

The chart is an exact affine coordinate system on the mass-one hyperplane.
Its `r` normal coordinates are affine coordinates. The nonlinear construction relates them to the factor coordinates `(U,C,H)` and their
first two return jets.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

private theorem twoRestart_finprod_cast_eq
    {n m : ℕ} {M : Type*} [CommMonoid M]
    (h : n = m) (f : Fin m → M) :
    (∏ i : Fin n, f (Fin.cast h i)) = ∏ i : Fin m, f i :=
  Fin.prod_congr' f h

/-- The exact `P`-sheet core weight at a possibly displaced parameter. -/
def twoRestartPhasePWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) : Fin (r + 2) → ℝ :=
  scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a

/-! ## The equality-factor configuration at a displaced parameter -/

/-- Join the core and removed equality roots at an arbitrary parameter.
Unlike `equalityRoot`, this is not frozen at `source.parameter`. -/
def twoRestartEqualityRootAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : Fin (2 * r) → ℝ :=
  let size : 2 * r = (r + 2) + (r - 2) := by
    have hr := source.restart_ge_four
    omega
  Fin.append (source.germ.coreRoot q) (source.removedRoot q) ∘
    Fin.cast size

theorem twoRestartEqualityRootAt_injective
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) :
    Function.Injective (twoRestartEqualityRootAt source q) := by
  apply (Fin.append_injective_iff.mpr
    ⟨source.coreRoot_injective_on q hq,
      source.removedRoot_injective_on q hq,
      source.core_removed_ne_on q hq⟩).comp
  exact Fin.cast_injective _

/-- The scalar equality-factor package at any parameter in the
source domain. -/
def twoRestartScalarFactorAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (hq : q ∈ source.parameterDomain) :
    ScalarEqualityFactorConfiguration r where
  P := source.P q
  Q := source.Q q
  C0 := source.C0
  root := twoRestartEqualityRootAt source q
  P_monic := source.P_monic_on q hq
  Q_monic := source.Q_monic_on q hq
  C0_pos := source.C0_pos
  root_injective := twoRestartEqualityRootAt_injective source hq
  factorization := by
    rw [source.factorization_on q hq]
    let joined : Fin ((r + 2) + (r - 2)) → ℝ :=
      Fin.append (source.germ.coreRoot q) (source.removedRoot q)
    let factor : Fin ((r + 2) + (r - 2)) → ℝ[X] :=
      fun i ↦ X - C (joined i)
    let size : 2 * r = (r + 2) + (r - 2) := by
      have hr := source.restart_ge_four
      omega
    have hcast :
        (∏ i : Fin (2 * r),
          (X - C (twoRestartEqualityRootAt source q i))) =
        ∏ i : Fin ((r + 2) + (r - 2)), factor i := by
      change (∏ i : Fin (2 * r), factor (Fin.cast size i)) = _
      exact twoRestart_finprod_cast_eq size factor
    rw [hcast, Fin.prod_univ_add]
    simp [factor, joined, scalarHopfDelta, scalarHopfH]

theorem twoRestartScalarFactorAt_coreRoot
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (i : Fin (r + 2)) :
    (twoRestartScalarFactorAt source q hq).coreRoot
        source.restart_ge_two i = source.germ.coreRoot q i := by
  simp [ScalarEqualityFactorConfiguration.coreRoot,
    twoRestartScalarFactorAt, twoRestartEqualityRootAt]

theorem twoRestartScalarFactorAt_delta
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) :
    (twoRestartScalarFactorAt source q hq).delta
        source.restart_ge_two = scalarHopfDelta source.germ.coreRoot q := by
  apply Polynomial.funext
  intro t
  simp only [ScalarEqualityFactorConfiguration.delta, scalarHopfDelta,
    eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_congr rfl
  intro i hi
  change t - (twoRestartScalarFactorAt source q hq).coreRoot
      source.restart_ge_two i = t - source.germ.coreRoot q i
  rw [twoRestartScalarFactorAt_coreRoot source hq i]

theorem twoRestartPhasePWeight_eq_factorWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (i : Fin (r + 2)) :
    twoRestartPhasePWeight source q a i =
      (twoRestartScalarFactorAt source q hq).phaseWeightP
        source.restart_ge_two a i := by
  simp only [twoRestartPhasePWeight, scalarHopfPhaseWeightP,
    ScalarEqualityFactorConfiguration.phaseWeightP]
  rw [twoRestartScalarFactorAt_coreRoot source hq i,
    twoRestartScalarFactorAt_delta source hq]
  rfl

theorem twoRestartPhasePWeight_sum
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    ∑ i : Fin (r + 2), twoRestartPhasePWeight source q a i = 1 := by
  rw [Finset.sum_congr rfl (fun i _ ↦
    twoRestartPhasePWeight_eq_factorWeight source hq a i)]
  exact (twoRestartScalarFactorAt source q hq).phaseWeightP_sum_eq_one
    source.restart_ge_two a

/-- The `r` core-normal entries in the scalar state order: first `u`, then
the `r-1` entries of `B`. -/
def twoRestartNormalVector {r : ℕ} (hr : 2 ≤ r)
    (z : Fin (r + 3) → ℝ) : Fin r → ℝ :=
  (Fin.append (![scalarHopfStateU z]) (scalarHopfStateB z)) ∘
    Fin.cast (by omega)

/-- Index of `u` in the packed `r`-dimensional normal vector. -/
def twoRestartNormalUIndex {r : ℕ} (hr : 2 ≤ r) : Fin r :=
  ⟨0, by omega⟩

/-- Index of the `j`th `B` coordinate in the packed normal vector. -/
def twoRestartNormalBIndex {r : ℕ} (hr : 2 ≤ r)
    (j : Fin (r - 1)) : Fin r :=
  ⟨j + 1, by omega⟩

/-- The uncast physical weight space, with the `r+2` core nodes followed by
the two external nodes. -/
abbrev TwoRestartUncastWeight (r : ℕ) :=
  Fin ((r + 2) + 2) → ℝ

/-- Core index carrying the `j`th affine normal coordinate. -/
def twoRestartCoreNormalIndex {r : ℕ} (j : Fin r) : Fin (r + 2) :=
  ⟨j + 1, by omega⟩

@[simp] theorem twoRestartCoreNormalIndex_eq_castSucc_succ
    {r : ℕ} (j : Fin r) :
    twoRestartCoreNormalIndex j = Fin.castSucc j.succ := by
  apply Fin.ext
  simp [twoRestartCoreNormalIndex]

/-- Insert `r` affine core-normal coordinates and two external
weights around the exact `P` sheet. -/
def twoRestartAffineCoreWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) : Fin (r + 2) → ℝ :=
  let phase := twoRestartPhasePWeight source q
    (scalarHopfStateA z)
  let normal := twoRestartNormalVector source.restart_ge_two z
  let external := scalarHopfStatePhi z
  let first : Fin (r + 1) → ℝ :=
    Fin.cases (phase 0)
      (fun j : Fin r ↦ phase (Fin.castSucc j.succ) + normal j)
  let last : Fin 1 → ℝ := fun _ ↦
    phase (Fin.last (r + 1)) - ∑ j, normal j - ∑ g, external g
  (Fin.append first last) ∘ Fin.cast (by omega)

/-- The full uncast affine weight reconstruction. -/
def twoRestartAffineChartToUncastWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) :
    TwoRestartUncastWeight r :=
  Fin.append (twoRestartAffineCoreWeight source q z)
    (scalarHopfStatePhi z)

@[simp] theorem twoRestartNormalVector_stateJoin
    {r : ℕ} (hr : 2 ≤ r) (a u : ℝ)
    (B : Fin (r - 1) → ℝ) (e : Fin 2 → ℝ) :
    twoRestartNormalVector hr
        (scalarHopfStateJoin hr a u B e) =
      (Fin.append (![u]) B) ∘ Fin.cast (by omega) := by
  simp [twoRestartNormalVector]

@[simp] theorem twoRestartNormalVector_zero
    {r : ℕ} (hr : 2 ≤ r) (z : Fin (r + 3) → ℝ) :
    twoRestartNormalVector hr z
        (twoRestartNormalUIndex hr) = scalarHopfStateU z := by
  simp only [twoRestartNormalVector, Function.comp_apply]
  rw [show Fin.cast (by omega : r = 1 + (r - 1))
        (twoRestartNormalUIndex hr) =
      Fin.castAdd (r - 1) (0 : Fin 1) by rfl]
  simp

@[simp] theorem twoRestartNormalVector_succ
    {r : ℕ} (hr : 2 ≤ r) (z : Fin (r + 3) → ℝ)
    (j : Fin (r - 1)) :
    twoRestartNormalVector hr z
        (twoRestartNormalBIndex hr j) = scalarHopfStateB z j := by
  simp only [twoRestartNormalVector, Function.comp_apply]
  rw [show Fin.cast (by omega : r = 1 + (r - 1))
        (twoRestartNormalBIndex hr j) =
      Fin.natAdd 1 j by
        apply Fin.ext
        simp [twoRestartNormalBIndex]
        omega]
  simp

/-- The four scalar-state projections are jointly extensional. -/
theorem scalarHopfState_ext
    {r : ℕ} (hr : 2 ≤ r) {x y : Fin (r + 3) → ℝ}
    (ha : scalarHopfStateA x = scalarHopfStateA y)
    (hu : scalarHopfStateU x = scalarHopfStateU y)
    (hB : scalarHopfStateB x = scalarHopfStateB y)
    (hphi : scalarHopfStatePhi x = scalarHopfStatePhi y) : x = y := by
  funext i
  let e := spectralBlockStateEquiv (by omega : 1 ≤ r)
  let j := e.symm i
  have hij : e j = i := e.apply_symm_apply i
  calc
    x i = x (e j) := congrArg x hij.symm
    _ = y (e j) := by
      dsimp only [e]
      rcases j with (j | j) | j
      · fin_cases j
        change x (spectralBlockStateEquiv (by omega : 1 ≤ r)
          (Sum.inl (Sum.inl (0 : Fin 1)))) =
            y (spectralBlockStateEquiv (by omega : 1 ≤ r)
              (Sum.inl (Sum.inl (0 : Fin 1))))
        simp only [spectralBlockStateEquiv_recovery]
        exact ha
      · change x (spectralBlockStateEquiv (by omega : 1 ≤ r)
          (Sum.inl (Sum.inr j))) =
            y (spectralBlockStateEquiv (by omega : 1 ≤ r)
              (Sum.inl (Sum.inr j)))
        simp only [spectralBlockStateEquiv_factor]
        exact congrFun hB j
      · fin_cases j
        · change x (spectralBlockStateEquiv (by omega : 1 ≤ r)
            (Sum.inr (0 : Fin 3))) =
              y (spectralBlockStateEquiv (by omega : 1 ≤ r)
                (Sum.inr (0 : Fin 3)))
          simp only [spectralBlockStateEquiv_intrinsic]
          exact hu
        · change x (spectralBlockStateEquiv (by omega : 1 ≤ r)
            (Sum.inr (Fin.cast (by omega) (0 : Fin 2).succ))) =
              y (spectralBlockStateEquiv (by omega : 1 ≤ r)
                (Sum.inr (Fin.cast (by omega) (0 : Fin 2).succ)))
          simp only [spectralBlockStateEquiv_external]
          exact congrFun hphi 0
        · change x (spectralBlockStateEquiv (by omega : 1 ≤ r)
            (Sum.inr (Fin.cast (by omega) (1 : Fin 2).succ))) =
              y (spectralBlockStateEquiv (by omega : 1 ≤ r)
                (Sum.inr (Fin.cast (by omega) (1 : Fin 2).succ)))
          simp only [spectralBlockStateEquiv_external]
          exact congrFun hphi 1
    _ = y i := congrArg y hij

@[simp] theorem twoRestartAffineCoreWeight_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) :
    twoRestartAffineCoreWeight source q z 0 =
      twoRestartPhasePWeight source q (scalarHopfStateA z) 0 := by
  simp only [twoRestartAffineCoreWeight, Function.comp_apply]
  rw [show Fin.cast (by omega : r + 2 = (r + 1) + 1)
        (0 : Fin (r + 2)) =
      Fin.castAdd 1 (0 : Fin (r + 1)) by rfl]
  simp

@[simp] theorem twoRestartAffineCoreWeight_normal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) (j : Fin r) :
    twoRestartAffineCoreWeight source q z
        (twoRestartCoreNormalIndex j) =
      twoRestartPhasePWeight source q (scalarHopfStateA z)
          (twoRestartCoreNormalIndex j) +
        twoRestartNormalVector source.restart_ge_two z j := by
  simp only [twoRestartAffineCoreWeight, Function.comp_apply]
  rw [show Fin.cast (by omega : r + 2 = (r + 1) + 1)
        (twoRestartCoreNormalIndex j) =
      Fin.castAdd 1 j.succ by
        apply Fin.ext
        simp [twoRestartCoreNormalIndex]]
  simp only [Fin.append_left, Fin.cases_succ]
  rw [twoRestartCoreNormalIndex_eq_castSucc_succ]

@[simp] theorem twoRestartAffineCoreWeight_last
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) :
    twoRestartAffineCoreWeight source q z (Fin.last (r + 1)) =
      twoRestartPhasePWeight source q (scalarHopfStateA z)
          (Fin.last (r + 1)) -
        ∑ j, twoRestartNormalVector source.restart_ge_two z j -
        ∑ g, scalarHopfStatePhi z g := by
  simp only [twoRestartAffineCoreWeight, Function.comp_apply]
  rw [show Fin.cast (by omega : r + 2 = (r + 1) + 1)
        (Fin.last (r + 1)) = Fin.natAdd (r + 1) (0 : Fin 1) by
        apply Fin.ext
        simp]
  simp

/-- The core loses exactly the mass inserted in the two external
coordinates. -/
theorem twoRestartAffineCoreWeight_sum
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (z : Fin (r + 3) → ℝ) :
    ∑ i, twoRestartAffineCoreWeight source q z i =
      1 - ∑ g, scalarHopfStatePhi z g := by
  let phase := twoRestartPhasePWeight source q
    (scalarHopfStateA z)
  let normal := twoRestartNormalVector source.restart_ge_two z
  let external := scalarHopfStatePhi z
  have hphase : ∑ i : Fin (r + 2), phase i = 1 :=
    twoRestartPhasePWeight_sum source hq (scalarHopfStateA z)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hphase ⊢
  rw [show Fin.castSucc (0 : Fin (r + 1)) = (0 : Fin (r + 2)) by rfl]
    at hphase ⊢
  have hphase' : phase 0 +
      ∑ j : Fin r, phase (twoRestartCoreNormalIndex j) +
        phase (Fin.last (r + 1)) = 1 := by
    rw [show (∑ j : Fin r,
        phase (twoRestartCoreNormalIndex j)) =
        ∑ j : Fin r, phase (Fin.castSucc j.succ) by
      apply Finset.sum_congr rfl
      intro j hj
      rw [twoRestartCoreNormalIndex_eq_castSucc_succ]]
    exact hphase
  simp only [twoRestartAffineCoreWeight_zero,
    twoRestartAffineCoreWeight_normal,
    twoRestartAffineCoreWeight_last,
    ← twoRestartCoreNormalIndex_eq_castSucc_succ]
  change phase 0 +
      ∑ j : Fin r,
        (phase (twoRestartCoreNormalIndex j) + normal j) +
      (phase (Fin.last (r + 1)) - ∑ j, normal j - ∑ g, external g) =
    1 - ∑ g, external g
  rw [Finset.sum_add_distrib]
  linear_combination hphase'

@[simp] theorem twoRestartAffineChartToUncastWeight_external
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) (g : Fin 2) :
    twoRestartAffineChartToUncastWeight source q z
        (Fin.natAdd (r + 2) g) = scalarHopfStatePhi z g := by
  simp [twoRestartAffineChartToUncastWeight]

/-- Every reconstructed weight has total mass one. -/
theorem twoRestartAffineChartToUncastWeight_sum
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (z : Fin (r + 3) → ℝ) :
    ∑ i, twoRestartAffineChartToUncastWeight source q z i = 1 := by
  rw [show (∑ i,
      twoRestartAffineChartToUncastWeight source q z i) =
      (∑ i : Fin (r + 2), twoRestartAffineCoreWeight source q z i) +
        ∑ g : Fin 2, scalarHopfStatePhi z g by
    simp [twoRestartAffineChartToUncastWeight, Fin.sum_univ_add]]
  rw [twoRestartAffineCoreWeight_sum source hq z]
  ring

/-! ## Explicit decoding on the mass-one affine chart -/

/-- Restrict a full uncast weight to the core block. -/
def twoRestartUncastCoreWeight {r : ℕ}
    (w : TwoRestartUncastWeight r) : Fin (r + 2) → ℝ :=
  fun i ↦ w (Fin.castAdd 2 i)

/-- Restrict a full uncast weight to its two external entries. -/
def twoRestartUncastExternalWeight {r : ℕ}
    (w : TwoRestartUncastWeight r) : Fin 2 → ℝ :=
  fun g ↦ w (Fin.natAdd (r + 2) g)

@[simp] theorem twoRestartUncastCoreWeight_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) :
    twoRestartUncastCoreWeight
        (twoRestartAffineChartToUncastWeight source q z) =
      twoRestartAffineCoreWeight source q z := by
  funext i
  simp [twoRestartUncastCoreWeight,
    twoRestartAffineChartToUncastWeight]

@[simp] theorem twoRestartUncastExternalWeight_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) :
    twoRestartUncastExternalWeight
        (twoRestartAffineChartToUncastWeight source q z) =
      scalarHopfStatePhi z := by
  funext g
  exact twoRestartAffineChartToUncastWeight_external source q z g

/-- Recover the fixed-sheet coordinate from the zeroth core weight. -/
def twoRestartAffineRecoveryFromWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartUncastWeight r) : ℝ :=
  let x := source.germ.coreRoot q 0
  x - twoRestartUncastCoreWeight w 0 *
      (scalarHopfDelta source.germ.coreRoot q).derivative.eval x /
        (source.Q q).eval x

/-- At every parameter domain the pivot denominator in the
recovery formula and the corresponding nodal derivative are nonzero. -/
theorem twoRestartAffineRecovery_denominators
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) :
    (source.Q q).eval (source.germ.coreRoot q 0) ≠ 0 ∧
      (scalarHopfDelta source.germ.coreRoot q).derivative.eval
        (source.germ.coreRoot q 0) ≠ 0 := by
  let factor := twoRestartScalarFactorAt source q hq
  have hproduct := factor.coreRoot_product_eq_C0
    source.restart_ge_two (0 : Fin (r + 2))
  have hQ : factor.Q.eval
      (factor.coreRoot source.restart_ge_two 0) ≠ 0 := by
    have hmul : factor.P.eval
          (factor.coreRoot source.restart_ge_two 0) *
        factor.Q.eval (factor.coreRoot source.restart_ge_two 0) ≠ 0 := by
      rw [hproduct]
      exact factor.C0_pos.ne'
    exact (mul_ne_zero_iff.mp hmul).2
  have hnodalWeight :
      Lagrange.nodalWeight Finset.univ
          (factor.coreRoot source.restart_ge_two) (0 : Fin (r + 2)) ≠ 0 :=
    Lagrange.nodalWeight_ne_zero
      (factor.coreRoot_injective source.restart_ge_two).injOn
      (Finset.mem_univ 0)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (s := Finset.univ) (v := factor.coreRoot source.restart_ge_two)
      (i := (0 : Fin (r + 2))) (Finset.mem_univ 0)] at hnodalWeight
  have hDelta : (factor.delta source.restart_ge_two).derivative.eval
      (factor.coreRoot source.restart_ge_two 0) ≠ 0 := by
    rw [factor.delta_eq_nodal source.restart_ge_two]
    intro hzero
    rw [hzero, inv_zero] at hnodalWeight
    exact hnodalWeight rfl
  constructor
  · have hQ' := hQ
    change (source.Q q).eval
      ((twoRestartScalarFactorAt source q hq).coreRoot
        source.restart_ge_two 0) ≠ 0 at hQ'
    rw [twoRestartScalarFactorAt_coreRoot source hq 0] at hQ'
    exact hQ'
  · rw [← twoRestartScalarFactorAt_delta source hq,
      ← twoRestartScalarFactorAt_coreRoot source hq 0]
    exact hDelta

theorem twoRestartAffineRecovery_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (z : Fin (r + 3) → ℝ) :
    twoRestartAffineRecoveryFromWeight source q
        (twoRestartAffineChartToUncastWeight source q z) =
      scalarHopfStateA z := by
  obtain ⟨hQ, hDelta⟩ :=
    twoRestartAffineRecovery_denominators source hq
  rw [twoRestartAffineRecoveryFromWeight]
  rw [show twoRestartUncastCoreWeight
      (twoRestartAffineChartToUncastWeight source q z) 0 =
        twoRestartPhasePWeight source q (scalarHopfStateA z) 0 by
    rw [twoRestartUncastCoreWeight_chartToWeight]
    exact twoRestartAffineCoreWeight_zero source q z]
  simp only [twoRestartPhasePWeight, scalarHopfPhaseWeightP]
  field_simp [hQ, hDelta]
  ring

/-- The recovery formula is also a right inverse: rebuilding its pivot
phase weight recovers the original zeroth core entry. -/
theorem twoRestartPhasePWeight_recoveryFromWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (w : TwoRestartUncastWeight r) :
    twoRestartPhasePWeight source q
        (twoRestartAffineRecoveryFromWeight source q w) 0 =
      twoRestartUncastCoreWeight w 0 := by
  obtain ⟨hQ, hDelta⟩ :=
    twoRestartAffineRecovery_denominators source hq
  simp only [twoRestartPhasePWeight, scalarHopfPhaseWeightP,
    twoRestartAffineRecoveryFromWeight]
  field_simp [hQ, hDelta]
  ring

/-- Recover the `r` affine core-normal entries after recovering `a`. -/
def twoRestartAffineNormalFromWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartUncastWeight r) : Fin r → ℝ :=
  fun j ↦ twoRestartUncastCoreWeight w
      (twoRestartCoreNormalIndex j) -
    twoRestartPhasePWeight source q
      (twoRestartAffineRecoveryFromWeight source q w)
      (twoRestartCoreNormalIndex j)

theorem twoRestartAffineNormal_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (z : Fin (r + 3) → ℝ) :
    twoRestartAffineNormalFromWeight source q
        (twoRestartAffineChartToUncastWeight source q z) =
      twoRestartNormalVector source.restart_ge_two z := by
  funext j
  unfold twoRestartAffineNormalFromWeight
  rw [twoRestartAffineRecovery_chartToWeight source hq z]
  rw [twoRestartUncastCoreWeight_chartToWeight]
  rw [twoRestartAffineCoreWeight_normal]
  ring

/-- Packing an arbitrary `r`-vector as `(u,B)` and reading it back gives
the same vector. -/
theorem twoRestartNormalVector_stateJoin_of_normal
    {r : ℕ} (hr : 2 ≤ r) (a : ℝ) (normal : Fin r → ℝ)
    (e : Fin 2 → ℝ) :
    twoRestartNormalVector hr
        (scalarHopfStateJoin hr a
          (normal (twoRestartNormalUIndex hr))
          (fun j ↦ normal (twoRestartNormalBIndex hr j)) e) =
      normal := by
  rw [twoRestartNormalVector_stateJoin]
  funext i
  let k : Fin (1 + (r - 1)) := Fin.cast (by omega) i
  have hi : i = Fin.cast (by omega : 1 + (r - 1) = r) k := by
    apply Fin.ext
    rfl
  rw [hi]
  change (Fin.append
      ![normal (twoRestartNormalUIndex hr)]
      (fun j ↦ normal (twoRestartNormalBIndex hr j))) k =
    normal (Fin.cast (by omega : 1 + (r - 1) = r) k)
  refine Fin.addCases ?_ (fun j ↦ ?_) k
  · intro i
    fin_cases i
    simp only [Fin.append_left]
    congr 1
  · simp only [Fin.append_right]
    congr 1
    apply Fin.ext
    simp [twoRestartNormalBIndex]
    omega

/-- Decode the recovery coordinate, the `r` affine normal coordinates, and
the two external entries. -/
def twoRestartAffineUncastWeightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartUncastWeight r) :
    Fin (r + 3) → ℝ :=
  let normal := twoRestartAffineNormalFromWeight source q w
  scalarHopfStateJoin source.restart_ge_two
    (twoRestartAffineRecoveryFromWeight source q w)
    (normal (twoRestartNormalUIndex source.restart_ge_two))
    (fun j ↦ normal
      (twoRestartNormalBIndex source.restart_ge_two j))
    (twoRestartUncastExternalWeight w)

@[simp] theorem twoRestartAffineUncastWeightToChart_a
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartUncastWeight r) :
    scalarHopfStateA
        (twoRestartAffineUncastWeightToChart source q w) =
      twoRestartAffineRecoveryFromWeight source q w := by
  simp [twoRestartAffineUncastWeightToChart]

@[simp] theorem twoRestartAffineUncastWeightToChart_normal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartUncastWeight r) :
    twoRestartNormalVector source.restart_ge_two
        (twoRestartAffineUncastWeightToChart source q w) =
      twoRestartAffineNormalFromWeight source q w := by
  unfold twoRestartAffineUncastWeightToChart
  exact twoRestartNormalVector_stateJoin_of_normal
    source.restart_ge_two _ _ _

@[simp] theorem twoRestartAffineUncastWeightToChart_external
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartUncastWeight r) :
    scalarHopfStatePhi
        (twoRestartAffineUncastWeightToChart source q w) =
      twoRestartUncastExternalWeight w := by
  simp [twoRestartAffineUncastWeightToChart]

/-- The explicit affine decoder is a left inverse of reconstruction at every
parameter domain. -/
theorem twoRestartAffineUncastWeightToChart_chartToWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (z : Fin (r + 3) → ℝ) :
    twoRestartAffineUncastWeightToChart source q
        (twoRestartAffineChartToUncastWeight source q z) = z := by
  let w := twoRestartAffineChartToUncastWeight source q z
  have hrecovery := twoRestartAffineRecovery_chartToWeight source hq z
  have hnormal := twoRestartAffineNormal_chartToWeight source hq z
  have hexternal :=
    twoRestartUncastExternalWeight_chartToWeight source q z
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartAffineUncastWeightToChart, w, hrecovery]
  · simpa [twoRestartAffineUncastWeightToChart, w, hrecovery,
      hnormal] using congrFun hnormal
        (twoRestartNormalUIndex source.restart_ge_two)
  · funext j
    simpa [twoRestartAffineUncastWeightToChart, w, hrecovery,
      hnormal] using congrFun hnormal
        (twoRestartNormalBIndex source.restart_ge_two j)
  · simp [twoRestartAffineUncastWeightToChart, w, hrecovery,
      hnormal, hexternal]

/-- Re-encoding the decoded zeroth core coordinate gives the original
pivot weight. -/
theorem twoRestartAffineCoreWeight_weightToChart_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (w : TwoRestartUncastWeight r) :
    twoRestartAffineCoreWeight source q
        (twoRestartAffineUncastWeightToChart source q w) 0 =
      twoRestartUncastCoreWeight w 0 := by
  rw [twoRestartAffineCoreWeight_zero,
    twoRestartAffineUncastWeightToChart_a]
  exact twoRestartPhasePWeight_recoveryFromWeight source hq w

/-- Re-encoding any of the `r` affine normal coordinates gives the
corresponding original core entry. -/
theorem twoRestartAffineCoreWeight_weightToChart_normal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (w : TwoRestartUncastWeight r) (j : Fin r) :
    twoRestartAffineCoreWeight source q
        (twoRestartAffineUncastWeightToChart source q w)
        (twoRestartCoreNormalIndex j) =
      twoRestartUncastCoreWeight w
        (twoRestartCoreNormalIndex j) := by
  rw [twoRestartAffineCoreWeight_normal,
    twoRestartAffineUncastWeightToChart_a,
    twoRestartAffineUncastWeightToChart_normal]
  unfold twoRestartAffineNormalFromWeight
  ring

/-- On the mass-one hyperplane the affine encoder is also a right inverse
of its decoder. -/
theorem twoRestartAffineChartToUncastWeight_weightToChart
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {w : TwoRestartUncastWeight r} (hw : ∑ i, w i = 1) :
    twoRestartAffineChartToUncastWeight source q
        (twoRestartAffineUncastWeightToChart source q w) = w := by
  let z := twoRestartAffineUncastWeightToChart source q w
  let coreOut := twoRestartAffineCoreWeight source q z
  let coreIn := twoRestartUncastCoreWeight w
  let external := twoRestartUncastExternalWeight w
  have hzero : coreOut 0 = coreIn 0 := by
    exact twoRestartAffineCoreWeight_weightToChart_zero source hq w
  have hnormal (j : Fin r) :
      coreOut (twoRestartCoreNormalIndex j) =
        coreIn (twoRestartCoreNormalIndex j) := by
    exact twoRestartAffineCoreWeight_weightToChart_normal source hq w j
  have hprefix (i : Fin (r + 1)) :
      coreOut i.castSucc = coreIn i.castSucc := by
    refine Fin.cases ?_ (fun j : Fin r ↦ ?_) i
    · simpa using hzero
    · rw [← twoRestartCoreNormalIndex_eq_castSucc_succ]
      exact hnormal j
  have hcoreInSum : ∑ i, coreIn i = 1 - ∑ g, external g := by
    have hsplit : (∑ i, w i) =
        (∑ i : Fin (r + 2), coreIn i) + ∑ g : Fin 2, external g := by
      simp [coreIn, external, twoRestartUncastCoreWeight,
        twoRestartUncastExternalWeight, Fin.sum_univ_add]
    linarith
  have hcoreOutSum : ∑ i, coreOut i = 1 - ∑ g, external g := by
    have h := twoRestartAffineCoreWeight_sum source hq z
    rw [twoRestartAffineUncastWeightToChart_external] at h
    exact h
  have hlast : coreOut (Fin.last (r + 1)) =
      coreIn (Fin.last (r + 1)) := by
    rw [Fin.sum_univ_castSucc] at hcoreInSum hcoreOutSum
    have hprefixSum : (∑ i : Fin (r + 1), coreOut i.castSucc) =
        ∑ i : Fin (r + 1), coreIn i.castSucc := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hprefix i
    linarith
  funext i
  refine Fin.addCases (fun k ↦ ?_) (fun g ↦ ?_) i
  · simp only [twoRestartAffineChartToUncastWeight, Fin.append_left]
    change coreOut k = coreIn k
    refine Fin.lastCases hlast (fun j ↦ hprefix j) k
  · simp only [twoRestartAffineChartToUncastWeight, Fin.append_right]
    change scalarHopfStatePhi z g = external g
    exact congrFun
      (twoRestartAffineUncastWeightToChart_external source q w) g

/-! ## Exact-map covariance in the affine chart -/

/-- The two-block map on the uncast `core ++ external` spectrum. -/
def twoRestartExactUncastSquaredWeightReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (w : TwoRestartUncastWeight r) :
    TwoRestartUncastWeight r :=
  generalSquaredWeightMap r (source.uncastSpectrumAt q)
    (generalSquaredWeightMap r (source.uncastSpectrumAt q) w)

/-- Once the outgoing normalization energy is nonzero, decoding and
re-encoding the exact return is exactly the identity. This is the
local covariance law required from the physical chart; later positivity and
factor-margin estimates discharge the displayed energy hypothesis. -/
theorem twoRestartAffineExactReturn_coordinate_covariance
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (z : Fin (r + 3) → ℝ)
    (henergy :
      canonicalResidualEnergy r (source.uncastSpectrumAt q)
        (generalSquaredWeightMap r (source.uncastSpectrumAt q)
          (twoRestartAffineChartToUncastWeight source q z)) ≠ 0) :
    twoRestartAffineChartToUncastWeight source q
        (twoRestartAffineUncastWeightToChart source q
          (twoRestartExactUncastSquaredWeightReturn source q
            (twoRestartAffineChartToUncastWeight source q z))) =
      twoRestartExactUncastSquaredWeightReturn source q
        (twoRestartAffineChartToUncastWeight source q z) := by
  apply twoRestartAffineChartToUncastWeight_weightToChart source hq
  exact generalSquaredWeightMap_sum henergy

end

end ProofProject
