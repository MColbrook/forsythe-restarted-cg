module

public import ProofProject.Basic

@[expose] public section


/-!
# Algebra of one exact restarted-CG block

This module isolates the finite-dimensional Hilbert-space algebra
behind the spectral reductions. In particular, it relates the specified
minimisation formulation to Galerkin orthogonality without adding anything to
the trusted statement interface.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- The bilinear form induced by a real matrix. -/
def matrixBilin {n : ℕ} (A : RealMatrix n) (u v : RealVector n) : ℝ :=
  dotProduct u (A.mulVec v)

/-- The squared energy norm. -/
def energySq {n : ℕ} (A : RealMatrix n) (u : RealVector n) : ℝ :=
  matrixBilin A u u

theorem matrixBilin_add_left {n : ℕ} (A : RealMatrix n) (u v w : RealVector n) :
    matrixBilin A (u + v) w = matrixBilin A u w + matrixBilin A v w := by
  simp [matrixBilin, add_dotProduct]

theorem matrixBilin_add_right {n : ℕ} (A : RealMatrix n) (u v w : RealVector n) :
    matrixBilin A u (v + w) = matrixBilin A u v + matrixBilin A u w := by
  simp [matrixBilin, Matrix.mulVec_add, dotProduct_add]

theorem matrixBilin_smul_left {n : ℕ} (A : RealMatrix n) (a : ℝ)
    (u v : RealVector n) :
    matrixBilin A (a • u) v = a * matrixBilin A u v := by
  simp [matrixBilin, smul_dotProduct]

theorem matrixBilin_smul_right {n : ℕ} (A : RealMatrix n) (a : ℝ)
    (u v : RealVector n) :
    matrixBilin A u (a • v) = a * matrixBilin A u v := by
  simp [matrixBilin, Matrix.mulVec_smul, dotProduct_smul]

theorem matrixBilin_neg_left {n : ℕ} (A : RealMatrix n) (u v : RealVector n) :
    matrixBilin A (-u) v = -matrixBilin A u v := by
  rw [← neg_one_smul ℝ u, matrixBilin_smul_left]
  ring

theorem matrixBilin_neg_right {n : ℕ} (A : RealMatrix n) (u v : RealVector n) :
    matrixBilin A u (-v) = -matrixBilin A u v := by
  rw [← neg_one_smul ℝ v, matrixBilin_smul_right]
  ring

theorem matrixBilin_sub_left {n : ℕ} (A : RealMatrix n) (u v w : RealVector n) :
    matrixBilin A (u - v) w = matrixBilin A u w - matrixBilin A v w := by
  simp only [sub_eq_add_neg, matrixBilin_add_left, matrixBilin_neg_left]

theorem matrixBilin_sub_right {n : ℕ} (A : RealMatrix n) (u v w : RealVector n) :
    matrixBilin A u (v - w) = matrixBilin A u v - matrixBilin A u w := by
  simp only [sub_eq_add_neg, matrixBilin_add_right, matrixBilin_neg_right]

theorem matrixBilin_comm_of_isHermitian {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (u v : RealVector n) :
    matrixBilin A u v = matrixBilin A v u := by
  have hAT : A.transpose = A := by simpa using hA.eq
  simpa only [matrixBilin, hAT] using
    (Matrix.dotProduct_transpose_mulVec A u v)

theorem energySq_nonneg {n : ℕ} {A : RealMatrix n} (hA : A.PosDef)
    (u : RealVector n) : 0 ≤ energySq A u := by
  unfold energySq matrixBilin
  simpa using hA.posSemidef.dotProduct_mulVec_nonneg u

theorem energySq_pos {n : ℕ} {A : RealMatrix n} (hA : A.PosDef)
    {u : RealVector n} (hu : u ≠ 0) : 0 < energySq A u := by
  unfold energySq matrixBilin
  simpa using hA.dotProduct_mulVec_pos hu

theorem energySq_eq_zero_iff {n : ℕ} {A : RealMatrix n} (hA : A.PosDef)
    (u : RealVector n) : energySq A u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    exact (ne_of_gt (energySq_pos hA hu)) h
  · rintro rfl
    simp [energySq, matrixBilin]

theorem energySq_sub_smul {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (e v : RealVector n) (t : ℝ) :
    energySq A (e - t • v) =
      energySq A e - 2 * t * matrixBilin A e v + t ^ 2 * energySq A v := by
  simp only [energySq, matrixBilin_sub_left, matrixBilin_sub_right,
    matrixBilin_smul_left, matrixBilin_smul_right]
  rw [matrixBilin_comm_of_isHermitian hA v e]
  ring

theorem posDef_mulVec_exactSolution {n : ℕ} {A : RealMatrix n}
    (hA : A.PosDef) (b : RealVector n) :
    A.mulVec (exactSolution A b) = b := by
  classical
  let _ := hA.isUnit.invertible
  rw [exactSolution, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
    Matrix.one_mulVec]

theorem residual_eq_mulVec_error {n : ℕ} {A : RealMatrix n}
    (hA : A.PosDef) (b x : RealVector n) :
    residual A b x = A.mulVec (exactSolution A b - x) := by
  rw [residual, Matrix.mulVec_sub, posDef_mulVec_exactSolution hA]

theorem errorANorm_sq {n : ℕ} {A : RealMatrix n} (hA : A.PosDef)
    (b x : RealVector n) :
    errorANorm A b x ^ 2 = energySq A (exactSolution A b - x) := by
  unfold errorANorm energySq matrixBilin
  exact Real.sq_sqrt (energySq_nonneg hA _)

theorem errorANorm_nonneg {n : ℕ} (A : RealMatrix n) (b x : RealVector n) :
    0 ≤ errorANorm A b x := by
  exact Real.sqrt_nonneg _

theorem errorANorm_eq_zero_iff {n : ℕ} {A : RealMatrix n} (hA : A.PosDef)
    (b x : RealVector n) : errorANorm A b x = 0 ↔ x = exactSolution A b := by
  rw [← sq_eq_zero_iff, errorANorm_sq hA, energySq_eq_zero_iff hA, sub_eq_zero]
  exact eq_comm

/-- The coefficient-to-Krylov-vector map as a linear map. -/
def krylovCombinationLinear {n : ℕ} (s : ℕ) (A : RealMatrix n)
    (r : RealVector n) : (Fin s → ℝ) →ₗ[ℝ] RealVector n where
  toFun := krylovCombination s A r
  map_add' c d := by
    simp only [krylovCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [krylovCombination, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_smul, Finset.smul_sum]

@[simp]
theorem krylovCombinationLinear_apply {n : ℕ} (s : ℕ) (A : RealMatrix n)
    (r : RealVector n) (c : Fin s → ℝ) :
    krylovCombinationLinear s A r c = krylovCombination s A r c := rfl

/-- The linear Krylov space underlying the specified affine definition. -/
def krylovSubmodule {n : ℕ} (s : ℕ) (A : RealMatrix n)
    (r : RealVector n) : Submodule ℝ (RealVector n) :=
  LinearMap.range (krylovCombinationLinear s A r)

theorem mem_krylovSubmodule_iff {n : ℕ} {s : ℕ} {A : RealMatrix n}
    {r v : RealVector n} :
    v ∈ krylovSubmodule s A r ↔ ∃ c : Fin s → ℝ, v = krylovCombination s A r c := by
  rw [krylovSubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by simpa using hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by simpa using hc.symm⟩

theorem mem_affineKrylovSpace_iff_sub_mem {n : ℕ} {s : ℕ}
    {A : RealMatrix n} {r x z : RealVector n} :
    z ∈ affineKrylovSpace s A r x ↔ z - x ∈ krylovSubmodule s A r := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by simp⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hc' : krylovCombination s A r c = z - x := by simpa using hc
    rw [hc']
    abel

theorem affineKrylovSpace_self_mem {n : ℕ} (s : ℕ) (A : RealMatrix n)
    (r x : RealVector n) : x ∈ affineKrylovSpace s A r x := by
  rw [mem_affineKrylovSpace_iff_sub_mem]
  simp

/-- Minimising the SPD energy norm on an affine subspace is equivalent to
Galerkin orthogonality.  The formulation includes uniqueness, matching the
specified trajectory relation. -/
theorem isUniqueMinimizerOn_errorANorm_affine_iff {n : ℕ} {A : RealMatrix n}
    (hA : A.PosDef) (b x y : RealVector n) (V : Submodule ℝ (RealVector n)) :
    IsUniqueMinimizerOn (errorANorm A b) {z | z - x ∈ V} y ↔
      y - x ∈ V ∧
        ∀ v ∈ V, matrixBilin A (exactSolution A b - y) v = 0 := by
  let e : RealVector n := exactSolution A b - y
  constructor
  · rintro ⟨hy, hmin, -⟩
    refine ⟨hy, ?_⟩
    intro v hv
    by_cases hv0 : v = 0
    · subst v
      simp [matrixBilin]
    let a := energySq A v
    let q := matrixBilin A e v
    have ha : 0 < a := energySq_pos hA hv0
    have hcandidate (t : ℝ) : y + t • v - x ∈ V := by
      have hsum : (y - x) + t • v ∈ V := V.add_mem hy (V.smul_mem t hv)
      convert hsum using 1 <;> abel
    have hnorm (t : ℝ) :
        errorANorm A b y ≤ errorANorm A b (y + t • v) :=
      hmin _ (hcandidate t)
    have hsquare (t : ℝ) :
        errorANorm A b y ^ 2 ≤ errorANorm A b (y + t • v) ^ 2 := by
      have hy0 := errorANorm_nonneg A b y
      have hz0 := errorANorm_nonneg A b (y + t • v)
      nlinarith [hnorm t]
    have hquad := hsquare (q / a)
    rw [errorANorm_sq hA, errorANorm_sq hA] at hquad
    have herr : exactSolution A b - (y + (q / a) • v) = e - (q / a) • v := by
      dsimp [e]
      module
    rw [herr, energySq_sub_smul hA.isHermitian] at hquad
    change energySq A e ≤
      energySq A e - 2 * (q / a) * q + (q / a) ^ 2 * a at hquad
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hid : -2 * (q / a) * q + (q / a) ^ 2 * a = -(q ^ 2 / a) := by
      field_simp [ha0]
      ring
    have hnonneg : 0 ≤ -2 * (q / a) * q + (q / a) ^ 2 * a := by
      linarith
    rw [hid] at hnonneg
    have hqdiv : q ^ 2 / a ≤ 0 := by linarith
    have hq2 : q ^ 2 ≤ 0 := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hqdiv ha.le
      rwa [div_mul_cancel₀ _ ha0] at hmul
    have hq : q = 0 := by nlinarith [sq_nonneg q]
    exact hq
  · rintro ⟨hy, hortho⟩
    have hminimal : ∀ z, z - x ∈ V → errorANorm A b y ≤ errorANorm A b z := by
      intro z hz
      let v : RealVector n := z - y
      have hv : v ∈ V := by
        dsimp [v]
        have := V.sub_mem hz hy
        convert this using 1 <;> abel
      have ho : matrixBilin A (exactSolution A b - y) v = 0 := hortho v hv
      have herr : exactSolution A b - z = (exactSolution A b - y) - v := by
        dsimp [v]
        module
      have hsquare : errorANorm A b y ^ 2 ≤ errorANorm A b z ^ 2 := by
        rw [errorANorm_sq hA, errorANorm_sq hA, herr]
        have hexpand := energySq_sub_smul hA.isHermitian
          (exactSolution A b - y) v 1
        simp only [one_smul, one_mul, one_pow] at hexpand
        rw [hexpand, ho, mul_zero, sub_zero]
        exact le_add_of_nonneg_right (energySq_nonneg hA v)
      have hy0 := errorANorm_nonneg A b y
      have hz0 := errorANorm_nonneg A b z
      nlinarith
    refine ⟨hy, hminimal, ?_⟩
    intro z hz hzmin
    have hle := hminimal z hz
    have hge := hzmin y hy
    have heq : errorANorm A b z = errorANorm A b y := le_antisymm hge hle
    let v : RealVector n := z - y
    have hv : v ∈ V := by
      dsimp [v]
      have := V.sub_mem hz hy
      convert this using 1 <;> abel
    have ho : matrixBilin A (exactSolution A b - y) v = 0 := hortho v hv
    have herr : exactSolution A b - z = (exactSolution A b - y) - v := by
      dsimp [v]
      module
    have henergy : energySq A v = 0 := by
      have hsquares : errorANorm A b z ^ 2 = errorANorm A b y ^ 2 := by rw [heq]
      rw [errorANorm_sq hA, errorANorm_sq hA, herr] at hsquares
      have hexpand := energySq_sub_smul hA.isHermitian
        (exactSolution A b - y) v 1
      simp only [one_smul, one_mul, one_pow] at hexpand
      rw [hexpand, ho, mul_zero, sub_zero] at hsquares
      linarith
    have hv0 : v = 0 := (energySq_eq_zero_iff hA v).mp henergy
    dsimp [v] at hv0
    exact sub_eq_zero.mp hv0

theorem isUniqueMinimizerOn_affineKrylovSpace_iff_galerkin {n s : ℕ}
    {A : RealMatrix n} (hA : A.PosDef) (b r x y : RealVector n) :
    IsUniqueMinimizerOn (errorANorm A b) (affineKrylovSpace s A r x) y ↔
      y ∈ affineKrylovSpace s A r x ∧
        ∀ v ∈ krylovSubmodule s A r, dotProduct (residual A b y) v = 0 := by
  have hset : affineKrylovSpace s A r x =
      {z | z - x ∈ krylovSubmodule s A r} := by
    ext z
    exact mem_affineKrylovSpace_iff_sub_mem
  rw [hset, isUniqueMinimizerOn_errorANorm_affine_iff hA]
  simp only [← mem_affineKrylovSpace_iff_sub_mem]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro _
  rw [residual_eq_mulVec_error hA, dotProduct_comm]
  rw [matrixBilin_comm_of_isHermitian hA.isHermitian]
  rfl

end

end ProofProject
