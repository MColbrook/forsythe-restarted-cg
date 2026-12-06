module

public import ProofProject.CGAlgebra

@[expose] public section


/-!
# Spectral coordinates for restarted CG

We use Mathlib's orthonormal
eigenbasis for a real Hermitian matrix and retain the orientation of every
coordinate, so the eventual conclusion concerns signed residuals rather than
only squared spectral weights.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- Coordinates in Mathlib's chosen orthonormal eigenbasis. -/
def spectralCoords {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    (x : RealVector n) : RealVector n :=
  fun i ↦ hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i

@[simp]
theorem spectralCoords_zero {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian) :
    spectralCoords hA (0 : RealVector n) = 0 := by
  ext i
  simp [spectralCoords]

theorem spectralCoords_add {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    (x y : RealVector n) :
    spectralCoords hA (x + y) = spectralCoords hA x + spectralCoords hA y := by
  ext i
  simp [spectralCoords, WithLp.toLp_add]

theorem spectralCoords_neg {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    (x : RealVector n) : spectralCoords hA (-x) = -spectralCoords hA x := by
  ext i
  simp [spectralCoords, WithLp.toLp_neg]

theorem spectralCoords_sub {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    (x y : RealVector n) :
    spectralCoords hA (x - y) = spectralCoords hA x - spectralCoords hA y := by
  simp only [sub_eq_add_neg, spectralCoords_add, spectralCoords_neg]

theorem spectralCoords_smul {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    (a : ℝ) (x : RealVector n) :
    spectralCoords hA (a • x) = a • spectralCoords hA x := by
  ext i
  simp [spectralCoords, WithLp.toLp_smul]

/-- The spectral coordinate change as a linear equivalence onto its range. -/
def spectralCoordsLinear {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian) :
    RealVector n →ₗ[ℝ] RealVector n where
  toFun := spectralCoords hA
  map_add' := spectralCoords_add hA
  map_smul' := spectralCoords_smul hA

@[simp]
theorem spectralCoordsLinear_apply {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (x : RealVector n) :
    spectralCoordsLinear hA x = spectralCoords hA x := rfl

theorem dotProduct_spectralCoords {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (x y : RealVector n) :
    dotProduct (spectralCoords hA x) (spectralCoords hA y) = dotProduct x y := by
  have hinner := hA.eigenvectorBasis.repr.inner_map_map
    (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
  change dotProduct (spectralCoords hA y) (spectralCoords hA x) =
    dotProduct y x at hinner
  simpa only [dotProduct_comm] using hinner

theorem euclideanNorm_spectralCoords {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (x : RealVector n) :
    euclideanNorm (spectralCoords hA x) = euclideanNorm x := by
  unfold euclideanNorm
  rw [dotProduct_spectralCoords hA]

theorem spectralCoords_injective {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) : Function.Injective (spectralCoords hA) := by
  intro x y hxy
  have hz : spectralCoords hA (x - y) = 0 := by
    rw [spectralCoords_sub, hxy, sub_self]
  have hn : euclideanNorm (x - y) = 0 := by
    rw [← euclideanNorm_spectralCoords hA, hz]
    simp [euclideanNorm]
  exact sub_eq_zero.mp ((euclideanNorm_eq_zero_iff _).mp hn)

theorem spectralCoords_mulVec {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (x : RealVector n) (i : Fin n) :
    spectralCoords hA (A.mulVec x) i =
      hA.eigenvalues i * spectralCoords hA x i := by
  let T := A.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [spectralCoords, spectralCoords,
    hA.eigenvectorBasis.repr_apply_apply,
    hA.eigenvectorBasis.repr_apply_apply]
  have hTx : T (WithLp.toLp 2 x) = WithLp.toLp 2 (A.mulVec x) := by
    rfl
  rw [← hTx, ← hT (hA.eigenvectorBasis i) (WithLp.toLp 2 x)]
  have heig : T (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
    apply PiLp.ext
    intro j
    simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrFun (hA.mulVec_eigenvectorBasis i) j
  rw [heig]
  simp only [real_inner_comm, inner_smul_right, inner_smul_left, conj_trivial,
    RCLike.real_smul_eq_coe_smul, star_trivial]

theorem spectralCoords_pow_mulVec {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (x : RealVector n) (j : ℕ) (i : Fin n) :
    spectralCoords hA ((A ^ j).mulVec x) i =
      hA.eigenvalues i ^ j * spectralCoords hA x i := by
  induction j generalizing x with
  | zero => simp [spectralCoords]
  | succ j ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih, spectralCoords_mulVec hA]
      ring

/-- The residual polynomial attached to a displayed Krylov correction. -/
def krylovResidualPolynomial {s : ℕ} (c : Fin s → ℝ) : Polynomial ℝ :=
  1 - ∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ ((j : ℕ) + 1)

@[simp]
theorem krylovResidualPolynomial_eval_zero {s : ℕ} (c : Fin s → ℝ) :
    (krylovResidualPolynomial c).eval 0 = 1 := by
  rw [krylovResidualPolynomial, Polynomial.eval_sub, Polynomial.eval_one]
  have hevalsum :
      Polynomial.eval 0
          (∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ ((j : ℕ) + 1)) =
        ∑ j : Fin s,
          Polynomial.eval 0 (Polynomial.C (c j) * Polynomial.X ^ ((j : ℕ) + 1)) := by
    change (Polynomial.evalRingHom 0)
        (∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ ((j : ℕ) + 1)) = _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom]
  rw [hevalsum]
  simp

theorem krylovResidualPolynomial_eval {s : ℕ} (c : Fin s → ℝ) (t : ℝ) :
    (krylovResidualPolynomial c).eval t =
      1 - ∑ j : Fin s, c j * t ^ ((j : ℕ) + 1) := by
  rw [krylovResidualPolynomial, Polynomial.eval_sub, Polynomial.eval_one]
  have hevalsum :
      Polynomial.eval t
          (∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ ((j : ℕ) + 1)) =
        ∑ j : Fin s,
          Polynomial.eval t (Polynomial.C (c j) * Polynomial.X ^ ((j : ℕ) + 1)) := by
    change (Polynomial.evalRingHom t)
        (∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ ((j : ℕ) + 1)) = _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom]
  rw [hevalsum]
  simp

theorem residual_after_krylovCorrection {n s : ℕ} {A : RealMatrix n}
    (b x r : RealVector n) (c : Fin s → ℝ) (hr : residual A b x = r) :
    residual A b (x + krylovCombination s A r c) =
      r - A.mulVec (krylovCombination s A r c) := by
  unfold residual
  rw [Matrix.mulVec_add]
  calc
    b - (A.mulVec x + A.mulVec (krylovCombination s A r c)) =
        (b - A.mulVec x) - A.mulVec (krylovCombination s A r c) := by abel
    _ = r - A.mulVec (krylovCombination s A r c) := by
      rw [← hr]
      rfl

theorem spectralCoords_residual_after_krylovCorrection {n s : ℕ}
    {A : RealMatrix n} (hA : A.IsHermitian) (b x r : RealVector n)
    (c : Fin s → ℝ) (hr : residual A b x = r) (i : Fin n) :
    spectralCoords hA (residual A b (x + krylovCombination s A r c)) i =
      (krylovResidualPolynomial c).eval (hA.eigenvalues i) *
        spectralCoords hA r i := by
  have hsum :
      spectralCoords hA (krylovCombination s A r c) =
        ∑ j : Fin s, c j • spectralCoords hA ((A ^ (j : ℕ)).mulVec r) := by
    change spectralCoordsLinear hA
        (∑ j : Fin s, c j • (A ^ (j : ℕ)).mulVec r) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, spectralCoordsLinear_apply]
  rw [residual_after_krylovCorrection b x r c hr, spectralCoords_sub,
    Pi.sub_apply, spectralCoords_mulVec hA]
  rw [hsum]
  rw [krylovResidualPolynomial_eval]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    spectralCoords_pow_mulVec hA]
  simp_rw [Finset.mul_sum]
  ring_nf
  rw [Finset.mul_sum]
  apply congrArg
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem krylovPower_mem {n s : ℕ} (A : RealMatrix n) (r : RealVector n)
    (j : Fin s) : (A ^ (j : ℕ)).mulVec r ∈ krylovSubmodule s A r := by
  classical
  rw [mem_krylovSubmodule_iff]
  refine ⟨Pi.single j 1, ?_⟩
  ext i
  simp [krylovCombination, Pi.single_apply, ite_apply, Finset.sum_ite_eq', eq_comm]

/-- A specified one-block minimiser supplies a concrete correction and the
Galerkin equations for every displayed Krylov power. -/
theorem minimizer_krylov_data {n s : ℕ} {A : RealMatrix n}
    (hA : A.PosDef) (b r x y : RealVector n)
    (hmin : IsUniqueMinimizerOn (errorANorm A b)
      (affineKrylovSpace s A r x) y) :
    ∃ c : Fin s → ℝ,
      y = x + krylovCombination s A r c ∧
      ∀ j : Fin s, dotProduct (residual A b y) ((A ^ (j : ℕ)).mulVec r) = 0 := by
  obtain ⟨hy, hgal⟩ :=
    (isUniqueMinimizerOn_affineKrylovSpace_iff_galerkin hA b r x y).mp hmin
  obtain ⟨c, hc⟩ := hy
  refine ⟨c, hc, fun j ↦ hgal _ (krylovPower_mem A r j)⟩

/-- Spectral form of one exact block, before normalising the residual. -/
theorem minimizer_spectral_block {n s : ℕ} {A : RealMatrix n}
    (hA : A.PosDef) (b r x y : RealVector n) (hr : residual A b x = r)
    (hmin : IsUniqueMinimizerOn (errorANorm A b)
      (affineKrylovSpace s A r x) y) :
    ∃ c : Fin s → ℝ,
      y = x + krylovCombination s A r c ∧
      (∀ j : Fin s,
        ∑ i : Fin n,
          spectralCoords hA.isHermitian r i ^ 2 *
            (krylovResidualPolynomial c).eval (hA.isHermitian.eigenvalues i) *
            hA.isHermitian.eigenvalues i ^ (j : ℕ) = 0) ∧
      ∀ i : Fin n,
        spectralCoords hA.isHermitian (residual A b y) i =
          (krylovResidualPolynomial c).eval (hA.isHermitian.eigenvalues i) *
            spectralCoords hA.isHermitian r i := by
  obtain ⟨c, hy, hgal⟩ := minimizer_krylov_data hA b r x y hmin
  have hmult (i : Fin n) :
      spectralCoords hA.isHermitian (residual A b y) i =
        (krylovResidualPolynomial c).eval (hA.isHermitian.eigenvalues i) *
          spectralCoords hA.isHermitian r i := by
    rw [hy]
    exact spectralCoords_residual_after_krylovCorrection
      hA.isHermitian b x r c hr i
  refine ⟨c, hy, ?_, hmult⟩
  intro j
  have hg := hgal j
  rw [← dotProduct_spectralCoords hA.isHermitian] at hg
  simp only [dotProduct, hmult, spectralCoords_pow_mulVec hA.isHermitian] at hg
  simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hg

theorem spectralCoords_normalizedResidual {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (b x : RealVector n) :
    spectralCoords hA (normalizedResidual A b x) =
      (euclideanNorm (residual A b x))⁻¹ • spectralCoords hA (residual A b x) := by
  exact spectralCoords_smul hA _ _

theorem spectralCoords_normalizedResidual_unit {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) {b x : RealVector n} (hr : residual A b x ≠ 0) :
    ∑ i : Fin n, spectralCoords hA (normalizedResidual A b x) i ^ 2 = 1 := by
  have hn := normalizedResidual_unit hr
  rw [← euclideanNorm_spectralCoords hA] at hn
  have hs := congrArg (fun z : ℝ ↦ z ^ 2) hn
  rw [euclideanNorm_sq] at hs
  simpa only [dotProduct, one_pow, pow_two, one_mul] using hs

end

end ProofProject
