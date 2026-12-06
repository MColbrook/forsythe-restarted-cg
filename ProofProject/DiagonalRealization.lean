module

public import ProofProject.Spectral

@[expose] public section


/-!
# Realising diagonal spectral polynomial orbits as restarted CG

This module supplies the algebraic bridge needed by the negative
construction. A sequence on a positive diagonal spectrum is an exact
restarted-CG trajectory as soon as each residual is obtained from the previous
one by a normalized degree-`s` residual polynomial and satisfies the `s`
Galerkin moment equations.

The result is independent of the restart-four Hopf construction.
It can be reused for any finite signed spectral orbit produced later.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- Positive diagonal entries give a positive-definite diagonal matrix. -/
theorem posDef_diagonal_of_pos {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) : (Matrix.diagonal lam).PosDef := by
  exact Matrix.posDef_diagonal_iff.mpr hlam

/-- The point whose residual for a diagonal system is the prescribed vector. -/
def diagonalPointFromResidual {n : ℕ} (lam : Fin n → ℝ)
    (b r : RealVector n) : RealVector n :=
  fun i ↦ (b i - r i) / lam i

/-- Positive diagonal entries make `diagonalPointFromResidual` an exact
right-inverse of the residual map. -/
theorem residual_diagonalPointFromResidual {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (b r : RealVector n) :
    residual (Matrix.diagonal lam) b (diagonalPointFromResidual lam b r) = r := by
  ext i
  simp only [residual, Pi.sub_apply, Matrix.mulVec_diagonal,
    diagonalPointFromResidual]
  rw [mul_div_cancel₀ _ (ne_of_gt (hlam i))]
  ring

/-- A normalized residual polynomial acting coordinatewise on a positive
diagonal spectrum produces precisely the Krylov correction encoded by its
coefficients. -/
theorem diagonal_residual_polynomial_forces_krylov_correction
    {n s : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (b x y : RealVector n) (c : Fin s → ℝ)
    (hstep : ∀ i,
      residual (Matrix.diagonal lam) b y i =
        (krylovResidualPolynomial c).eval (lam i) *
          residual (Matrix.diagonal lam) b x i) :
    y = x + krylovCombination s (Matrix.diagonal lam)
      (residual (Matrix.diagonal lam) b x) c := by
  let A : RealMatrix n := Matrix.diagonal lam
  let r : RealVector n := residual A b x
  let z : RealVector n := x + krylovCombination s A r c
  have hzstep : ∀ i,
      residual A b z i =
        (krylovResidualPolynomial c).eval (lam i) * r i := by
    intro i
    rw [show residual A b z = r - A.mulVec (krylovCombination s A r c) by
      exact residual_after_krylovCorrection b x r c rfl]
    simp only [Pi.sub_apply]
    simp only [A, Matrix.mulVec_diagonal]
    rw [krylovResidualPolynomial_eval]
    simp only [krylovCombination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply]
    rw [Finset.mul_sum]
    calc
      r i - ∑ j, lam i * (c j * (lam i ^ (j : ℕ) * r i)) =
          r i - ∑ j, (c j * lam i ^ ((j : ℕ) + 1)) * r i := by
            apply congrArg (fun t : ℝ ↦ r i - t)
            apply Finset.sum_congr rfl
            intro j _
            rw [pow_succ]
            ring
      _ = r i - (∑ j, c j * lam i ^ ((j : ℕ) + 1)) * r i := by
            rw [Finset.sum_mul]
      _ = (1 - ∑ j, c j * lam i ^ ((j : ℕ) + 1)) * r i := by ring
  have hres : residual A b y = residual A b z := by
    ext i
    rw [hzstep i]
    simpa [A, r] using hstep i
  have hmul : A.mulVec y = A.mulVec z := by
    change b - A.mulVec y = b - A.mulVec z at hres
    exact sub_right_inj.mp hres
  have hyz : y = z :=
    (Matrix.mulVec_injective_of_isUnit
      (posDef_diagonal_of_pos hlam).isUnit) hmul
  simpa [A, r, z] using hyz

/-- One coordinatewise polynomial block satisfying the Galerkin moments is the
unique energy minimizer in the corresponding affine Krylov space. -/
theorem diagonal_polynomial_block_isUniqueMinimizer
    {n s : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (b x y : RealVector n) (c : Fin s → ℝ)
    (hstep : ∀ i,
      residual (Matrix.diagonal lam) b y i =
        (krylovResidualPolynomial c).eval (lam i) *
          residual (Matrix.diagonal lam) b x i)
    (hmom : ∀ j : Fin s,
      ∑ i : Fin n,
        residual (Matrix.diagonal lam) b y i *
          residual (Matrix.diagonal lam) b x i * lam i ^ (j : ℕ) = 0) :
    IsUniqueMinimizerOn (errorANorm (Matrix.diagonal lam) b)
      (affineKrylovSpace s (Matrix.diagonal lam)
        (residual (Matrix.diagonal lam) b x) x) y := by
  let A : RealMatrix n := Matrix.diagonal lam
  let r : RealVector n := residual A b x
  have hy : y = x + krylovCombination s A r c := by
    simpa [A, r] using
      diagonal_residual_polynomial_forces_krylov_correction hlam b x y c hstep
  rw [isUniqueMinimizerOn_affineKrylovSpace_iff_galerkin
    (posDef_diagonal_of_pos hlam)]
  constructor
  · exact ⟨c, hy⟩
  · intro v hv
    obtain ⟨d, rfl⟩ := (mem_krylovSubmodule_iff.mp hv)
    simp only [dotProduct, krylovCombination, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      (∑ i : Fin n,
          residual (Matrix.diagonal lam) b y i *
            (d j * (lam i ^ (j : ℕ) *
              residual (Matrix.diagonal lam) b x i))) =
          d j * (∑ i : Fin n,
            residual (Matrix.diagonal lam) b y i *
              residual (Matrix.diagonal lam) b x i * lam i ^ (j : ℕ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 0 := by rw [hmom j, mul_zero]

/-- A total signed spectral polynomial orbit on a positive diagonal spectrum
is an exact restarted-CG trajectory. -/
theorem isRestartedCGTrajectory_diagonal_of_polynomial_orbit
    {n s : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (b x₀ : RealVector n) (x : ℕ → RealVector n) (c : ℕ → Fin s → ℝ)
    (hx₀ : x 0 = x₀)
    (hstep : ∀ k i,
      residual (Matrix.diagonal lam) b (x (k + 1)) i =
        (krylovResidualPolynomial (c k)).eval (lam i) *
          residual (Matrix.diagonal lam) b (x k) i)
    (hmom : ∀ k (j : Fin s),
      ∑ i : Fin n,
        residual (Matrix.diagonal lam) b (x (k + 1)) i *
          residual (Matrix.diagonal lam) b (x k) i * lam i ^ (j : ℕ) = 0) :
    IsRestartedCGTrajectory s (Matrix.diagonal lam) b x₀ x := by
  refine ⟨hx₀, ?_⟩
  intro k _
  exact diagonal_polynomial_block_isUniqueMinimizer hlam b (x k) (x (k + 1))
    (c k) (hstep k) (hmom k)

/-- Any residual orbit on a positive finite diagonal spectrum satisfying the
coordinate recurrence and Galerkin moments is realized by an exact restarted
CG trajectory.  This is the direct interface for a signed spectral orbit: no
iterate sequence needs to be supplied in advance. -/
theorem exists_restartedCGTrajectory_diagonal_of_residual_polynomial_orbit
    {n s : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (b : RealVector n) (r : ℕ → RealVector n) (c : ℕ → Fin s → ℝ)
    (hstep : ∀ k i,
      r (k + 1) i =
        (krylovResidualPolynomial (c k)).eval (lam i) * r k i)
    (hmom : ∀ k (j : Fin s),
      ∑ i : Fin n, r (k + 1) i * r k i * lam i ^ (j : ℕ) = 0) :
    ∃ x : ℕ → RealVector n,
      (∀ k, residual (Matrix.diagonal lam) b (x k) = r k) ∧
      IsRestartedCGTrajectory s (Matrix.diagonal lam) b (x 0) x := by
  let x : ℕ → RealVector n := fun k ↦ diagonalPointFromResidual lam b (r k)
  have hres : ∀ k, residual (Matrix.diagonal lam) b (x k) = r k := by
    intro k
    exact residual_diagonalPointFromResidual hlam b (r k)
  refine ⟨x, hres, ?_⟩
  apply isRestartedCGTrajectory_diagonal_of_polynomial_orbit hlam b (x 0) x c rfl
  · intro k i
    rw [hres (k + 1), hres k]
    exact hstep k i
  · intro k j
    rw [hres (k + 1), hres k]
    exact hmom k j

/-- A single permanently nonzero diagonal residual coordinate suffices for
all-time nontermination. -/
theorem neverTerminates_diagonal_of_coordinate_ne_zero
    {n : ℕ} {lam : Fin n → ℝ} (b : RealVector n)
    (x : ℕ → RealVector n)
    (hactive : ∀ k, ∃ i, residual (Matrix.diagonal lam) b (x k) i ≠ 0) :
    NeverTerminates (Matrix.diagonal lam) b x := by
  intro k hk
  obtain ⟨i, hi⟩ := hactive k
  exact hi (congrFun hk i)

/-- A residual orbit with at least one active coordinate at every time is
realized by a never-terminating exact restarted-CG trajectory. -/
theorem exists_neverTerminating_restartedCGTrajectory_diagonal
    {n s : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (b : RealVector n) (r : ℕ → RealVector n) (c : ℕ → Fin s → ℝ)
    (hstep : ∀ k i,
      r (k + 1) i =
        (krylovResidualPolynomial (c k)).eval (lam i) * r k i)
    (hmom : ∀ k (j : Fin s),
      ∑ i : Fin n, r (k + 1) i * r k i * lam i ^ (j : ℕ) = 0)
    (hactive : ∀ k, ∃ i, r k i ≠ 0) :
    ∃ x : ℕ → RealVector n,
      (∀ k, residual (Matrix.diagonal lam) b (x k) = r k) ∧
      IsRestartedCGTrajectory s (Matrix.diagonal lam) b (x 0) x ∧
      NeverTerminates (Matrix.diagonal lam) b x := by
  obtain ⟨x, hres, htraj⟩ :=
    exists_restartedCGTrajectory_diagonal_of_residual_polynomial_orbit
      hlam b r c hstep hmom
  refine ⟨x, hres, htraj,
    neverTerminates_diagonal_of_coordinate_ne_zero b x ?_⟩
  intro k
  obtain ⟨i, hi⟩ := hactive k
  exact ⟨i, by simpa only [hres k] using hi⟩

end

end ProofProject
