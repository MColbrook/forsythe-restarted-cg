module

public import ProofProject.Definitions

@[expose] public section


/-!
# Basic lemmas

Elementary facts about the explicit Euclidean norm and convergence relation
used by the specified statements. This module is and is not imported
by `Challenge.lean`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

theorem dotProduct_self_nonneg {n : ℕ} (x : RealVector n) :
    0 ≤ dotProduct x x := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

theorem euclideanNorm_nonneg {n : ℕ} (x : RealVector n) :
    0 ≤ euclideanNorm x := by
  exact Real.sqrt_nonneg _

theorem euclideanNorm_sq {n : ℕ} (x : RealVector n) :
    euclideanNorm x ^ 2 = dotProduct x x := by
  exact Real.sq_sqrt (dotProduct_self_nonneg x)

theorem euclideanNorm_eq_euclideanSpaceNorm {n : ℕ} (x : RealVector n) :
    euclideanNorm x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [euclideanNorm, dotProduct, Real.norm_eq_abs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    x i * x i = x i ^ 2 := (pow_two _).symm
    _ = |x i| ^ 2 := (sq_abs _).symm

theorem euclideanNorm_eq_zero_iff {n : ℕ} (x : RealVector n) :
    euclideanNorm x = 0 ↔ x = 0 := by
  rw [euclideanNorm_eq_euclideanSpaceNorm, norm_eq_zero, WithLp.toLp_eq_zero]

theorem euclideanNorm_pos_iff {n : ℕ} (x : RealVector n) :
    0 < euclideanNorm x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    subst x
    simpa [euclideanNorm] using h
  · intro hx
    rw [euclideanNorm_eq_euclideanSpaceNorm, norm_pos_iff]
    intro hzero
    apply hx
    apply WithLp.toLp_injective 2
    simpa using hzero

theorem euclideanNorm_neg {n : ℕ} (x : RealVector n) :
    euclideanNorm (-x) = euclideanNorm x := by
  simp only [euclideanNorm, dotProduct, Pi.neg_apply, neg_mul_neg]

theorem euclideanNorm_smul {n : ℕ} (a : ℝ) (x : RealVector n) :
    euclideanNorm (a • x) = |a| * euclideanNorm x := by
  rw [euclideanNorm_eq_euclideanSpaceNorm, euclideanNorm_eq_euclideanSpaceNorm]
  simpa only [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem euclideanNorm_normalized {n : ℕ} {x : RealVector n} (hx : x ≠ 0) :
    euclideanNorm ((euclideanNorm x)⁻¹ • x) = 1 := by
  rw [euclideanNorm_smul, abs_inv, abs_of_nonneg (euclideanNorm_nonneg x),
    inv_mul_cancel₀ ((euclideanNorm_pos_iff x).2 hx).ne']

theorem normalizedResidual_unit {n : ℕ} {A : RealMatrix n} {b x : RealVector n}
    (h : residual A b x ≠ 0) :
    euclideanNorm (normalizedResidual A b x) = 1 := by
  exact euclideanNorm_normalized h

theorem convergesInEuclideanNorm_iff_tendsto {n : ℕ}
    (u : ℕ → RealVector n) (y : RealVector n) :
    ConvergesInEuclideanNorm u y ↔
      Filter.Tendsto (fun k ↦ WithLp.toLp 2 (u k)) Filter.atTop
        (nhds (WithLp.toLp 2 y)) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨K, hK⟩ := h ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    simpa [dist_eq_norm, ← WithLp.toLp_sub, ← euclideanNorm_eq_euclideanSpaceNorm] using
      hK k hk
  · intro h ε hε
    obtain ⟨K, hK⟩ := h ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    simpa [dist_eq_norm, ← WithLp.toLp_sub, ← euclideanNorm_eq_euclideanSpaceNorm] using hK k hk

end

end ProofProject
