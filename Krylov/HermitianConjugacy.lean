module
public import ProofProject.CGAlgebra
public import Mathlib

/-! # The square-root change of residual variables on a real SPD system

The affine Krylov space and its minimisation rule are those of Colbrook, Stepaniants and
Townsend. CG minimises the energy norm of the error and GMRES and MINRES minimise the
Euclidean norm of the residual.
-/
@[expose] public section
noncomputable section

open ProofProject
open scoped MatrixOrder

namespace ForsytheKrylov.Hermitian

variable {n s : ℕ} {A S : RealMatrix n}

/-- Exact restarted Euclidean minimum residual iteration on a real matrix. -/
def IsRestartedMR (s : ℕ) (A : RealMatrix n) (b x₀ : RealVector n)
    (x : ℕ → RealVector n) : Prop :=
  x 0 = x₀ ∧ ∀ k, residual A b (x k) ≠ 0 →
    IsUniqueMinimizerOn (fun z ↦ euclideanNorm (residual A b z))
      (affineKrylovSpace s A (residual A b (x k)) (x k)) (x (k+1))

private theorem commute_residual (hc : Commute S A) (b x : RealVector n) :
    residual A (S.mulVec b) (S.mulVec x) = S.mulVec (residual A b x) := by
  simp only [ProofProject.residual, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hc.eq]

private theorem commute_krylov (hc : Commute S A) (r : RealVector n) (c : Fin s → ℝ) :
    krylovCombination s A (S.mulVec r) c = S.mulVec (krylovCombination s A r c) := by
  simp only [krylovCombination, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(hc.pow_right (j : ℕ)).eq]

private theorem equiv_affine (hc : Commute S A) (hinj : Function.Injective S.mulVec)
    (r x z : RealVector n) :
    S.mulVec z ∈ affineKrylovSpace s A (S.mulVec r) (S.mulVec x) ↔
      z ∈ affineKrylovSpace s A r x := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, hinj (by simpa [Matrix.mulVec_add, ← commute_krylov hc] using h)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Matrix.mulVec_add, commute_krylov hc]⟩

private theorem surjective_mulVec (hS : IsUnit S) : Function.Surjective S.mulVec := by
  obtain ⟨u, rfl⟩ := hS
  intro x
  refine ⟨((u⁻¹ : (RealMatrix n)ˣ) : RealMatrix n).mulVec x, ?_⟩
  simp [Matrix.mulVec_mulVec]

private theorem squareRoot_unit (hA : A.PosDef) : IsUnit (CFC.sqrt A) :=
  (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [CFC.sq_sqrt A hA.posSemidef.nonneg]; exact hA.isUnit)

private theorem squareRoot_commute (hA : A.PosDef) : Commute (CFC.sqrt A) A := by
  have h := (Commute.refl (CFC.sqrt A)).pow_right 2
  rwa [CFC.sq_sqrt A hA.posSemidef.nonneg] at h

theorem squareRoot_residual (hA : A.PosDef) (b x : RealVector n) :
    residual A ((CFC.sqrt A).mulVec b) ((CFC.sqrt A).mulVec x) =
      (CFC.sqrt A).mulVec (residual A b x) :=
  commute_residual (squareRoot_commute hA) b x

/-- Equality of the two objectives at every candidate iterate. -/
theorem squareRoot_objective (hA : A.PosDef) (b x : RealVector n) :
    errorANorm A ((CFC.sqrt A).mulVec b) ((CFC.sqrt A).mulVec x) =
      euclideanNorm (residual A b x) := by
  let S := CFC.sqrt A
  let e := exactSolution A (S.mulVec b) - S.mulVec x
  have hs : S*S = A := by simpa [S, sq] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hsym : S.IsSymm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm
  have he : S.mulVec e = residual A b x := by
    apply Matrix.mulVec_injective_of_isUnit (squareRoot_unit hA)
    change S.mulVec (S.mulVec e) = S.mulVec (residual A b x)
    rw [Matrix.mulVec_mulVec, hs, ← commute_residual (squareRoot_commute hA)]
    exact (residual_eq_mulVec_error hA _ _).symm
  change Real.sqrt (dotProduct e (A.mulVec e)) = Real.sqrt _
  apply congrArg Real.sqrt
  rw [← hs, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hsym.eq, he, hs]

/-- The transformed CG iterates are exactly the minimum residual iterates.
The implication in each direction includes the uniqueness of the minimizer.
The trajectory predicates apply the restart condition through termination. -/
theorem squareRoot_trajectory (hA : A.PosDef) (s : ℕ) (b x₀ : RealVector n)
    (x : ℕ → RealVector n) :
    IsRestartedCGTrajectory s A ((CFC.sqrt A).mulVec b) ((CFC.sqrt A).mulVec x₀)
        (fun k ↦ (CFC.sqrt A).mulVec (x k)) ↔ IsRestartedMR s A b x₀ x := by
  let S := CFC.sqrt A
  have hinj := Matrix.mulVec_injective_of_isUnit (squareRoot_unit hA)
  have hsur := surjective_mulVec (squareRoot_unit hA)
  have hres := commute_residual (squareRoot_commute hA) b
  have mem (k : ℕ) (z : RealVector n) :
      S.mulVec z ∈ affineKrylovSpace s A (residual A (S.mulVec b) (S.mulVec (x k))) (S.mulVec (x k)) ↔
        z ∈ affineKrylovSpace s A (residual A b (x k)) (x k) := by
    rw [hres]
    exact equiv_affine (squareRoot_commute hA) hinj _ _ _
  have hne (k : ℕ) : residual A (S.mulVec b) (S.mulVec (x k)) ≠ 0 ↔
      residual A b (x k) ≠ 0 := by
    rw [hres]
    exact not_congr ⟨fun h ↦ hinj (by simpa using h),
      fun h ↦ by rw [h]; simp⟩
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨hinj hx, fun k hk ↦ ?_⟩
    obtain ⟨hm, hmin, huniq⟩ := ht k ((hne k).2 hk)
    refine ⟨(mem k _).1 hm, fun z hz ↦ ?_, fun z hz hzmin ↦ ?_⟩
    · simpa only [S, squareRoot_objective hA] using hmin _ ((mem k z).2 hz)
    · apply hinj
      apply huniq _ ((mem k z).2 hz)
      intro u hu
      obtain ⟨v, rfl⟩ := hsur u
      simpa only [S, squareRoot_objective hA] using hzmin v ((mem k v).1 hu)
  · rintro ⟨hx, ht⟩
    refine ⟨congrArg S.mulVec hx, fun k hk ↦ ?_⟩
    obtain ⟨hm, hmin, huniq⟩ := ht k ((hne k).1 hk)
    refine ⟨(mem k _).2 hm, fun z hz ↦ ?_, fun z hz hzmin ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := hsur z
      simpa only [S, squareRoot_objective hA] using hmin v ((mem k _).1 hz)
    · obtain ⟨v, rfl⟩ := hsur z
      apply congrArg S.mulVec
      apply huniq _ ((mem k _).1 hz)
      intro w hw
      simpa only [S, squareRoot_objective hA] using hzmin _ ((mem k w).2 hw)

private def direction (v : RealVector n) : RealVector n := (euclideanNorm v)⁻¹ • v

private theorem euclidean_iff_product {u : ℕ → RealVector n} {v : RealVector n} :
    ConvergesInEuclideanNorm u v ↔ Filter.Tendsto u Filter.atTop (nhds v) := by
  rw [convergesInEuclideanNorm_iff_tendsto]
  constructor
  · intro h
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp h
  · intro h
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp h

private theorem continuous_euclideanNorm : Continuous (@euclideanNorm n) := by
  change Continuous (fun v : RealVector n ↦ Real.sqrt (∑ i, v i * v i))
  fun_prop

private theorem direction_pos_smul (v : RealVector n) {c : ℝ} (hc : 0 < c) :
    direction (c • v) = direction v := by
  simp [direction, euclideanNorm_smul, abs_of_pos hc, smul_smul, hc.ne']

/-- An invertible linear change of variables carries every limit of normalised
nonzero vectors to the correspondingly normalised image. -/
theorem transformed_direction_limit {S : RealMatrix n} (hS : IsUnit S)
    (r : ℕ → RealVector n) (hr : ∀ k, r k ≠ 0) (y : RealVector n)
    (hy : ConvergesInEuclideanNorm (fun k ↦ (euclideanNorm (r k))⁻¹ • r k) y) :
    ConvergesInEuclideanNorm
      (fun k ↦ (euclideanNorm (S.mulVec (r k)))⁻¹ • S.mulVec (r k))
      ((euclideanNorm (S.mulVec y))⁻¹ • S.mulVec y) := by
  have hc := euclidean_iff_product.mp hy
  have hyn : euclideanNorm y = 1 := by
    have ht := continuous_euclideanNorm.continuousAt.tendsto.comp hc
    exact tendsto_nhds_unique ht (by
      simpa only [Function.comp_def, euclideanNorm_normalized (hr _)] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1)))
  have hSy : S.mulVec y ≠ 0 := by
    intro h
    have hz : y = 0 := Matrix.mulVec_injective_of_isUnit hS (by simpa using h)
    simp [hz, euclideanNorm] at hyn
  have hcont : Continuous S.mulVec := by
    change Continuous (fun v : RealVector n ↦ fun i ↦ ∑ j, S i j * v j)
    fun_prop
  have hd : ContinuousAt (fun v ↦ direction (S.mulVec v)) y := by
    exact ((continuous_euclideanNorm.comp hcont).continuousAt.inv₀
      ((euclideanNorm_pos_iff _).2 hSy).ne').smul hcont.continuousAt
  apply euclidean_iff_product.mpr
  apply (hd.tendsto.comp hc).congr'
  exact Filter.Eventually.of_forall fun k ↦ by
    change direction (S.mulVec ((euclideanNorm (r k))⁻¹ • r k)) = direction (S.mulVec (r k))
    rw [Matrix.mulVec_smul, direction_pos_smul _ (inv_pos.mpr ((euclideanNorm_pos_iff _).2 (hr k)))]

/-- A nonterminating CG witness with nonconvergent even residual directions
transfers to Euclidean minimum residual iteration on the very same matrix. -/
theorem mr_witness_of_cg (hA : A.PosDef) (s : ℕ) (b x₀ : RealVector n)
    (x : ℕ → RealVector n) (hcg : IsRestartedCGTrajectory s A b x₀ x)
    (hinf : NeverTerminates A b x)
    (hnc : ¬ ∃ y, ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) y) :
    ∃ (b' z₀ : RealVector n) (z : ℕ → RealVector n), IsRestartedMR s A b' z₀ z ∧
      NeverTerminates A b' z ∧ ¬ ∃ y,
        ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b' (z (2*k))) y := by
  let S := CFC.sqrt A
  have hs := surjective_mulVec (squareRoot_unit hA)
  obtain ⟨b', hb'⟩ := hs b
  choose z hz using fun k ↦ hs (x k)
  have hx : (fun k ↦ S.mulVec (z k)) = x := funext hz
  have h0 : S.mulVec (z 0) = x₀ := (hz 0).trans hcg.1
  refine ⟨b', z 0, z, (squareRoot_trajectory hA _ _ _ _).mp ?_, ?_⟩
  · change IsRestartedCGTrajectory s A (S.mulVec b') (S.mulVec (z 0)) (fun k ↦ S.mulVec (z k))
    rwa [hx, h0, hb']
  have he (k : ℕ) : S.mulVec (residual A b' (z k)) = residual A b (x k) := by
    rw [← commute_residual (squareRoot_commute hA), hb', hz]
  have hn : NeverTerminates A b' z := by
    intro k h
    exact hinf k (by rw [← he, h, Matrix.mulVec_zero])
  refine ⟨hn, ?_⟩
  rintro ⟨y, hy⟩
  apply hnc
  have ht := transformed_direction_limit (squareRoot_unit hA)
    (fun k ↦ residual A b' (z (2*k))) (fun k ↦ hn (2*k)) y hy
  refine ⟨(euclideanNorm (S.mulVec y))⁻¹ • S.mulVec y, ?_⟩
  change ConvergesInEuclideanNorm (fun k ↦
    (euclideanNorm (S.mulVec (residual A b' (z (2*k)))))⁻¹ • S.mulVec (residual A b' (z (2*k))))
    ((euclideanNorm (S.mulVec y))⁻¹ • S.mulVec y) at ht
  simpa only [he, normalizedResidual] using ht

/-- Every positive-definite CG convergence theorem at a fixed length yields
the same conclusion, with unit parity limits, for Euclidean minimum residual
iterations at that length. -/
theorem mr_convergence_of_cg (hc : ForsytheConvergenceAt s) (hn : 1 ≤ n)
    (hA : A.PosDef) (b x₀ : RealVector n) (x : ℕ → RealVector n)
    (hmr : IsRestartedMR s A b x₀ x) :
    Terminates A b x ∨ (NeverTerminates A b x ∧ ∃ ye yo : RealVector n,
      euclideanNorm ye = 1 ∧ euclideanNorm yo = 1 ∧
      ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) ye ∧
      ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k+1))) yo) := by
  let S := CFC.sqrt A
  have ht := hc n hn A _ _ _ hA ((squareRoot_trajectory hA s b x₀ x).mpr hmr)
  have inj := Matrix.mulVec_injective_of_isUnit (squareRoot_unit hA)
  rcases ht with ⟨k, hk⟩ | ⟨hnever, ye, yo, he, ho, hec, hoc⟩
  · left
    exact ⟨k, inj (by simpa only [squareRoot_residual hA, Matrix.mulVec_zero] using hk)⟩
  · right
    have inf : NeverTerminates A b x := by
      intro k hk
      exact hnever k (by simp [squareRoot_residual hA, hk])
    obtain ⟨u, hu⟩ := squareRoot_unit hA
    let B : RealMatrix n := (u⁻¹ : (RealMatrix n)ˣ)
    have hB : IsUnit B := (u⁻¹).isUnit
    have hBS : B*S = 1 := by
      change (↑(u⁻¹) : RealMatrix n) * CFC.sqrt A = 1
      rw [← hu]; simp
    have hb (v : RealVector n) : B.mulVec (S.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, hBS, Matrix.one_mulVec]
    have transfer (ind : ℕ → ℕ) (v : RealVector n) (hv : euclideanNorm v = 1)
        (ht : ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A (S.mulVec b)
          (S.mulVec (x (ind k)))) v) :
        euclideanNorm (direction (B.mulVec v)) = 1 ∧
          ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (ind k)))
            (direction (B.mulVec v)) := by
      have hv' : B.mulVec v ≠ 0 := by
        intro H
        have hzero : v = 0 := Matrix.mulVec_injective_of_isUnit hB (by simpa using H)
        simp [hzero, euclideanNorm] at hv
      refine ⟨euclideanNorm_normalized hv', ?_⟩
      let r := fun k ↦ S.mulVec (residual A b (x (ind k)))
      have hr (k : ℕ) : r k ≠ 0 := by
        intro h
        exact inf (ind k) (inj (by simpa [r, S] using h))
      have hz : ConvergesInEuclideanNorm (fun k ↦ (euclideanNorm (r k))⁻¹ • r k) v := by
        simpa only [normalizedResidual, S, r, squareRoot_residual hA] using ht
      have lim := transformed_direction_limit hB r hr v hz
      simpa only [r, hb, normalizedResidual, direction] using lim
    have re := transfer (fun k ↦ 2*k) ye he hec
    have ro := transfer (fun k ↦ 2*k+1) yo ho hoc
    exact ⟨inf, _, _, re.1, ro.1, re.2, ro.2⟩

end ForsytheKrylov.Hermitian
