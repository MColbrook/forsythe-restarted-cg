module

public import ProofProject.SpectralFinThreeHopfVisibility

@[expose] public section


/-!
# Physical visibility from the generic theta block

The quadratic transform `A * (A - I)` of the full generic leading
linearization projects exactly to the three-dimensional theta matrix. This
turns a full pure-Hopf pair into a rotating theta pair and makes the recovery
coordinate visible by the universal theta eigenvector.
-/

namespace ProofProject

noncomputable section

open Matrix
open scoped BigOperators

set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem weighted_theta_sum_algebra
    (d q w0 w1 : ι → ℝ) (k ell0 ell1 u b0 b1 : ℝ) :
    (k * (∑ i, d i * q i) +
        (∑ i, d i * w0 i) * ell0 +
        (∑ i, d i * w1 i) * ell1) * u +
      ((∑ i, d i * w0 i) * b0 +
        (∑ i, d i * w1 i) * b1) =
    ∑ i, d i *
      ((k * q i + w0 i * ell0 + w1 i * ell1) * u +
        w0 i * b0 + w1 i * b1) := by
  simp_rw [Finset.mul_sum]
  rw [add_mul, add_mul]
  simp_rw [Finset.sum_mul]
  repeat' rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Projection from the full reordered state `(a,B;u,phi₋,phi₊)` to the
three theta coordinates `(u,D₋B,D₊B)`. -/
def spectralGenericThetaProjection
    (D : Fin 2 → ι → ℝ)
    (x : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) : Fin 3 → ℝ :=
  ![x (Sum.inr 0),
    ∑ i, D 0 i * x (Sum.inl (Sum.inr i)),
    ∑ i, D 1 i * x (Sum.inl (Sum.inr i))]

theorem spectralGenericThetaProjection_add
    (D : Fin 2 → ι → ℝ)
    (x y : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) :
    spectralGenericThetaProjection D (x + y) =
      spectralGenericThetaProjection D x +
        spectralGenericThetaProjection D y := by
  ext j
  fin_cases j <;>
    simp [spectralGenericThetaProjection, Finset.mul_sum,
      Finset.sum_add_distrib, mul_add]

theorem spectralGenericThetaProjection_smul
    (D : Fin 2 → ι → ℝ) (c : ℝ)
    (x : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) :
    spectralGenericThetaProjection D (c • x) =
      c • spectralGenericThetaProjection D x := by
  ext j
  fin_cases j <;>
    simp [spectralGenericThetaProjection, Finset.mul_sum,
      Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro i hi
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring

theorem spectralGenericBlockJacobian_mulVec_recovery
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ)
    (x : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) :
    (spectralGenericBlockJacobian k p q ac W ell D).mulVec x
        (Sum.inl (Sum.inl 0)) =
      k * x (Sum.inr 0) := by
  simp [spectralGenericBlockJacobian,
    spectralGenericJ11, spectralGenericJ12,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_succ]

theorem spectralGenericBlockJacobian_mulVec_factor
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ)
    (x : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) (i : ι) :
    (spectralGenericBlockJacobian k p q ac W ell D).mulVec x
        (Sum.inl (Sum.inr i)) =
      q i * x (Sum.inl (Sum.inl 0)) +
        x (Sum.inl (Sum.inr i)) +
        W i 0 * x (Sum.inr 1) + W i 1 * x (Sum.inr 2) := by
  simp [spectralGenericBlockJacobian,
    spectralGenericJ11, spectralGenericJ12,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_succ]
  ring

theorem spectralGenericBlockJacobian_mulVec_intrinsic
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ)
    (x : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) :
    (spectralGenericBlockJacobian k p q ac W ell D).mulVec x
        (Sum.inr 0) =
      p * x (Sum.inl (Sum.inl 0)) + x (Sum.inr 0) +
        ac 0 * x (Sum.inr 1) + ac 1 * x (Sum.inr 2) := by
  have hleft (j : Fin 1 ⊕ ι) :
      spectralGenericBlockJacobian k p q ac W ell D
          (Sum.inr 0) (Sum.inl j) =
        spectralGenericJ21 p D 0 j := by
    rw [spectralGenericBlockJacobian,
      Matrix.fromBlocks_apply₂₁]
  have hright (j : Fin 3) :
      spectralGenericBlockJacobian k p q ac W ell D
          (Sum.inr 0) (Sum.inr j) =
        spectralGenericJ22 ac ell 0 j := by
    rw [spectralGenericBlockJacobian,
      Matrix.fromBlocks_apply₂₂]
  simp [hleft, hright, spectralGenericJ21,
    spectralGenericJ22,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_succ]
  ring

theorem spectralGenericBlockJacobian_mulVec_external
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ)
    (x : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) (h : Fin 2) :
    (spectralGenericBlockJacobian k p q ac W ell D).mulVec x
        (Sum.inr h.succ) =
      (∑ i, D h i * x (Sum.inl (Sum.inr i))) +
        ell h * x (Sum.inr 0) := by
  have hleft (g : Fin 2) (j : Fin 1 ⊕ ι) :
      spectralGenericBlockJacobian k p q ac W ell D
          (Sum.inr g.succ) (Sum.inl j) =
        spectralGenericJ21 p D g.succ j := by
    rw [spectralGenericBlockJacobian,
      Matrix.fromBlocks_apply₂₁]
  have hright (g : Fin 2) (j : Fin 3) :
      spectralGenericBlockJacobian k p q ac W ell D
          (Sum.inr g.succ) (Sum.inr j) =
        spectralGenericJ22 ac ell g.succ j := by
    rw [spectralGenericBlockJacobian,
      Matrix.fromBlocks_apply₂₂]
  have hleft0 (j : Fin 1 ⊕ ι) :
      spectralGenericBlockJacobian k p q ac W ell D
          (Sum.inr 1) (Sum.inl j) =
        spectralGenericJ21 p D 1 j := by
    simpa using hleft 0 j
  have hright0 (j : Fin 3) :
      spectralGenericBlockJacobian k p q ac W ell D
          (Sum.inr 1) (Sum.inr j) =
        spectralGenericJ22 ac ell 1 j := by
    simpa using hright 0 j
  have hleft1 (j : Fin 1 ⊕ ι) :
      spectralGenericBlockJacobian k p q ac W ell D
          (Sum.inr 2) (Sum.inl j) =
        spectralGenericJ21 p D 2 j := by
    simpa using hleft 1 j
  have hright1 (j : Fin 3) :
      spectralGenericBlockJacobian k p q ac W ell D
          (Sum.inr 2) (Sum.inr j) =
        spectralGenericJ22 ac ell 2 j := by
    simpa using hright 1 j
  fin_cases h
  · simp [hleft0, hright0, spectralGenericJ21,
      spectralGenericJ22,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_succ]
  · simp [hleft1, hright1, spectralGenericJ21,
      spectralGenericJ22,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_succ]

/-- The exact theta intertwining identity. -/
theorem spectralGenericThetaProjection_intertwines
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ)
    (x : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ) :
    (spectralGenericCriticalThetaMatrix
      k p q ac W ell D).mulVec
        (spectralGenericThetaProjection D x) =
      spectralGenericThetaProjection D
        ((spectralGenericBlockJacobian
            k p q ac W ell D).mulVec
          ((spectralGenericBlockJacobian
              k p q ac W ell D).mulVec x - x)) := by
  let A := spectralGenericBlockJacobian k p q ac W ell D
  let y := A.mulVec x - x
  have hAyRecovery := spectralGenericBlockJacobian_mulVec_recovery
    k p q ac W ell D y
  have hAyFactor (i : ι) := spectralGenericBlockJacobian_mulVec_factor
    k p q ac W ell D y i
  have hAyIntrinsic := spectralGenericBlockJacobian_mulVec_intrinsic
    k p q ac W ell D y
  have hAxRecovery := spectralGenericBlockJacobian_mulVec_recovery
    k p q ac W ell D x
  have hAxFactor (i : ι) := spectralGenericBlockJacobian_mulVec_factor
    k p q ac W ell D x i
  have hAxIntrinsic := spectralGenericBlockJacobian_mulVec_intrinsic
    k p q ac W ell D x
  have hAxExternal (h : Fin 2) :=
    spectralGenericBlockJacobian_mulVec_external
      k p q ac W ell D x h
  have hAyFactorA (i : ι) : A.mulVec y (Sum.inl (Sum.inr i)) =
      q i * y (Sum.inl (Sum.inl 0)) + y (Sum.inl (Sum.inr i)) +
        W i 0 * y (Sum.inr 1) + W i 1 * y (Sum.inr 2) := by
    simpa [A] using hAyFactor i
  have hAyIntrinsicA : A.mulVec y (Sum.inr 0) =
      p * y (Sum.inl (Sum.inl 0)) + y (Sum.inr 0) +
        ac 0 * y (Sum.inr 1) + ac 1 * y (Sum.inr 2) := by
    simpa [A] using hAyIntrinsic
  have hAxRecoveryA : A.mulVec x (Sum.inl (Sum.inl 0)) =
      k * x (Sum.inr 0) := by
    simpa [A] using hAxRecovery
  have hAxFactorA (i : ι) : A.mulVec x (Sum.inl (Sum.inr i)) =
      q i * x (Sum.inl (Sum.inl 0)) + x (Sum.inl (Sum.inr i)) +
        W i 0 * x (Sum.inr 1) + W i 1 * x (Sum.inr 2) := by
    simpa [A] using hAxFactor i
  have hAxIntrinsicA : A.mulVec x (Sum.inr 0) =
      p * x (Sum.inl (Sum.inl 0)) + x (Sum.inr 0) +
        ac 0 * x (Sum.inr 1) + ac 1 * x (Sum.inr 2) := by
    simpa [A] using hAxIntrinsic
  have hAxExternal0 : A.mulVec x (Sum.inr 1) =
      (∑ i, D 0 i * x (Sum.inl (Sum.inr i))) +
        ell 0 * x (Sum.inr 0) := by
    simpa [A] using hAxExternal 0
  have hAxExternal1 : A.mulVec x (Sum.inr 2) =
      (∑ i, D 1 i * x (Sum.inl (Sum.inr i))) +
        ell 1 * x (Sum.inr 0) := by
    simpa [A] using hAxExternal 1
  ext j
  fin_cases j
  · change
      (spectralGenericCriticalThetaMatrix
        k p q ac W ell D).mulVec
          (spectralGenericThetaProjection D x) 0 =
        A.mulVec y (Sum.inr 0)
    rw [hAyIntrinsicA]
    simp only [y, Pi.sub_apply]
    rw [hAxRecoveryA, hAxIntrinsicA, hAxExternal0, hAxExternal1]
    simp [spectralGenericCriticalThetaMatrix,
      spectralGenericThetaProjection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · change
      (spectralGenericCriticalThetaMatrix
        k p q ac W ell D).mulVec
          (spectralGenericThetaProjection D x) 1 =
        ∑ i, D 0 i * A.mulVec y (Sum.inl (Sum.inr i))
    simp_rw [hAyFactorA]
    simp only [y, Pi.sub_apply]
    simp_rw [hAxRecoveryA, hAxFactorA, hAxExternal0, hAxExternal1]
    simp [spectralGenericCriticalThetaMatrix,
      spectralGenericThetaProjection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    calc
      _ = ∑ i, D 0 i *
          ((k * q i + W i 0 * ell 0 + W i 1 * ell 1) *
              x (Sum.inr 0) +
            W i 0 * (∑ j, D 0 j * x (Sum.inl (Sum.inr j))) +
            W i 1 * (∑ j, D 1 j * x (Sum.inl (Sum.inr j)))) :=
        weighted_theta_sum_algebra
          (D 0) q (fun i ↦ W i 0) (fun i ↦ W i 1)
          k (ell 0) (ell 1) (x (Sum.inr 0))
          (∑ j, D 0 j * x (Sum.inl (Sum.inr j)))
          (∑ j, D 1 j * x (Sum.inl (Sum.inr j)))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
  · change
      (spectralGenericCriticalThetaMatrix
        k p q ac W ell D).mulVec
          (spectralGenericThetaProjection D x) 2 =
        ∑ i, D 1 i * A.mulVec y (Sum.inl (Sum.inr i))
    simp_rw [hAyFactorA]
    simp only [y, Pi.sub_apply]
    simp_rw [hAxRecoveryA, hAxFactorA, hAxExternal0, hAxExternal1]
    simp [spectralGenericCriticalThetaMatrix,
      spectralGenericThetaProjection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    calc
      _ = ∑ i, D 1 i *
          ((k * q i + W i 0 * ell 0 + W i 1 * ell 1) *
              x (Sum.inr 0) +
            W i 0 * (∑ j, D 0 j * x (Sum.inl (Sum.inr j))) +
            W i 1 * (∑ j, D 1 j * x (Sum.inl (Sum.inr j)))) :=
        weighted_theta_sum_algebra
          (D 1) q (fun i ↦ W i 0) (fun i ↦ W i 1)
          k (ell 0) (ell 1) (x (Sum.inr 0))
          (∑ j, D 0 j * x (Sum.inl (Sum.inr j)))
          (∑ j, D 1 j * x (Sum.inl (Sum.inr j)))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        ring

/-- A pure-Hopf pair for the full block projects, after changing the sign of
the second vector, to a rotating pair for theta with real part `-omega²`. -/
theorem spectralGenericThetaProjection_hopfPair
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) (omega : ℝ)
    (u v : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ)
    (hu : (spectralGenericBlockJacobian
      k p q ac W ell D).mulVec u = (-omega) • v)
    (hv : (spectralGenericBlockJacobian
      k p q ac W ell D).mulVec v = omega • u) :
    let theta := spectralGenericCriticalThetaMatrix
      k p q ac W ell D
    let tu := spectralGenericThetaProjection D u
    let tv := -spectralGenericThetaProjection D v
    theta.mulVec tu = (-omega ^ 2) • tu - omega • tv ∧
      theta.mulVec tv = omega • tu + (-omega ^ 2) • tv := by
  let A := spectralGenericBlockJacobian k p q ac W ell D
  let theta := spectralGenericCriticalThetaMatrix k p q ac W ell D
  let Tu := spectralGenericThetaProjection D u
  let Tv := spectralGenericThetaProjection D v
  have hquadU : A.mulVec (A.mulVec u - u) =
      (-omega ^ 2) • u + omega • v := by
    rw [Matrix.mulVec_sub, show A.mulVec u = (-omega) • v by
      simpa [A] using hu, Matrix.mulVec_smul,
      show A.mulVec v = omega • u by simpa [A] using hv]
    module
  have hquadV : A.mulVec (A.mulVec v - v) =
      (-omega) • u + (-omega ^ 2) • v := by
    rw [Matrix.mulVec_sub, show A.mulVec v = omega • u by
      simpa [A] using hv, Matrix.mulVec_smul,
      show A.mulVec u = (-omega) • v by simpa [A] using hu]
    module
  have hthetaU : theta.mulVec Tu =
      (-omega ^ 2) • Tu + omega • Tv := by
    calc
      theta.mulVec Tu = spectralGenericThetaProjection D
          (A.mulVec (A.mulVec u - u)) := by
        simpa [theta, Tu, A] using
          spectralGenericThetaProjection_intertwines
            k p q ac W ell D u
      _ = spectralGenericThetaProjection D
          ((-omega ^ 2) • u + omega • v) := by rw [hquadU]
      _ = (-omega ^ 2) • Tu + omega • Tv := by
        rw [spectralGenericThetaProjection_add,
          spectralGenericThetaProjection_smul,
          spectralGenericThetaProjection_smul]
  have hthetaV : theta.mulVec Tv =
      (-omega) • Tu + (-omega ^ 2) • Tv := by
    calc
      theta.mulVec Tv = spectralGenericThetaProjection D
          (A.mulVec (A.mulVec v - v)) := by
        simpa [theta, Tv, A] using
          spectralGenericThetaProjection_intertwines
            k p q ac W ell D v
      _ = spectralGenericThetaProjection D
          ((-omega) • u + (-omega ^ 2) • v) := by rw [hquadV]
      _ = (-omega) • Tu + (-omega ^ 2) • Tv := by
        rw [spectralGenericThetaProjection_add,
          spectralGenericThetaProjection_smul,
          spectralGenericThetaProjection_smul]
  change theta.mulVec Tu =
      (-omega ^ 2) • Tu - omega • (-Tv) ∧
    theta.mulVec (-Tv) = omega • Tu + (-omega ^ 2) • (-Tv)
  constructor
  · rw [hthetaU]
    module
  · rw [Matrix.mulVec_neg, hthetaV]
    module

/-- The theta projection cannot annihilate a nontrivial full pure-Hopf pair. -/
theorem spectralGenericThetaProjection_hopfPair_nonzero
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) (omega : ℝ) (homega : omega ≠ 0)
    (u v : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (spectralGenericBlockJacobian
      k p q ac W ell D).mulVec u = (-omega) • v)
    (hv : (spectralGenericBlockJacobian
      k p q ac W ell D).mulVec v = omega • u) :
    spectralGenericThetaProjection D u ≠ 0 ∨
      spectralGenericThetaProjection D v ≠ 0 := by
  by_contra hzero
  push_neg at hzero
  have huIntrinsic : u (Sum.inr 0) = 0 := by
    have h := congrFun hzero.1 (0 : Fin 3)
    simpa [spectralGenericThetaProjection] using h
  have hvIntrinsic : v (Sum.inr 0) = 0 := by
    have h := congrFun hzero.2 (0 : Fin 3)
    simpa [spectralGenericThetaProjection] using h
  have huD (g : Fin 2) :
      (∑ i, D g i * u (Sum.inl (Sum.inr i))) = 0 := by
    fin_cases g
    · have h := congrFun hzero.1 (1 : Fin 3)
      simpa [spectralGenericThetaProjection] using h
    · have h := congrFun hzero.1 (2 : Fin 3)
      simpa [spectralGenericThetaProjection] using h
  have hvD (g : Fin 2) :
      (∑ i, D g i * v (Sum.inl (Sum.inr i))) = 0 := by
    fin_cases g
    · have h := congrFun hzero.2 (1 : Fin 3)
      simpa [spectralGenericThetaProjection] using h
    · have h := congrFun hzero.2 (2 : Fin 3)
      simpa [spectralGenericThetaProjection] using h
  have huRecovery : u (Sum.inl (Sum.inl 0)) = 0 := by
    have h := congrFun hv (Sum.inl (Sum.inl 0))
    rw [spectralGenericBlockJacobian_mulVec_recovery] at h
    simp only [Pi.smul_apply, smul_eq_mul, hvIntrinsic, mul_zero] at h
    have hz : omega * u (Sum.inl (Sum.inl 0)) = 0 := by
      nlinarith [h]
    exact (mul_eq_zero.mp hz).resolve_left homega
  have hvRecovery : v (Sum.inl (Sum.inl 0)) = 0 := by
    have h := congrFun hu (Sum.inl (Sum.inl 0))
    rw [spectralGenericBlockJacobian_mulVec_recovery] at h
    simp only [Pi.smul_apply, smul_eq_mul, huIntrinsic, mul_zero,
      neg_mul, neg_eq_zero] at h
    have hz : omega * v (Sum.inl (Sum.inl 0)) = 0 := by
      nlinarith [h]
    exact (mul_eq_zero.mp hz).resolve_left homega
  have huExternal (g : Fin 2) : u (Sum.inr g.succ) = 0 := by
    have h := congrFun hv (Sum.inr g.succ)
    rw [spectralGenericBlockJacobian_mulVec_external] at h
    simp only [hvD g, hvIntrinsic, mul_zero, add_zero,
      Pi.smul_apply, smul_eq_mul] at h
    have hz : omega * u (Sum.inr g.succ) = 0 := by
      nlinarith [h]
    exact (mul_eq_zero.mp hz).resolve_left homega
  have hvExternal (g : Fin 2) : v (Sum.inr g.succ) = 0 := by
    have h := congrFun hu (Sum.inr g.succ)
    rw [spectralGenericBlockJacobian_mulVec_external] at h
    simp only [huD g, huIntrinsic, mul_zero, add_zero,
      Pi.smul_apply, smul_eq_mul, neg_mul, neg_eq_zero] at h
    have hz : omega * v (Sum.inr g.succ) = 0 := by
      nlinarith [h]
    exact (mul_eq_zero.mp hz).resolve_left homega
  have huExternal0 : u (Sum.inr 1) = 0 := by
    simpa using huExternal 0
  have huExternal1 : u (Sum.inr 2) = 0 := by
    simpa using huExternal 1
  have hvExternal0 : v (Sum.inr 1) = 0 := by
    simpa using hvExternal 0
  have hvExternal1 : v (Sum.inr 2) = 0 := by
    simpa using hvExternal 1
  have hfactorU (i : ι) :
      u (Sum.inl (Sum.inr i)) =
        -omega * v (Sum.inl (Sum.inr i)) := by
    have h := congrFun hu (Sum.inl (Sum.inr i))
    rw [spectralGenericBlockJacobian_mulVec_factor] at h
    simp only [huRecovery, zero_mul, zero_add, huExternal0,
      huExternal1, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hfactorV (i : ι) :
      v (Sum.inl (Sum.inr i)) =
        omega * u (Sum.inl (Sum.inr i)) := by
    have h := congrFun hv (Sum.inl (Sum.inr i))
    rw [spectralGenericBlockJacobian_mulVec_factor] at h
    simp only [hvRecovery, zero_mul, zero_add, hvExternal0,
      hvExternal1, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have huFactor (i : ι) : u (Sum.inl (Sum.inr i)) = 0 := by
    have h := hfactorU i
    rw [hfactorV i] at h
    nlinarith [sq_nonneg omega]
  have hvFactor (i : ι) : v (Sum.inl (Sum.inr i)) = 0 := by
    rw [hfactorV i, huFactor i, mul_zero]
  have huzero : u = 0 := by
    funext i
    rcases i with (i | i) | i
    · fin_cases i
      exact huRecovery
    · exact huFactor i
    · fin_cases i
      · exact huIntrinsic
      · simpa using huExternal 0
      · simpa using huExternal 1
  have hvzero : v = 0 := by
    funext i
    rcases i with (i | i) | i
    · fin_cases i
      exact hvRecovery
    · exact hvFactor i
    · fin_cases i
      · exact hvIntrinsic
      · simpa using hvExternal 0
      · simpa using hvExternal 1
  exact hnonzero.elim (fun h ↦ h huzero) (fun h ↦ h hvzero)

/-- Every nontrivial pure-Hopf pair of the generic block is
visible in the recovery coordinate once the intrinsic-to-recovery coupling
`k` is nonzero and theta retains its universal eigenvector. -/
theorem spectralGenericBlock_hopfPair_recovery_visible
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) (hk : k ≠ 0)
    (omega : ℝ) (homega : 0 < omega)
    (u v : ((Fin 1 ⊕ ι) ⊕ Fin 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (spectralGenericBlockJacobian
      k p q ac W ell D).mulVec u = (-omega) • v)
    (hv : (spectralGenericBlockJacobian
      k p q ac W ell D).mulVec v = omega • u)
    (huniversal :
      (spectralGenericCriticalThetaMatrix
        k p q ac W ell D).mulVec
          spectralCriticalUniversalThetaVector =
        (2 : ℝ) • spectralCriticalUniversalThetaVector) :
    u (Sum.inl (Sum.inl 0)) ≠ 0 ∨
      v (Sum.inl (Sum.inl 0)) ≠ 0 := by
  let Tu := spectralGenericThetaProjection D u
  let Tv := -spectralGenericThetaProjection D v
  have hprojected := spectralGenericThetaProjection_hopfPair
    k p q ac W ell D omega u v hu hv
  have hprojectedNonzero :=
    spectralGenericThetaProjection_hopfPair_nonzero
      k p q ac W ell D omega homega.ne' u v hnonzero hu hv
  have hprojectedNonzero' : Tu ≠ 0 ∨ Tv ≠ 0 := by
    rcases hprojectedNonzero with hu' | hv'
    · exact Or.inl hu'
    · exact Or.inr (neg_ne_zero.mpr hv')
  have hthetaVisible := finThree_rotatingPair_visible_of_universalTheta
    (spectralGenericCriticalThetaMatrix k p q ac W ell D)
    (-omega ^ 2) omega homega Tu Tv hprojectedNonzero'
    hprojected.1 hprojected.2 huniversal
  have hintrinsic : u (Sum.inr 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
    simpa [Tu, Tv, spectralGenericThetaProjection] using hthetaVisible
  rcases hintrinsic with huIntrinsic | hvIntrinsic
  · right
    intro hvRecovery
    have h := congrFun hu (Sum.inl (Sum.inl 0))
    rw [spectralGenericBlockJacobian_mulVec_recovery] at h
    simp only [Pi.smul_apply, smul_eq_mul, hvRecovery, mul_zero] at h
    exact (mul_ne_zero hk huIntrinsic) h
  · left
    intro huRecovery
    have h := congrFun hv (Sum.inl (Sum.inl 0))
    rw [spectralGenericBlockJacobian_mulVec_recovery] at h
    simp only [Pi.smul_apply, smul_eq_mul, huRecovery, mul_zero] at h
    exact (mul_ne_zero hk hvIntrinsic) h

end

end ProofProject
