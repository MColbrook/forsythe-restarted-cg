module

public import Krylov.NormalFamily

/-! # The real block diagonal matrix and its spectral coordinates

The two plane coordinates use a complex conjugate pair of eigenvectors of norm one.
The other coordinates are the original real diagonal eigenspaces.
-/

@[expose] public section
noncomputable section

open Polynomial Matrix ComplexConjugate Filter Topology
open scoped BigOperators

namespace ForsytheKrylov.NormalMatrix
open ForsytheKrylov.NormalFamily

abbrev Ix (m : ℕ) := Fin 2 ⊕ Fin m

def realMatrix (m : ℕ) : Matrix (Ix m) (Ix m) ℝ :=
  fromBlocks NormalCircle.matrix 0 0 (diagonal (realNode m))

theorem matrix_order (m : ℕ) : Fintype.card (Ix m) = m+2 := by simp [Ix, Nat.add_comm]

theorem realMatrix_normal (m : ℕ) :
    (realMatrix m).transpose * realMatrix m = realMatrix m * (realMatrix m).transpose := by
  simp [realMatrix, fromBlocks_transpose, fromBlocks_multiply, NormalCircle.matrix_normal]

theorem realMatrix_nonsingular (m : ℕ) : (realMatrix m).det ≠ 0 := by
  rw [realMatrix, det_fromBlocks_zero₂₁, NormalCircle.matrix_det, one_mul, det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (realNode_pos m i).ne'

def matrix (m : ℕ) : Matrix (Ix m) (Ix m) ℂ := (realMatrix m).map Complex.ofRealHom

def scale : ℂ := ↑(Real.sqrt 2)

theorem scale_sq : scale^2 = 2 := by
  unfold scale
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

theorem scale_ne : scale ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

def encode {m : ℕ} (v : Ix m → ℂ) : Index m → ℂ
  | .inl false => (v (.inl 0) + Complex.I * v (.inl 1)) / scale
  | .inl true => (v (.inl 0) - Complex.I * v (.inl 1)) / scale
  | .inr j => v (.inr j)

def decode {m : ℕ} (v : Index m → ℂ) : Ix m → ℂ
  | .inl j => if j = 0 then (v (.inl false)+v (.inl true)) / scale
      else (v (.inl false)-v (.inl true)) / (Complex.I * scale)
  | .inr j => v (.inr j)

theorem decode_encode {m : ℕ} (v : Ix m → ℂ) : decode (encode v) = v := by
  funext i
  cases i with
  | inl j =>
    fin_cases j <;> simp [decode, encode] <;> field_simp [scale_ne]
    all_goals ring_nf <;> simp only [scale_sq, Complex.I_sq] <;> ring
  | inr j => rfl

theorem encode_decode {m : ℕ} (v : Index m → ℂ) : encode (decode v) = v := by
  funext i
  cases i with
  | inl b =>
    cases b <;> simp [decode, encode] <;> field_simp [scale_ne]
    all_goals ring_nf <;> simp only [scale_sq, Complex.I_sq] <;> ring
  | inr j => rfl

theorem encode_smul {m : ℕ} (a : ℂ) (v : Ix m → ℂ) : encode (a • v) = a • encode v := by
  funext i
  cases i with
  | inl b => cases b <;> simp [encode] <;> ring
  | inr j => rfl

theorem encode_add {m : ℕ} (u v : Ix m → ℂ) : encode (u+v) = encode u + encode v := by
  funext i
  cases i with
  | inl b => cases b <;> simp [encode] <;> ring
  | inr j => rfl

theorem mass_encode {m : ℕ} (v : Ix m → ℂ) : Normal.mass (encode v) = Normal.mass v := by
  simp only [Normal.mass, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_two, encode,
    add_left_inj]
  have hnorm : ‖scale‖^2 = 2 := by
    simp [scale, Real.sqrt_nonneg]
  simp only [norm_div, div_pow, hnorm, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem action_entries (m : ℕ) (v : Ix m → ℂ) :
    ((matrix m) *ᵥ v) (.inl 0) = (3/5)*v (.inl 0) - (4/5)*v (.inl 1) ∧
    ((matrix m) *ᵥ v) (.inl 1) = (4/5)*v (.inl 0) + (3/5)*v (.inl 1) ∧
    ∀ j, ((matrix m) *ᵥ v) (.inr j) = ↑(realNode m j) * v (.inr j) := by
  refine ⟨?_, ?_, fun j => ?_⟩
  all_goals
    simp [Matrix.mulVec, dotProduct, matrix, realMatrix, Fintype.sum_sum_type,
      Fin.sum_univ_two, NormalCircle.matrix, Matrix.diagonal_apply, sub_eq_add_neg]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · simp

theorem encode_action {m : ℕ} (v : Ix m → ℂ) :
    encode (matrix m *ᵥ v) = fun i => nodes m i * encode v i := by
  obtain ⟨h0, h1, hr⟩ := action_entries m v
  have hu : NormalCircle.eigenvalue = (3+4*Complex.I)/5 := by
    apply Complex.ext <;> norm_num [NormalCircle.eigenvalue, Complex.div_re,
      Complex.div_im, Complex.mul_re, Complex.mul_im]
  have huc : conj NormalCircle.eigenvalue = (3-4*Complex.I)/5 := by
    apply Complex.ext <;> norm_num [NormalCircle.eigenvalue, Complex.div_re,
      Complex.div_im, Complex.mul_re, Complex.mul_im]
  funext i
  cases i with
  | inl b =>
    cases b
    · change (_ + Complex.I * _) / scale = NormalCircle.eigenvalue * (_ / scale)
      rw [h0, h1, hu]
      ring_nf
      simp [Complex.I_sq]
      ring
    · change (_ - Complex.I * _) / scale = conj NormalCircle.eigenvalue * (_ / scale)
      rw [h0, h1, huc]
      ring_nf
      simp [Complex.I_sq]
      ring
  | inr j => exact hr j

private theorem encode_pow {m : ℕ} (v : Ix m → ℂ) (k : ℕ) :
    encode (matrix m ^ k *ᵥ v) = fun i => nodes m i^k * encode v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, encode_action, ih]
    funext i
    simp [pow_succ', mul_assoc]

theorem encode_polynomial {m : ℕ} (v : Ix m → ℂ) (p : ℂ[X]) :
    encode ((aeval (matrix m) p) *ᵥ v) = fun i => p.eval (nodes m i) * encode v i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, encode_add, hp, hq]
    funext i
    simp [add_mul]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, encode_smul, encode_pow]
    funext i
    simp [mul_assoc]

/-- The Krylov grade equals the ambient order precisely when no nonzero
    polynomial below that degree annihilates the residual. -/
def FullGrade {m : ℕ} (v : Ix m → ℂ) : Prop :=
  ∀ q : ℂ[X], q.degree < Fintype.card (Ix m) → (aeval (matrix m) q) *ᵥ v = 0 → q = 0

theorem fullGrade_iff {m : ℕ} (v : Ix m → ℂ) :
    FullGrade v ↔ ∀ i, encode v i ≠ 0 := by
  have hc : Fintype.card (Ix m) = Fintype.card (Index m) := by simp [Ix, Index]
  have hz : encode (0 : Ix m → ℂ) = 0 := by
    funext i
    cases i with
    | inl b => cases b <;> simp [encode]
    | inr j => rfl
  constructor
  · intro h i hi
    let q := Lagrange.basis Finset.univ (nodes m) i
    have hd : q.degree < Fintype.card (Ix m) := by
      unfold q
      rw [Lagrange.degree_basis (nodes_injective m).injOn (Finset.mem_univ i), hc, Finset.card_univ]
      exact_mod_cast (Nat.sub_lt Fintype.card_pos (by decide) :
        Fintype.card (Index m) - 1 < Fintype.card (Index m))
    have hq : (aeval (matrix m) q) *ᵥ v = 0 := by
      apply (Function.LeftInverse.injective (@decode_encode m))
      rw [encode_polynomial, hz]
      funext j
      by_cases hij : i = j
      · subst j; simp [hi]
      · simp [q, Lagrange.eval_basis_of_ne hij (Finset.mem_univ _)]
    exact Lagrange.basis_ne_zero (nodes_injective m).injOn (Finset.mem_univ i) (h q hd hq)
  · intro hv q hd hq
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ (nodes_injective m).injOn
      (by simpa [hc] using hd)
    intro i _
    have hh := congrFun (congrArg encode hq) i
    rw [encode_polynomial, hz] at hh
    exact (mul_eq_zero.mp hh).resolve_right (hv i)

def IsMatrixRun {m : ℕ} (r : ℕ → Ix m → ℂ) (p : ℕ → ℂ[X]) : Prop :=
  ∀ k, (p k).degree < Fintype.card (Ix m) ∧ (p k).eval 0 = 1 ∧
    (∀ q : ℂ[X], q.degree < Fintype.card (Ix m) → q.eval 0 = 1 →
      Normal.mass ((aeval (matrix m) (p k)) *ᵥ r k) ≤
        Normal.mass ((aeval (matrix m) q) *ᵥ r k)) ∧
    r (k+1) = (aeval (matrix m) (p k)) *ᵥ r k

theorem matrixRun_iff {m : ℕ} (r : ℕ → Ix m → ℂ) (p : ℕ → ℂ[X]) :
    IsMatrixRun r p ↔ Normal.IsSpectralRun (nodes m) (fun k => encode (r k)) p := by
  have hc : Fintype.card (Ix m) = Fintype.card (Index m) := by simp [Ix, Index]
  have he (k : ℕ) (q : ℂ[X]) : Normal.mass (fun i => q.eval (nodes m i) • encode (r k) i)
      = Normal.mass ((aeval (matrix m) q) *ᵥ r k) := by
    simpa only [encode_polynomial, smul_eq_mul] using mass_encode ((aeval (matrix m) q) *ᵥ r k)
  simp only [IsMatrixRun, Normal.IsSpectralRun, hc, he]
  apply forall_congr'
  intro k
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h i
    rw [h, encode_polynomial]
    rfl
  · intro h
    apply Function.LeftInverse.injective (@decode_encode m)
    rw [encode_polynomial]
    exact funext h

theorem exists_matrixRun {m : ℕ} (v : Ix m → ℂ) (hv : FullGrade v) :
    ∃ (r : ℕ → Ix m → ℂ) (p : ℕ → ℂ[X]), r 0 = v ∧ IsMatrixRun r p := by
  obtain ⟨u,p,hu,hr⟩ := Normal.exists_run (nodes m) (nodes_injective m) (nodes_nonzero m)
    (encode v) ((fullGrade_iff _).mp hv)
  refine ⟨fun k => decode (u k), p, ?_, (matrixRun_iff _ _).mpr ?_⟩
  · change decode (u 0) = v
    rw [hu, decode_encode]
  · simpa only [encode_decode] using hr

def normalized {m : ℕ} (v : Ix m → ℂ) : Ix m → ℂ :=
  ((Real.sqrt (Normal.mass v))⁻¹ : ℂ) • v

theorem encode_normalized {m : ℕ} (v : Ix m → ℂ) :
    encode (normalized v) = Normal.direction (encode v) := by
  rw [normalized, encode_smul]
  funext i
  simp [Normal.direction, mass_encode]

private theorem decode_continuous {m : ℕ} : Continuous (@decode m) := by
  apply continuous_pi
  intro i
  cases i with
  | inl a => fin_cases a <;> simp [decode] <;> fun_prop
  | inr j => exact continuous_apply _

private theorem encode_continuous {m : ℕ} : Continuous (@encode m) := by
  apply continuous_pi
  intro i
  cases i with
  | inl b => cases b <;> simp [encode] <;> fun_prop
  | inr j => exact continuous_apply _

theorem matrix_circle {m : ℕ} (r : ℕ → Ix m → ℂ) (p : ℕ → ℂ[X])
    (hr : IsMatrixRun r p) (hgrade : FullGrade (r 0)) (j : ℕ) :
    ∃ g : Circle → (Ix m → ℂ), Continuous g ∧ Function.Injective g ∧
      {y | ∃ f : ℕ → ℕ, StrictMono f ∧
        Tendsto (fun k => normalized (r (2*f k+j))) atTop (𝓝 y)} = Set.range g := by
  let U := fun k => encode (r k)
  have hs := (matrixRun_iff r p).mp hr
  have h0 := (fullGrade_iff _).mp hgrade
  let v := Normal.direction (U j)
  have hact := Normal.all_active _ (nodes_injective m) (nodes_nonzero m) U p hs h0 j
  have hn : v (.inl false) ≠ 0 := by
    apply smul_ne_zero _ (hact _)
    have hm : 0 < Normal.mass (U j) := Finset.sum_pos (fun i _ => pow_pos
      (norm_pos_iff.mpr (hact i)) 2) Finset.univ_nonempty
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hm).ne'
  have hset := circle_limit_set m U p hs h0 j
  refine ⟨decode ∘ circleMap v, decode_continuous.comp (circleMap_continuous _),
    (Function.LeftInverse.injective (@encode_decode m)).comp (circleMap_injective _ hn), ?_⟩
  ext y
  constructor
  · rintro ⟨f,hf,hlim⟩
    have hmem : encode y ∈ Set.range (circleMap v) := by
      rw [← hset]
      refine ⟨f,hf,?_⟩
      simpa only [Function.comp_def, encode_normalized] using
        (encode_continuous.tendsto y).comp hlim
    obtain ⟨z,hz⟩ := hmem
    exact ⟨z, (congrArg decode hz).trans (decode_encode y)⟩
  · rintro ⟨z,rfl⟩
    have hmem : circleMap v z ∈ Set.range (circleMap v) := ⟨z,rfl⟩
    rw [← hset] at hmem
    obtain ⟨f,hf,hlim⟩ := hmem
    refine ⟨f,hf,?_⟩
    have he (k : ℕ) : Normal.direction (U k) = encode (normalized (r k)) :=
      (encode_normalized (r k)).symm
    simpa only [Function.comp_def, he, decode_encode] using
      (decode_continuous.tendsto _).comp hlim

theorem matrix_strict_ratio {m : ℕ} (r : ℕ → Ix m → ℂ) (p : ℕ → ℂ[X])
    (hr : IsMatrixRun r p) (hgrade : FullGrade (r 0)) (k : ℕ) :
    Real.sqrt (Normal.mass (r (k+1))) / Real.sqrt (Normal.mass (r k)) < 1 := by
  let u := fun n => encode (r n)
  have hs := (matrixRun_iff r p).mp hr
  have ha := (fullGrade_iff _).mp hgrade
  have hm : 0 < Normal.mass (u 0) := Finset.sum_pos
    (fun i _ => pow_pos (norm_pos_iff.mpr (ha i)) 2) Finset.univ_nonempty
  have hw (i) : 0 < Normal.weight (u 0) i := div_pos (pow_pos (norm_pos_iff.mpr (ha i)) 2) hm
  have hsum : ∑ i, Normal.weight (u 0) i = 1 := by
    simp only [Normal.weight, ← Finset.sum_div]
    exact div_self hm.ne'
  have hnr : (Normal.cardinal (nodes m) (.inl false)).im ≠ 0 := by
    intro h
    have ht := (Normal.phase_eq_one_iff _ (Normal.cardinal_ne_zero _
      (nodes_injective m) (nodes_nonzero m) (.inl false))).mpr h
    rw [phase_plus, pow_two, Circle.coe_mul] at ht
    rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, one_mul] at ht
      have hh := congrArg Complex.re ht
      norm_num [NormalCircle.rotation, Complex.mul_re] at hh
    · rw [ho.neg_one_pow, neg_one_mul] at ht
      have hh := congrArg Complex.re ht
      norm_num [NormalCircle.rotation, Complex.mul_re] at hh
  have hD := Normal.denominator_gt_one _ (nodes_injective m) (nodes_nonzero m)
    (Normal.weight (u 0)) hw hsum ⟨_,hnr⟩
  have hr' := Normal.run_ratio _ (nodes_injective m) (nodes_nonzero m) u p hs ha k
  simp only [u, mass_encode] at hr'
  rw [hr']
  apply inv_lt_one_of_one_lt₀
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hD

end ForsytheKrylov.NormalMatrix
