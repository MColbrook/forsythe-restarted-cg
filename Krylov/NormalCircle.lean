module

public import Mathlib

/-! # The two-dimensional real GMRES example

In complex coordinates on the real plane the matrix acts by multiplication by
(3+4i)/5. The minimisation is over real one-step Krylov corrections.
-/

@[expose] public section
noncomputable section

open Filter Topology Complex Matrix
open scoped BigOperators

namespace ForsytheKrylov.NormalCircle

def matrix : Matrix (Fin 2) (Fin 2) ℝ := !![3/5, -(4/5); 4/5, 3/5]

def eigenvalue : ℂ := ⟨3/5, 4/5⟩

def coordinate (r : Fin 2 → ℝ) : ℂ := ⟨r 0, r 1⟩

theorem matrix_normal : matrix.transpose * matrix = matrix * matrix.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem matrix_det : matrix.det = 1 := by norm_num [matrix, Matrix.det_fin_two]

theorem matrix_action (r : Fin 2 → ℝ) :
    coordinate (matrix *ᵥ r) = eigenvalue * coordinate r := by
  apply Complex.ext <;> simp [coordinate, eigenvalue, matrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- Squared norm for the real line search, with its exact gap from the minimum. -/
theorem square_completion (r : ℂ) (t : ℝ) :
    ‖r - (t : ℂ) * (eigenvalue * r)‖^2 = ((t - 3/5)^2 + 16/25) * ‖r‖^2 := by
  rw [show r - (t : ℂ) * (eigenvalue * r) = (1 - (t : ℂ) * eigenvalue) * r by ring,
    norm_mul, mul_pow, Complex.sq_norm]
  congr 1
  simp [eigenvalue, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem line_search_iff (r : ℂ) (hr : r ≠ 0) (t : ℝ) :
    (∀ u : ℝ, ‖r - (t : ℂ) * (eigenvalue*r)‖^2 ≤
      ‖r - (u : ℂ) * (eigenvalue*r)‖^2) ↔ t = 3/5 := by
  simp only [square_completion]
  have h : 0 < ‖r‖^2 := pow_pos (norm_pos_iff.mpr hr) _
  constructor
  · intro ht
    have := (mul_le_mul_iff_left₀ h).mp (ht (3/5))
    nlinarith [sq_nonneg (t-3/5)]
  · rintro rfl u
    apply mul_le_mul_of_nonneg_right _ h.le
    linarith [sq_nonneg (u-3/5)]

def rotation : Circle := ⟨(⟨4/5, -(3/5)⟩ : ℂ), by
  apply mem_sphere_zero_iff_norm.mpr
  rw [Complex.norm_def]
  norm_num [Complex.normSq_apply]⟩

theorem raw_factor : 1 - ((3/5 : ℝ) : ℂ) * eigenvalue = (4/5 : ℂ) * (rotation : ℂ) := by
  apply Complex.ext <;> norm_num [eigenvalue, rotation, Complex.mul_re, Complex.mul_im]

/-- Irrational rotation via Niven's theorem, allowing an arbitrary rational real part
    outside the five exceptional values. -/
theorem circle_subseq (u v : Circle) (a : ℚ) (hre : (u : ℂ).re = a)
    (ha : (a : ℝ) ∉ ({-1,-1/2,0,1/2,1} : Set ℝ)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun k => u ^ f k) atTop (𝓝 v) := by
  let θ := Complex.arg (u : ℂ)
  have hcos : Real.cos θ = a := by
    simpa [θ, Complex.cos_arg u.coe_ne_zero] using hre
  have hirr : Irrational (θ / (2 * Real.pi)) := by
    rintro ⟨q, hq⟩
    apply ha
    rw [← hcos]
    apply niven _ ⟨a, hcos⟩
    refine ⟨2*q, ?_⟩
    push_cast
    have h := (eq_div_iff (by positivity : (2:ℝ)*Real.pi ≠ 0)).mp hq
    linarith
  have hd := (AddCircle.denseRange_zsmul_coe_iff).mpr hirr
  let e := AddCircle.homeomorphCircle (by positivity : (2:ℝ)*Real.pi ≠ 0)
  have hθ : AddCircle.toCircle (θ : AddCircle (2*Real.pi)) = u := by
    rw [AddCircle.toCircle_apply_mk, div_self (by positivity), one_mul]
    exact Circle.exp_arg u
  have hz : DenseRange (fun k : ℤ => u^k) := by
    have hh := e.surjective.denseRange.comp hd e.continuous
    simpa [Function.comp_def, e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul, hθ]
      using hh
  have hm : MapClusterPt v atTop (fun n : ℕ => u^n) :=
    ((mapClusterPt_atTop_pow_tfae v u).out 1 4).mpr (hz v)
  exact hm.tendsto_subseq

/-- Both parities of the explicit planar orbit have the entire unit circle as limit set. -/
theorem plane_parity_circle (j : ℕ) (y v : Circle) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun k => rotation^(2*(f k)+j) * y) atTop (𝓝 v) := by
  have hre : (((rotation^2 : Circle) : ℂ)).re = (7/25 : ℚ) := by
    rw [pow_two, Circle.coe_mul]
    norm_num [rotation, Complex.mul_re]
  obtain ⟨f, hf, hlim⟩ := circle_subseq (rotation^2) (v / (rotation^j * y)) (7/25) hre
    (by norm_num)
  refine ⟨f, hf, ?_⟩
  have h := hlim.mul (tendsto_const_nhds (x := rotation^j * y))
  simpa [pow_add, pow_mul, mul_assoc] using h

def IsRealGmresOne (r : ℕ → ℂ) (t : ℕ → ℝ) : Prop :=
  ∀ k, r (k+1) = r k - (t k : ℂ) * (eigenvalue * r k) ∧
    ∀ a : ℝ, ‖r k - (t k : ℂ) * (eigenvalue * r k)‖^2 ≤
      ‖r k - (a : ℂ) * (eigenvalue * r k)‖^2

theorem plane_run (r : ℕ → ℂ) (t : ℕ → ℝ) (h : IsRealGmresOne r t) (hr : r 0 ≠ 0) :
    ∀ k, r k ≠ 0 ∧ t k = 3/5 ∧ r (k+1) = ((4/5 : ℂ)*(rotation : ℂ))*r k ∧
      ‖r (k+1)‖ / ‖r k‖ = 4/5 := by
  have hstep (k : ℕ) (hk : r k ≠ 0) :
      t k = 3/5 ∧ r (k+1) = ((4/5 : ℂ)*(rotation : ℂ))*r k := by
    have ht := (line_search_iff _ hk _).mp (h k).2
    refine ⟨ht, ?_⟩
    rw [(h k).1, ht, ← raw_factor]
    ring
  have hn (k : ℕ) : r k ≠ 0 := by
    induction k with
    | zero => exact hr
    | succ k ih =>
      rw [(hstep k ih).2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) rotation.coe_ne_zero) ih
  intro k
  obtain ⟨ht, hmul⟩ := hstep k (hn k)
  refine ⟨hn k, ht, hmul, ?_⟩
  rw [hmul, norm_mul, norm_mul, Circle.norm_coe]
  norm_num [norm_div, (norm_pos_iff.mpr (hn k)).ne']

private def unitVector (r : ℂ) (hr : r ≠ 0) : Circle := ⟨r / ↑‖r‖, by
  exact mem_sphere_zero_iff_norm.mpr (by simp [norm_div, hr])⟩

/-- For every nonzero starting residual and every ordinary real GMRES(1) run, all
    points of the unit circle are subsequential limits of either normalized parity. -/
theorem plane_run_circle (r : ℕ → ℂ) (t : ℕ → ℝ) (h : IsRealGmresOne r t)
    (hr : r 0 ≠ 0) (j : ℕ) (v : Circle) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun k => r (2*f k+j) / (↑‖r (2*f k+j)‖ : ℂ)) atTop (𝓝 (v : ℂ)) := by
  have run := plane_run r t h hr
  have hunit (k : ℕ) : unitVector (r k) (run k).1 = rotation^k * unitVector (r 0) hr := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        unitVector (r (k+1)) (run (k+1)).1 = rotation * unitVector (r k) (run k).1 := by
          apply Circle.ext
          rw [Circle.coe_mul]
          change r (k+1) / ↑‖r (k+1)‖ = (rotation : ℂ) * (r k / ↑‖r k‖)
          have hn : ‖r (k+1)‖ = (4/5)*‖r k‖ :=
            (div_eq_iff (norm_pos_iff.mpr (run k).1).ne').mp (run k).2.2.2
          rw [hn, (run k).2.2.1]
          push_cast
          ring
        _ = _ := by rw [ih, pow_succ', mul_assoc]
  obtain ⟨f, hf, hlim⟩ := plane_parity_circle j (unitVector (r 0) hr) v
  refine ⟨f, hf, ?_⟩
  have hl := (continuous_subtype_val.tendsto v).comp hlim
  exact hl.congr' (Filter.Eventually.of_forall fun k =>
    congrArg (fun z : Circle => (z : ℂ)) (hunit (2*f k+j)).symm)

end ForsytheKrylov.NormalCircle
