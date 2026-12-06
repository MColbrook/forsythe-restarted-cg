module
public import Krylov.HermitianCoefficients

/-! # The stationary alternative at restart length one

No definiteness hypothesis on the real spectrum is needed.
-/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology

namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι]

theorem affine_eval {p : ℝ[X]} (hp : admissible 1 p) (t : ℝ) :
    p.eval t = 1 + p.coeff 1*t := by
  rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp.2)]
  simp [Finset.sum_range_succ, coeff_zero_eq_eval_zero,hp.1]

theorem one_energy {x w : ι → ℝ} {p : ℝ[X]} (hw : ∑ i, w i = 1)
    (hp : minimizes 1 x w p) :
    1-energy x w p = p.coeff 1 ^ 2*(∑ i, w i*x i^2) := by
  have ho := orthogonality (v := X) hp (by simp) (by simp)
  simp only [eval_X,affine_eval hp.1] at ho
  have heq : energy x w p = (∑ i, w i) +
      2*p.coeff 1*(∑ i, w i*(1+p.coeff 1*x i)*x i) - p.coeff 1^2*(∑ i, w i*x i^2) := by
    simp only [energy,affine_eval hp.1,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [heq,ho,hw]; ring

/-- If the one-restart squared norm ratio tends to one, the minimizing
polynomial is identically one from some finite index onwards. The weights
and every component of the underlying residual are then stationary. -/
theorem stationary_when_limit_one {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hm : ∀ k, minimizes 1 x (w k) (p k)) (hp : ∀ k, 0 < energy x (w k) (p k))
    (hs : ∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2 / energy x (w k) (p k))
    (ht : Tendsto (fun k ↦ energy x (w k) (p k)) atTop (𝓝 1)) :
    ∃ K : ℕ, ∀ k ≥ K, p k = 1 ∧ w (k+1) = w k := by
  classical
  let H := fun k ↦ energy x (w k) (p k)
  let a := fun k ↦ (p k).coeff 1
  let m := fun k ↦ ∑ i, w k i*x i^2
  have hrel (k) : 1-H k = a k^2*m k := one_energy (hw1 k) (hm k)
  have hmono := (energy_limit hw hw1 hm hp hs).1
  obtain ⟨C,hC,hinc⟩ := coefficient_increment hx hx0 hw hw1 hm hp hs
  obtain ⟨i₀⟩ : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · let _ := h; have h' := hw1 0; simp at h'
    · exact h
  let V := Finset.univ.image fun i ↦ x i^2
  have hmem (i) : x i^2 ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hV : V.Nonempty := ⟨_,hmem i₀⟩
  let L := V.min' hV
  let U := V.max' hV
  have hL : 0 < L := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (V.min'_mem hV)
    change 0 < V.min' hV
    rw [← hi]; exact sq_pos_of_ne_zero (hx0 i)
  have hU : 0 < U := (sq_pos_of_ne_zero (hx0 i₀)).trans_le (V.le_max' _ (hmem i₀))
  have hb (k) : L ≤ m k ∧ m k ≤ U := by
    constructor
    · calc
        L = ∑ i, w k i*L := by rw [← Finset.sum_mul,hw1,one_mul]
        _ ≤ m k := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
          (V.min'_le _ (hmem i)) (hw k i))
    · calc
        m k ≤ ∑ i, w k i*U := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
          (V.le_max' _ (hmem i)) (hw k i))
        _ = U := by rw [← Finset.sum_mul,hw1,one_mul]
  have ha2 : Tendsto (fun k ↦ a k^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).div_const L)
    exact (le_div_iff₀ hL).2 (by rw [hrel]; exact mul_le_mul_of_nonneg_left (hb k).1 (sq_nonneg _))
  have habs : Tendsto (fun k ↦ |a k|) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero]
      using Real.continuous_sqrt.continuousAt.tendsto.comp ha2
  have hat : Tendsto a atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq,sub_zero] using habs
  have hi (k) : |a (k+2)-a k| ≤ C*(H (k+2)-H k) := by
    refine (show |a (k+2)-a k| ≤ C*(H (k+1)-H k) from
      by simpa only [coeff_sub] using hinc k 1).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono (Nat.le_succ _)) _) hC.le
  have tail (k) : |a k| ≤ C*(1-H k) := by
    have hf (j : ℕ) : |a (k+2*j)-a k| ≤ C*(H (k+2*j)-H k) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact (abs_sub_le _ (a (k+2*j)) _).trans
          ((add_le_add (hi (k+2*j)) ih).trans_eq (by ring))
    have hindex : Tendsto (fun j : ℕ ↦ k+2*j) atTop atTop :=
      (strictMono_nat_of_lt_succ (by intro j; omega)).tendsto_atTop
    have hle := le_of_tendsto_of_tendsto'
      (((hat.comp hindex).sub (tendsto_const_nhds (x := a k))).abs)
      ((tendsto_const_nhds (x := C)).mul ((ht.comp hindex).sub (tendsto_const_nhds (x := H k)))) hf
    simpa using hle
  have hev := habs.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (C*U)⁻¹))
  obtain ⟨K,hK⟩ := eventually_atTop.mp hev
  refine ⟨K,fun k hk ↦ ?_⟩
  have hz : a k = 0 := by
    by_contra hne
    have hlt : C*U*|a k| < 1 := by
      have h := mul_lt_mul_of_pos_left (hK k hk) (mul_pos hC hU)
      simpa only [mul_inv_cancel₀ (mul_pos hC hU).ne'] using h
    have hle := tail k
    rw [hrel] at hle
    have hupper : |a k| ≤ (C*U*|a k|)*|a k| := by
      refine hle.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb k).2 (sq_nonneg _)) hC.le).trans_eq ?_)
      calc
        C*(a k^2*U) = C*U*|a k|^2 := by rw [sq_abs]; ring
        _ = _ := by ring
    have hcontr := mul_lt_mul_of_pos_right hlt (abs_pos.mpr hne)
    rw [one_mul] at hcontr
    exact hcontr.not_ge hupper
  have hp1 : p k = 1 := by
    apply Polynomial.funext; intro t
    simp only [affine_eval (hm k).1, eval_one]
    change 1+a k*t = 1; rw [hz]; ring
  refine ⟨hp1,funext fun i ↦ ?_⟩
  simp [hs k i,hp1,energy,hw1]

end ForsytheKrylov.Hermitian
