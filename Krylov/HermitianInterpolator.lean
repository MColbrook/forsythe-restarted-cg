module
public import Krylov.HermitianLog
public import Krylov.HermitianDual

/-! # The logarithmic obstruction for the residual polynomial normalisation -/
@[expose] public section
noncomputable section
open Filter Polynomial Set RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two signed evaluation functionals agree on variations vanishing at
zero. A positive total coefficient on the negative level is then enough:
testing on `Q-1` gives total signed-log coefficient `2*B/(1-h)`. -/
theorem interpolation_log_obstruction {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i≠0) (r : SignedRun s x y p)
    {Q : ℝ[X]} {h : ℝ} (hh1 : h < 1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    (J A : Finset ι) (a : ι → ℝ) (hJA : Disjoint J A)
    (hJ : ∀ i∈J, Q.eval (x i)=h) (hA : ∀ i∈A, Q.eval (x i)=-h)
    (hpos : ∀ k i, i∈J∪A → 0 < weights y k i)
    (hcoeff : ∀ i∈A, 0 ≤ a i) (hB : 0 < ∑ i∈A, a i)
    (hcancel : ∀ F : ℝ[X], F.eval 0=0 → F.natDegree ≤ 2*s →
      (∑ i∈J, a i*F.eval (x i))=∑ i∈A, a i*F.eval (x i))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {b : ℕ} {W : ι → ℝ}
    (hW : Tendsto (fun k => weights y (2*φ k+b)) atTop (𝓝 W)) :
    ∃ i ∈ J, a i < 0 ∧ W i=0 := by
  let H := fun k => energy x (weights y k) (p k)
  let q := fun k => p k*p (k+1)
  have hw k i : 0 ≤ weights y k i := sq_nonneg _
  obtain ⟨h',C,Pe,Po,hh,hmono,hHt,hC,hPe,hPo,_,_,_,hbound,hQt⟩ :=
    polynomial_limits hx hx0 hw r.unit r.minimum r.positive r.weight_step
  have he : h'=h := tendsto_nhds_unique hHt hH
  subst h'
  have heq : Pe*Po=Q := Polynomial.ext fun j => tendsto_nhds_unique (hQt j) (hQ j)
  rw [heq] at hbound
  have qd k : (q k).natDegree ≤ 2*s := natDegree_mul_le.trans
    ((Nat.add_le_add (r.minimum k).1.2 (r.minimum _).1.2).trans_eq (by omega))
  have Qd : Q.natDegree ≤ 2*s := heq ▸ (natDegree_mul_le.trans
    ((Nat.add_le_add hPe.2 hPo.2).trans_eq (by omega)))
  have Q0 : Q.eval 0=1 := by simp [←heq,hPe.1,hPo.1]
  let I := (J∪A).filter fun i => 0 < W i
  obtain ⟨E,hE,hEval⟩ := finite_evaluation_bound (2*s) x
  have hHl k : H k ≤ h := le_of_tendsto_of_tendsto tendsto_const_nhds hH
    ((eventually_ge_atTop k).mono fun l hl => hmono hl)
  have hWn i : 0 ≤ W i := ge_of_tendsto' (tendsto_pi_nhds.mp hW i) (fun n => hw _ _)
  have ht : Tendsto (fun k => 2*φ k+b) atTop atTop := tendsto_atTop.mpr fun l =>
    (hφ.tendsto_atTop.eventually_ge_atTop l).mono fun n hn => (show l ≤ 2*φ n+b by omega)
  have hsup := (support_of_limits hx0 hw r.unit r.minimum r.positive r.weight_step Q0 Qd hH hQ W _ ht hW).1
  have hWzero i (hi : i∈A) : W i=0 := by
    apply le_antisymm _ (hWn i)
    by_contra! h
    have h' := hsup (x i) (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp,h⟩,rfl⟩)
    linarith [hA i hi]
  have hpos' : ∃ i∈A, 0 < a i := by
    by_contra! h
    exact hB.not_ge (Finset.sum_nonpos h)
  obtain ⟨g,hg,hg'⟩ := hpos'
  have hsums := hcancel (Q-1) (by simp [Q0]) ((natDegree_sub_le _ _).trans (by simpa))
  have hSJ : (∑ i∈J,a i*(Q-1).eval (x i))=(∑ i∈J,a i)*(h-1) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => by simp [hJ i hi]
  have hSA : (∑ i∈A,a i*(Q-1).eval (x i))=(∑ i∈A,a i)*(-h-1) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => by simp [hA i hi]
  rw [hSJ,hSA] at hsums
  have htotal : 0 < ∑ i∈J∪A, a i := by
    rw [Finset.sum_union hJA]
    by_contra! hn
    have := mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr hh1.le)
    nlinarith
  have hwone (k : ℕ) (i : ι) : weights y k i ≤ 1 := by
    rw [←r.unit k]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (y k j)) (Finset.mem_univ i)
  obtain ⟨i,hi,hiI,hi'⟩ := signed_log_test J A I x a W (weights y) q Q H h (E*C) (mul_nonneg hE hC.le)
    hh hJA hJ hA r.positive hHl hH hpos (fun k i _ => hwone k i)
    (fun k i _ => by
      rw [show k+2=(k+1)+1 by omega,r.weight_step,r.weight_step k]
      dsimp [q,H]
      rw [div_pow,Real.sq_sqrt (mul_nonneg (r.positive k).le (r.positive _).le),eval_mul]; ring)
    (fun k i _ => (hEval (q k-Q) ((natDegree_sub_le _ _).trans (max_le (qd k) Qd)) i).trans
      ((mul_le_mul_of_nonneg_left (hbound k) hE).trans_eq (by dsimp [H]; ring)))
    (fun k => hcancel _ (by simp [q,Q0,(r.minimum _).1.1])
      ((natDegree_sub_le _ _).trans (max_le (qd k) Qd))) htotal φ b hφ
    (fun i _ => tendsto_pi_nhds.mp hW i) (fun i hi => (Finset.mem_filter.mp hi).2)
    ⟨g,Finset.mem_union_right _ hg,hg',hWzero g hg⟩
  exact ⟨i,(Finset.mem_union.mp hi).resolve_right (fun ha => hi'.not_ge (hcoeff i ha)),hi',
    le_antisymm (le_of_not_gt fun hp => hiI (Finset.mem_filter.mpr ⟨hi,hp⟩)) (hWn _)⟩

/-- On reciprocal coordinates, reflection turns a degree-`n` polynomial
vanishing at zero into a polynomial of degree less than `n`. -/
theorem reflect_variation {d : ℕ} (hd : 0<d) (F : ℝ[X]) (hF0 : F.eval 0=0) (hF : F.natDegree ≤ d) :
    (reflect d F).natDegree < d := by
  have hcoeff : (reflect d F).coeff d=0 := by simp [revAt_le,coeff_zero_eq_eval_zero,hF0]
  have hnd : (reflect d F).natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hF)
  by_cases hz : reflect d F=0
  · simp [hz,hd]
  · exact lt_of_le_of_ne hnd (fun heq => (Polynomial.leadingCoeff_ne_zero.mpr hz)
      (by simpa only [leadingCoeff,heq] using hcoeff))

theorem reverse_eval {d : ℕ} {F : ℝ[X]} (hF : F.natDegree ≤ d) {e : ℝ} (he : e≠0) :
    (reflect d F).eval e=e^d*F.eval e⁻¹ := by
  have h := reflected_eval hF (inv_ne_zero he)
  rw [inv_inv,inv_pow] at h
  rw [←h]; field_simp

end ForsytheKrylov.Hermitian
