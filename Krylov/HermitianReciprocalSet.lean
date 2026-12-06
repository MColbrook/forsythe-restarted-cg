module
public import Krylov.HermitianReciprocalSubsequence
public import Krylov.HermitianTwo
/-! # Reciprocal dual data on the finite set of real spectral nodes -/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG Set
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem reciprocal_set_data_with_primal {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i≠0) (r : SignedRun s x y p)
    (hs : s<Fintype.card ι) (hy : ∀ k i, 0<weights y k i) :
    let z := fun i => (x i)⁻¹
    let S := Finset.univ.image z
    let D := Lagrange.nodal S id
    let H := fun k => energy x (weights y k) (p k)
    let d := Fintype.card ι-s-1
    ∃ (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ), (∀ k, (K k).IsMonicOfDegree d) ∧
      (∀ k t, t∈S → 0<ν k t) ∧ (∀ k t, t∈S → (K k).eval t ≠0) ∧
      (∀ k (q : ℝ[X]), q.natDegree<d → (∑ t∈S,ν k t*(K k*q).eval t)=0) ∧
      (∀ k t, t∈S → ν (k+2) t*((K (k+1)).eval t)^2=(H k/H (k+1))*(ν k t*((K k).eval t)^2)) ∧
      (∀ k i, weights y k i*(p k).eval (x i)*x i^s=H k*(K k).eval (z i)/D.derivative.eval (z i)) ∧
      (∀ k i, H (k+1)*(K (k+1)).eval (z i)=(p k*p (k+1)).eval (x i)*(K k).eval (z i)) ∧
      (∀ k t,t∈S → ν k t*(K k).eval t=(reflect s (p k)).eval t/(H k*D.derivative.eval t)) := by
  intro z S D H d
  have hz : Function.Injective z := inv_injective.comp hx
  have hD : D=Lagrange.nodal Finset.univ z := by
    simp only [D,S,Lagrange.nodal,Finset.prod_image hz.injOn,id_eq]
  let B := fun i => D.derivative.eval (z i)
  let v := fun k i => x i^(2*s)*weights y k i
  let ν := fun k i => ((B i)^2*v k i)⁻¹
  have hv k i : 0<v k i := by
    change 0<x i^(2*s)*_
    rw [show 2*s=s*2 by omega,pow_mul]
    exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ (hx0 i))) (hy k i)
  have hB i : B i ≠ 0 := by
    dsimp only [B]; rw [hD]
    have ht := Lagrange.nodalWeight_ne_zero hz.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at ht
    exact fun h0 => ht (by rw [h0,inv_zero])
  obtain ⟨K,hK,hrel,horth,htrans,hstep⟩ := reciprocal_dual_orbit hx hx0 hs hy r.minimum r.positive r.weight_step
  have hrec k i : weights y k i*(p k).eval (x i)*x i^s=H k*(K k).eval (z i)/B i := by
    have hr := hrel k i
    rw [←hD] at hr
    change v k i*(reflect s (p k)).eval (z i)=_ at hr
    rw [←hr,←reflected_eval (r.minimum k).1.2 (hx0 i)]
    simp only [v,z,show 2*s=s*2 by omega,pow_mul]; ring
  have hne k i : (K k).eval (z i) ≠0 := by
    intro hn
    have ht := hrec k i
    rw [hn,mul_zero,zero_div] at ht
    obtain h0 | h0 := mul_eq_zero.mp ht
    · have h0' := (mul_eq_zero.mp h0).resolve_left (hy k i).ne'
      have hnext := r.weight_step k i
      rw [h0',zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div] at hnext
      exact (hy (k+1) i).ne' hnext
    · exact pow_ne_zero _ (hx0 i) h0
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hs)
  let N := fun k t => ν k (Function.invFun z t)
  have hN k i : N k (z i)=ν k i := by simp [N,Function.leftInverse_invFun hz i]
  refine ⟨K,N,fun k => ⟨(hK k).2,(hK k).1⟩,?_,?_,?_,?_,hrec,fun k i => by simpa only [eval_mul] using htrans k i,?_⟩
  · intro k t ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hN]; exact inv_pos.mpr (mul_pos (sq_pos_of_ne_zero (hB i)) (hv k i))
  · intro k t ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; exact hne k i
  · intro k q hq
    rw [show S=Finset.univ.image z from rfl,Finset.sum_image hz.injOn]
    simp only [hN,eval_mul,←mul_assoc]
    have h := horth k q (degree_le_natDegree.trans_lt (by exact_mod_cast hq))
    simpa only [ν,B,hD,v,z] using h
  · intro k t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hN,hN]
    have ht : ν (k+2) i=H k/H (k+1)*ν k i*((K k).eval (z i)/(K (k+1)).eval (z i))^2 := by
      simpa only [ν,B,hD,v,z,H] using hstep k i
    rw [ht,div_pow]
    field_simp [hne (k+1) i]
    <;> ring

  · intro k t ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hN]
    change (B i^2*v k i)⁻¹*(K k).eval (z i)=(reflect s (p k)).eval (z i)/(H k*B i)
    have hr := hrel k i
    rw [←hD] at hr
    change v k i*(reflect s (p k)).eval (z i)=H k*(K k).eval (z i)/B i at hr
    have hH0 : H k≠0 := (r.positive k).ne'
    field_simp [hB i,(hv k i).ne',hH0] at hr ⊢
    linear_combination -hr

theorem reciprocal_set_data {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i≠0) (r : SignedRun s x y p)
    (hs : s<Fintype.card ι) (hy : ∀ k i, 0<weights y k i) :
    let z := fun i => (x i)⁻¹
    let S := Finset.univ.image z
    let D := Lagrange.nodal S id
    let H := fun k => energy x (weights y k) (p k)
    let d := Fintype.card ι-s-1
    ∃ (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ), (∀ k, (K k).IsMonicOfDegree d) ∧
      (∀ k t, t∈S → 0<ν k t) ∧ (∀ k t, t∈S → (K k).eval t ≠0) ∧
      (∀ k (q : ℝ[X]), q.natDegree<d → (∑ t∈S,ν k t*(K k*q).eval t)=0) ∧
      (∀ k t, t∈S → ν (k+2) t*((K (k+1)).eval t)^2=(H k/H (k+1))*(ν k t*((K k).eval t)^2)) ∧
      (∀ k i, weights y k i*(p k).eval (x i)*x i^s=H k*(K k).eval (z i)/D.derivative.eval (z i)) ∧
      (∀ k i, H (k+1)*(K (k+1)).eval (z i)=(p k*p (k+1)).eval (x i)*(K k).eval (z i)) := by
  obtain ⟨K,ν,h1,h2,h3,h4,h5,h6,h7,_⟩ := reciprocal_set_data_with_primal hx hx0 r hs hy
  exact ⟨K,ν,h1,h2,h3,h4,h5,h6,h7⟩

theorem coefficient_eval_limit {d : ℕ} {p : ℕ → ℝ[X]} {P : ℝ[X]} (hd : ∀ k, (p k).natDegree≤d)
    (hP : P.natDegree≤d) (hc : ∀ j, Tendsto (fun k => (p k).coeff j) atTop (𝓝 (P.coeff j)))
    (t : ℝ) : Tendsto (fun k => (p k).eval t) atTop (𝓝 (P.eval t)) := by
  have hw k := (p k).eval_eq_sum_range' (Nat.lt_succ_of_le (hd k)) t
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [hw]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul_const _

end ForsytheKrylov.Hermitian
