module
public import Krylov.HermitianRecovery
public import Krylov.HermitianSmallDual

/-! # The initial-grade bound for signed Hermitian residuals -/
@[expose] public section
noncomputable section
open Polynomial Filter ProofProject ForsytheCG
open scoped BigOperators Topology

namespace ForsytheKrylov.Hermitian

theorem reciprocal_data {n s : ℕ} {x : Fin (n+1) → ℝ} {y : ℕ → Fin (n+1) → ℝ}
    {p : ℕ → ℝ[X]} (hord : StrictMono (fun i ↦ (x i)⁻¹)) (hx0 : ∀ i, x i ≠ 0)
    (hs : s < n+1) (r : SignedRun s x y p) (hy : ∀ k i, 0 < y k i^2) :
    let z := fun i ↦ (x i)⁻¹
    let H := fun k ↦ energy x (weights y k) (p k)
    ∃ (K : ℕ → ℝ[X]) (c : Fin (n+1) → ℝ), Nonempty (DualData z K (n-s)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ k i, y k i^2*(p k).eval (x i) = H k*c i*(K k).eval (z i)) ∧
      (∀ k i, H (k+1)*(K (k+1)).eval (z i) = (p k).eval (x i)*(p (k+1)).eval (x i)*(K k).eval (z i)) := by
  classical
  intro z H
  have hzin : Function.Injective z := hord.injective
  have hin : Function.Injective x := fun i j h ↦ hzin (congrArg Inv.inv h)
  let A := Lagrange.nodal Finset.univ z
  let B i := A.derivative.eval (z i)
  let v k i := x i^(2*s)*weights y k i
  let ν k i := (B i^2*v k i)⁻¹
  obtain ⟨K,hm,hr,ho,ht,hw⟩ := reciprocal_dual_orbit hin hx0 (by simpa using hs)
    hy r.minimum r.positive r.weight_step
  have hB i : B i ≠ 0 := by
    have hh := Lagrange.nodalWeight_ne_zero hzin.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at hh
    exact fun hz ↦ hh (by change (B i)⁻¹ = 0; rw [hz,inv_zero])
  let c i := (B i*x i^s)⁻¹
  have hc i : c i ≠ 0 := inv_ne_zero (mul_ne_zero (hB i) (pow_ne_zero s (hx0 i)))
  have hrel (k i) : y k i^2*(p k).eval (x i) = H k*c i*(K k).eval (z i) := by
    have h := hr k i
    change x i^(2*s)*y k i^2*(reflect s (p k)).eval (z i) = H k*(K k).eval (z i)/B i at h
    rw [show 2*s=s*2 by omega,pow_mul] at h
    rw [←reflected_eval (r.minimum k).1.2 (hx0 i)]
    change y k i^2*((reflect s (p k)).eval (z i)*x i^s) = H k*(B i*x i^s)⁻¹*(K k).eval (z i)
    field_simp [hB i,hx0 i] at h ⊢
    linear_combination h
  have hp k i : (p k).eval (x i) ≠ 0 := by
    intro he
    have h := r.step k i
    rw [he,zero_mul,zero_div] at h
    simpa [h] using hy (k+1) i
  have hK k i : (K k).eval (z i) ≠ 0 := by
    intro he
    have h := hrel k i
    rw [he,mul_zero] at h
    exact (mul_ne_zero (hy k i).ne' (hp k i)) h
  have hd : Fintype.card (Fin (n+1))-s-1 = n-s := by simp; omega
  let N k t := ν k (Function.invFun z t)
  have hN k i : N k (z i) = ν k i := by simp [N,Function.leftInverse_invFun hzin i]
  have hν k i : 0 < ν k i := by
    change 0 < (B i^2*(x i^(2*s)*y k i^2))⁻¹
    rw [show 2*s=s*2 by omega,pow_mul]
    exact inv_pos.mpr (mul_pos (sq_pos_of_ne_zero (hB i))
      (mul_pos (sq_pos_of_ne_zero (pow_ne_zero s (hx0 i))) (hy k i)))
  refine ⟨K,c,⟨⟨N,(fun k ↦ H k/H (k+1)),hord,(fun k ↦ (hm k).1),
    (fun k ↦ (hm k).2.trans hd),?_,?_,?_,(fun k ↦ div_pos (r.positive _) (r.positive _)),?_⟩⟩,
    hc,hrel,ht⟩
  · intro k t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hN]; exact hν k i
  · intro k t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hK k i
  · intro k q hq
    have h := ho k q (show q.degree < ↑(Fintype.card (Fin (n+1))-s-1) by
      rw [hd]; exact degree_le_natDegree.trans_lt (by exact_mod_cast hq))
    rw [finiteMoment,Finset.sum_image (fun i _ j _ e ↦ hzin e)]
    simp only [hN,eval_mul,← mul_assoc]
    exact h
  · intro k t hmem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
    rw [hN,hN]
    have h : ν (k+2) i = H k/H (k+1)*ν k i*((K k).eval (z i)/(K (k+1)).eval (z i))^2 := hw k i
    rw [h, div_pow]
    field_simp [hK (k+1) i]

private theorem eval_limit {s : ℕ} {q : ℕ → ℝ[X]} {Q : ℝ[X]}
    (hd : ∀ k, (q k).natDegree ≤ s) (hQ : Q.natDegree ≤ s)
    (ht : ∀ j, Tendsto (fun k ↦ (q k).coeff j) atTop (𝓝 (Q.coeff j))) (t : ℝ) :
    Tendsto (fun k ↦ (q k).eval t) atTop (𝓝 (Q.eval t)) := by
  have he k := (q k).eval_eq_sum_range' (Nat.lt_succ_of_le (hd k)) t
  rw [Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  simp only [he]
  exact tendsto_finsetSum _ fun j _ ↦ (ht j).mul_const _

theorem sorted_grade_parity {n s : ℕ} {x : Fin (n+1) → ℝ} {y : ℕ → Fin (n+1) → ℝ}
    {p : ℕ → ℝ[X]} (hord : StrictMono (fun i ↦ (x i)⁻¹)) (hx0 : ∀ i, x i ≠ 0)
    (hgrade : n+1 ≤ s+3) (r : SignedRun s x y p) (hy : ∀ k i, 0 < y k i^2) :
    ∃ ye yo, Tendsto (fun k ↦ y (2*k)) atTop (𝓝 ye) ∧
      Tendsto (fun k ↦ y (2*k+1)) atTop (𝓝 yo) := by
  classical
  let z := fun i ↦ (x i)⁻¹
  have hx : Function.Injective x := fun i j h ↦ hord.injective (congrArg Inv.inv h)
  by_cases minimal : ∀ (φ : ℕ → ℕ) (u : Fin (n+1) → ℝ), StrictMono φ →
      Tendsto (y ∘ φ) atTop (𝓝 u) → (activeValues x (fun i ↦ u i^2)).card ≤ s+1
  · exact minimal_support_parity hx hx0 r minimal
  push Not at minimal
  obtain ⟨φ,u,hφ,hφu,hbig⟩ := minimal
  let J := Finset.univ.filter (fun i ↦ 0 < u i^2)
  have hj : s+1 < J.card := by
    simpa only [activeValues,Finset.card_image_of_injective _ hx] using hbig
  have hju := Finset.card_le_univ J
  rw [Fintype.card_fin] at hju
  have hs : s < n+1 := by omega
  let H := fun k ↦ energy x (weights y k) (p k)
  obtain ⟨h,_,Pe,Po,hh,_,hH,_,he,ho,hpe,hpo,_,_,hq⟩ :=
    polynomial_limits hx hx0 (fun k i ↦ sq_nonneg _) r.unit r.minimum r.positive r.weight_step
  let Q := Pe*Po
  have hdeg : Q.natDegree ≤ 2*s :=
    (natDegree_mul_le.trans (Nat.add_le_add he.2 ho.2)).trans_eq (by omega)
  have hlim (u : Fin (n+1) → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hu : Tendsto (y ∘ φ) atTop (𝓝 u)) (i : Fin (n+1)) (hi : u i ≠ 0) :
      Q.eval (x i) = h := by
    have hW : Tendsto (weights y ∘ φ) atTop (𝓝 (fun j ↦ u j^2)) :=
      tendsto_pi_nhds.mpr fun j ↦ (tendsto_pi_nhds.mp hu j).pow 2
    have hS := support_of_limits hx0 (fun k i ↦ sq_nonneg _) r.unit r.minimum r.positive
      r.weight_step (by simp [Q,he.1,ho.1] : Q.eval 0 = 1) hdeg hH hq _ φ hφ.tendsto_atTop hW
    exact hS.1 _ (Finset.mem_image_of_mem x (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i,sq_pos_of_ne_zero hi⟩))
  let E := Finset.univ.filter (fun i ↦ Q.eval (x i) ≠ h)
  have hjsub : J ⊆ Finset.univ.filter (fun i ↦ Q.eval (x i) = h) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlim u φ hφ hφu i
      (sq_pos_iff.mp (Finset.mem_filter.mp hi).2)⟩
  have hcE : E.card ≤ 1 := by
    have hcount := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n+1)))) (fun i ↦ Q.eval (x i) = h)
    rw [Finset.card_univ,Fintype.card_fin] at hcount
    have hle := Finset.card_le_card hjsub
    change (Finset.univ.filter (fun i ↦ Q.eval (x i) = h)).card+E.card = n+1 at hcount
    omega
  obtain ⟨K,c,⟨D⟩,hc,hrel,ht⟩ := reciprocal_data hord hx0 hs r hy
  have hKe k i : (K k).eval (z i) ≠ 0 := D.nonzero k (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i))
  have hqval i := eval_limit (q := fun k ↦ p k*p (k+1)) (fun k ↦
    (natDegree_mul_le.trans (Nat.add_le_add (r.minimum k).1.2 (r.minimum (k+1)).1.2)).trans_eq
      (by omega : s+s=2*s)) hdeg hq (x i)
  have hratio (i) (hi : i ∉ E) :
      ∀ᶠ k in atTop, 0 < (K (k+1)).eval (z i)/(K k).eval (z i) := by
    have hlevel : Q.eval (x i) = h := by simpa [E] using hi
    have heq k : (p k*p (k+1)).eval (x i)/H (k+1) = (K (k+1)).eval (z i)/(K k).eval (z i) := by
      apply (div_eq_div_iff (r.positive _).ne' (hKe _ _)).mpr
      rw [eval_mul]
      exact (ht k i).symm.trans (mul_comm _ _)
    have htop : Tendsto (fun k : ℕ ↦ k+1) atTop atTop := tendsto_add_atTop_nat 1
    have hr := ((hqval i).div (hH.comp htop) hh.ne').congr (fun k ↦ heq k)
    apply hr.eventually_const_lt
    rw [hlevel,div_self hh.ne']; exact zero_lt_one
  have hvan (i) (hi : i ∈ E) : Tendsto (fun k ↦ (K k).eval (z i)) atTop (𝓝 0) := by
    have hz := zero_coordinate r.unit i (fun v ψ hψ hv ↦ by_contra fun hn ↦
      (Finset.mem_filter.mp hi).2 (hlim v ψ hψ hv i hn))
    have hsuc : Tendsto (fun k ↦ y (k+1) i) atTop (𝓝 0) := hz.comp (tendsto_add_atTop_nat 1)
    have hk := (((hz.mul hsuc).mul hH.sqrt).div (hH.mul_const (c i)) (mul_ne_zero hh.ne' (hc i)))
    simp only [zero_mul,zero_div] at hk
    apply hk.congr
    intro k
    apply (div_eq_iff (mul_ne_zero (r.positive _).ne' (hc i))).mpr
    change y k i*y (k+1) i*Real.sqrt (H k) = (K k).eval (z i)*(H k*c i)
    rw [show y k i*y (k+1) i*Real.sqrt (H k) = y k i^2*(p k).eval (x i) by
      rw [r.step k i]; change _*(_*_/Real.sqrt (H k))*Real.sqrt (H k) = _
      rw [mul_assoc,div_mul_cancel₀ _ (show Real.sqrt (H k) ≠ 0 from
        (Real.sqrt_pos.mpr (r.positive k)).ne')]; ring,
      hrel,mul_comm]
  obtain ⟨L,hL⟩ := D.eventual_signs (by omega) E hcE hratio hvan
  have phase (a : ℕ) (P : ℝ[X]) (hd : P.natDegree ≤ s)
      (hp : ∀ t, Tendsto (fun k ↦ (p (2*k+a)).coeff t) atTop (𝓝 (P.coeff t)))
      (hn : ∀ i, Q.eval (x i) = h → P.eval (x i) ≠ 0) :
      ∃ v, Tendsto (fun k ↦ y (2*k+a)) atTop (𝓝 v) := by
    let ind (k : ℕ) := 2*k+a
    have hm : StrictMono ind := strictMono_nat_of_lt_succ (by intro k; dsimp [ind]; omega)
    obtain ⟨W,hW⟩ := weight_recovery_phase (y := fun k ↦ y (ind k)) (fun k ↦ r.unit _)
      (fun k ↦ H (ind k)) (fun k i ↦ (p (ind k)).eval (x i)) (fun k i ↦ (K (ind k)).eval (z i))
      c (fun i ↦ P.eval (x i)) (fun i ↦ Q.eval (x i)) (fun k i ↦ hrel _ i)
      (hH.comp hm.tendsto_atTop) (fun i ↦ eval_limit (fun k ↦ (r.minimum (ind k)).1.2) hd hp (x i))
      hn (fun v ψ hψ hv ↦ hlim v (ind ∘ ψ) (hm.comp hψ) hv)
      (fun i ↦ ⟨L (z i),(hL _).comp hm.tendsto_atTop⟩)
    apply signed_of_squared (fun k ↦ r.unit (ind k)) _ W hW
    apply (r.two_step_dist.comp hm.tendsto_atTop).congr
    intro k
    simp only [Function.comp_apply,ind]; congr 2; omega
  have hne (i) (hi : Q.eval (x i) = h) : Pe.eval (x i) ≠ 0 ∧ Po.eval (x i) ≠ 0 :=
    mul_ne_zero_iff.mp (show Pe.eval (x i)*Po.eval (x i) ≠ 0 by rw [←eval_mul]; exact hi ▸ hh.ne')
  obtain ⟨ye,hye⟩ := phase 0 Pe he.2 (by simpa using hpe) (fun i hi ↦ (hne i hi).1)
  obtain ⟨yo,hyo⟩ := phase 1 Po ho.2 hpo (fun i hi ↦ (hne i hi).2)
  exact ⟨ye,yo,by simpa using hye,hyo⟩

end ForsytheKrylov.Hermitian
