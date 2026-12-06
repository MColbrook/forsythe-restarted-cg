module
public import Krylov.HermitianSixSigns
public import Krylov.HermitianSixEndpoints
public import Krylov.HermitianReciprocalSubsequence
/-! # Limits of the dual polynomial with six positive-level nodes

Represent the retained spectrum by its reciprocal nodes. The two interior
zeros of a limiting dual quadratic lie in disjoint closed gaps. The vanishing
weights at the outer-gap endpoints then give the alternatives for every
subsequential pair of zeros.
-/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG Set
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

theorem six_dual_convergence (e : Fin 6 → ℝ) (A : Finset ℝ) (K p : ℕ → ℝ[X]) (Pe Po : ℝ[X])
    (w ν : ℕ → ℝ → ℝ) (H : ℕ → ℝ) {h : ℝ} (he : StrictMono e)
    (he0 : admissible 3 Pe) (ho0 : admissible 3 Po) (hp : ∀ k, admissible 3 (p k)) :
    let J := Finset.univ.image e
    let S := J∪A
    let D := Lagrange.nodal S id
    let d := A.card+2
    let left := ∃ g∈A, g∈Ioo (e 0) (e 1)
    let right := ∃ g∈A, g∈Ioo (e 4) (e 5)
    Disjoint J A → (∀ t∈S,t≠0) → 0<h →
    (∀ g∈A,g∈Ioo (e 0) (e 1) ∨ g∈Ioo (e 2) (e 3) ∨ g∈Ioo (e 4) (e 5)) →
    (∀ F, F=reflect 3 Pe ∨ F=reflect 3 Po → AlternatingCubic e F) →
    (∀ t∈J, Pe.eval t⁻¹*Po.eval t⁻¹=h) →
    (∀ k, 0<H k) → Tendsto H atTop (𝓝 h) → (∀ k, (K k).IsMonicOfDegree d) →
    (∀ k t, t∈S → 0<ν k t) → (∀ k t, t∈S → (K k).eval t≠0) →
    (∀ k (q : ℝ[X]), q.natDegree<d → (∑ t∈S,ν k t*(K k*q).eval t)=0) →
    (∀ k t, t∈S → ν (k+2) t*((K (k+1)).eval t)^2=H k/H (k+1)*(ν k t*((K k).eval t)^2)) →
    (∀ t∈J,Tendsto (fun k => (K (k+1)).eval t/(K k).eval t) atTop (𝓝 1)) →
    (∀ k t,t∈S → 0<w k t ∧ w k t≤1) →
    (∀ k t,t∈S → w k t*(p k).eval t⁻¹*(t⁻¹)^3=H k*(K k).eval t/D.derivative.eval t) →
    (∀ k t,t∈S → w (k+1) t=w k t*(p k).eval t⁻¹^2/H k) →
    (∀ t∈S,Tendsto (fun k => (p (2*k)).eval t⁻¹) atTop (𝓝 (Pe.eval t⁻¹))) →
    (∀ t∈S,Tendsto (fun k => (p (2*k+1)).eval t⁻¹) atTop (𝓝 (Po.eval t⁻¹))) →
    (∀ t∈A,Tendsto (fun k => w k t) atTop (𝓝 0)) →
    (∀ (φ : ℕ → ℕ) (b : ℕ) (W : ℝ → ℝ), StrictMono φ →
      (∀ t∈S,Tendsto (fun k => w (2*φ k+b) t) atTop (𝓝 (W t))) →
      (left → W (e 2)=0 ∨ W (e 4)=0) ∧ (right → W (e 1)=0 ∨ W (e 3)=0)) →
    ∃ G : ℝ[X], ∀ t,Tendsto (fun k => (K k).eval t) atTop (𝓝 (G.eval t)) := by
  intro J S D d left right hDis hnz hh hExt hCubic hProd hpos hH hKm hnu hKn horth htrans hratio hw hrec hstep hPe hPo hExtW hlog
  have hJ i : e i∈J := Finset.mem_image_of_mem e (Finset.mem_univ i)
  have h12 := he (show (1 : Fin 6)<2 by decide)
  have h23 := he (show (2 : Fin 6)<3 by decide)
  have h34 := he (show (3 : Fin 6)<4 by decide)
  let v := fun k t => (t⁻¹)^6*w k t
  have htilt (t u : ℝ) (F : ℝ[X]) (hF : admissible 3 F) (ht : t≠0) :
      (t⁻¹^6*u)*(reflect 3 F).eval t=u*F.eval t⁻¹*t⁻¹^3 := by
    rw [reverse_eval hF.2 ht]
    field_simp
  have hpve t (ht : t∈S) : Tendsto (fun k => (reflect 3 (p (2*k))).eval t) atTop (𝓝 ((reflect 3 Pe).eval t)) := by
    simpa only [reverse_eval (hp _).2 (hnz t ht),reverse_eval he0.2 (hnz t ht)] using
      (hPe t ht).const_mul (t^3)
  have hpvo t (ht : t∈S) : Tendsto (fun k => (reflect 3 (p (2*k+1))).eval t) atTop (𝓝 ((reflect 3 Po).eval t)) := by
    simpa only [reverse_eval (hp _).2 (hnz t ht),reverse_eval ho0.2 (hnz t ht)] using
      (hPo t ht).const_mul (t^3)
  have hsign := six_interior_signs e A K (fun k => reflect 3 (p k)) (reflect 3 Pe) (reflect 3 Po) v H he
    hCubic hExt hpos (fun k t ht => mul_pos (by have ht0 : t≠0 := hnz t ht; positivity : 0<t⁻¹^6) (hw k t ht).1)
    (fun k t ht => (htilt t (w k t) (p k) (hp k) (hnz t ht)).trans (hrec k t ht)) hpve hpvo
  apply six_cluster_convergence e A K ν H he hDis hExt hpos hKm hnu hKn horth htrans hratio hsign
  intro φ hφ
  have hJcard : J.card = 6 := by simp [J,Finset.card_image_of_injective _ he.injective]
  let xu := fun t : ℝ => t⁻¹
  let rz := fun t : ℝ => (xu t)⁻¹
  have hrz : rz=id := funext fun t => inv_inv t
  have hsub := reciprocal_subsequence J A 3 2 xu w p K Pe Po H h hDis (by omega)
    (show InjOn rz S from hrz ▸ injOn_id _) (fun t ht => inv_ne_zero (hnz t ht)) hh (fun k => (hpos k).ne') hKm
    (fun k t ht => ⟨(hw k t ht).1.le,(hw k t ht).2⟩)
    (fun k t ht => by change w k t*(p k).eval (xu t)*(xu t)^3=H k*(K k).eval (rz t)/(Lagrange.nodal S rz).derivative.eval (rz t); rw [hrz]; exact hrec k t ht)
    hstep hH hPe hPo hExtW hProd φ hφ
  obtain ⟨ψ,W,R,b,hψ,hb,hpar,hW,hW0,hR,hcoeff,hcoeff',hRrec⟩ := hsub
  let P := if b=0 then Pe else Po
  let P' := reflect 3 P
  have hPor : P=Pe ∨ P=Po := by by_cases h : b=0 <;> simp [P,h]
  have hPa : admissible 3 P := hPor.elim (fun h=>h ▸ he0) (fun h=>h ▸ ho0)
  have hP'or : P'=reflect 3 Pe ∨ P'=reflect 3 Po := hPor.imp (congrArg (reflect 3)) (congrArg (reflect 3))
  obtain ⟨a,ha,c,hc,g,hg,hFact⟩ := hCubic P' hP'or
  let V := fun t : ℝ => t⁻¹^6*W t
  have hRec t (ht : t∈J) : V t*P'.eval t = h*R.eval t/(Lagrange.nodal J id).derivative.eval t := by
    rw [show V t*P'.eval t=W t*P.eval t⁻¹*t⁻¹^3 from htilt t (W t) P hPa (hnz t (Finset.mem_union_left _ ht))]
    have hr := hRrec t ht
    change (W t*(xu t)^3)*P.eval (xu t)=h*R.eval (rz t)/(Lagrange.nodal J rz).derivative.eval (rz t) at hr
    rw [hrz] at hr
    convert hr using 1 <;> dsimp [xu] <;> ring
  obtain ⟨hs1,hs2,hs3,hs4⟩ := sixNodeQuadraticSigns e P' R V h a c g he ha hc hg hFact hh
    (fun t _ => mul_nonneg (by positivity) (hW0 t)) hRec
  obtain ⟨ρ,hρ,σ,hσ,hRF⟩ := sixNodeLimitQuadraticRoots R (e 1) (e 2) (e 3) (e 4) hR h12 h23 h34 hs1 hs2 hs3 hs4
  have coll (i : Fin 6) (hi : W (e i)=0) : e i=ρ ∨ e i=σ := by
    have hd : (Lagrange.nodal J id).derivative.eval (e i)≠0 := by
      change (Lagrange.nodal J id).derivative.eval (id (e i))≠0
      rw [Lagrange.eval_nodal_derivative_eval_node_eq (hJ i)]
      exact Lagrange.eval_nodal_not_at_node fun t ht h => (Finset.mem_erase.mp ht).1 h.symm
    have hr := hRec _ (hJ i)
    simp only [V,hi,mul_zero,zero_mul,hRF,eval_mul,eval_sub,eval_X,eval_C] at hr
    have hu := (div_eq_zero_iff.mp hr.symm).resolve_right hd
    have hv := (mul_eq_zero.mp hu).resolve_left hh.ne'
    simpa only [mul_eq_zero,sub_eq_zero] using hv
  let χ := fun n => φ (ψ n)/2
  have hind n : φ (ψ n)=2*χ n+b := by simpa only [χ,hpar] using (Nat.div_add_mod (φ (ψ n)) 2).symm
  have hχ : StrictMono χ := by intro i j hij; have hh := hφ (hψ hij); rw [hind i,hind j] at hh; omega
  obtain ⟨hl,hr⟩ := hlog χ b W hχ (fun t ht => by simpa only [hind] using hW t ht)
  refine ⟨ψ,ρ,σ,hψ,hρ,hσ,?_,?_,?_,?_⟩
  · change ∀ j,Tendsto _ atTop (𝓝 ((Lagrange.nodal A rz*R).coeff j)) at hcoeff
    simpa only [hrz,hRF,←mul_assoc] using hcoeff
  · change ∀ j,Tendsto _ atTop (𝓝 ((Lagrange.nodal A rz*R).coeff j)) at hcoeff'
    simpa only [hrz,hRF,←mul_assoc] using hcoeff'
  · intro h
    rcases hl h with h2|h4
    · exact Or.inl ((coll 2 h2).resolve_right (ne_of_lt (h23.trans_le hσ.1))).symm
    · exact Or.inr ((coll 4 h4).resolve_left (ne_of_gt (hρ.2.trans_lt (h23.trans h34)))).symm
  · intro h
    rcases hr h with h1|h3
    · exact Or.inl ((coll 1 h1).resolve_right (ne_of_lt ((h12.trans h23).trans_le hσ.1))).symm
    · exact Or.inr ((coll 3 h3).resolve_left (ne_of_gt (hρ.2.trans_lt h23))).symm

end ForsytheKrylov.Hermitian
