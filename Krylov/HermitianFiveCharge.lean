module
public import Krylov.HermitianReciprocalSet
public import Krylov.HermitianRecovery

/-! Failure of convergence when the positive level has s+2 nodes
requires a subsequence of one parity charging every one of them. -/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type} [Fintype ι]

theorem full_charge_or_even_limit {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i≠0) (r : SignedRun s x y p)
    (J : Finset ι) (hJ : J.card=s+2) {Q : ℝ[X]} {h : ℝ}
    (hlevel : ∀ i, Q.eval (x i)=h → i∈J) (hQ0 : Q.eval 0=1) (hd : Q.natDegree≤2*s)
    (hH : Tendsto (fun k ↦ energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k ↦ (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j))) :
    (∃ W, Tendsto (fun k ↦ weights y (2*k)) atTop (𝓝 W)) ∨
    ∃ (φ : ℕ → ℕ) (b : ℕ) (W : ι → ℝ), StrictMono φ ∧ b≤1 ∧
      Tendsto (fun k ↦ weights y (2*φ k+b)) atTop (𝓝 W) ∧ ∀ i∈J, 0<W i := by
  by_cases hsmall : ∀ (seq : ℕ → ℕ) (v : ι → ℝ), StrictMono seq →
      Tendsto (y ∘ seq) atTop (𝓝 v) → (activeValues x (fun i ↦ v i^2)).card ≤ s+1
  · obtain ⟨e,_,he,_⟩ := minimal_support_parity hx hx0 r hsmall
    exact Or.inl ⟨fun i ↦ e i^2,tendsto_pi_nhds.mpr fun i ↦ (tendsto_pi_nhds.mp he i).pow 2⟩
  push Not at hsmall
  obtain ⟨seq,v,hseq,hy,hlarge⟩ := hsmall
  let W := fun i ↦ v i^2
  let T := Finset.univ.filter fun i ↦ 0<W i
  have hw : Tendsto (weights y ∘ seq) atTop (𝓝 W) :=
    tendsto_pi_nhds.mpr fun i ↦ (tendsto_pi_nhds.mp hy i).pow 2
  have hsupp := (support_of_limits hx0 (fun k i ↦ sq_nonneg (y k i)) r.unit r.minimum r.positive
    r.weight_step hQ0 hd hH hQ W seq hseq.tendsto_atTop hw).1
  have hsub : T ⊆ J := by
    intro i hi
    exact hlevel i (hsupp (x i) (Finset.mem_image_of_mem x hi))
  have hcard : s+1<T.card := by
    simpa [activeValues,T,W,Finset.card_image_of_injective _ hx] using hlarge
  have heq : T=J := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hfull i (hi : i∈J) : 0<W i := (Finset.mem_filter.mp (heq ▸ hi : i∈T)).2
  have fixpar : ∃ (ψ : ℕ → ℕ) (b : ℕ), StrictMono ψ ∧ b≤1 ∧ ∀ n, seq (ψ n)%2=b := by
    by_cases e : ∃ᶠ n in atTop, seq n%2=0
    · obtain ⟨ψ,hψ,hψ'⟩ := extraction_of_frequently_atTop e
      exact ⟨ψ,0,hψ,by decide,hψ'⟩
    · have o : ∃ᶠ n in atTop, seq n%2=1 := ((not_frequently.mp e).mono fun n hn ↦
        (Nat.mod_two_eq_zero_or_one (seq n)).resolve_left hn).frequently
      obtain ⟨ψ,hψ,hψ'⟩ := extraction_of_frequently_atTop o
      exact ⟨ψ,1,hψ,le_rfl,hψ'⟩
  obtain ⟨ψ,b,hψ,hb,hs⟩ := fixpar
  let φ := fun k ↦ seq (ψ k)/2
  have split k : 2*φ k+b=seq (ψ k) := by
    simpa only [φ,hs k] using Nat.div_add_mod (seq (ψ k)) 2
  have hφ : StrictMono φ := by
    intro j k hjk
    have := hseq (hψ hjk)
    rw [←split j,←split k] at this; omega
  refine Or.inr ⟨φ,b,W,hφ,hb,?_,hfull⟩
  simpa only [split,Function.comp_def] using hw.comp hψ.tendsto_atTop

end ForsytheKrylov.Hermitian
