module

public import RestartedCG.PolynomialRootSeparationStatement

@[expose] public section


namespace ForsytheCG

open Polynomial

private noncomputable def rootProduct (s : Multiset ℂ) : ℂ[X] :=
  (s.map (fun z ↦ X - C z)).prod

private theorem coprimeRootProduct (p : ℂ[X]) (s : Multiset ℂ)
    (h : ∀ z ∈ s, IsCoprime p (X - C z)) : IsCoprime p (rootProduct s) := by
  induction s using Multiset.induction_on with
  | empty =>
    change IsCoprime p 1
    exact ⟨0, 1, by simp⟩
  | @cons a s ih =>
    change IsCoprime p ((Multiset.map (fun z : ℂ ↦ X - C z) (a ::ₘ s)).prod)
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul_right
      (ih fun z hz ↦ h z (Multiset.mem_cons_of_mem hz))

private theorem coprimeRootProducts (s t : Multiset ℂ)
    (h : ∀ x ∈ s, ∀ y ∈ t, x ≠ y) : IsCoprime (rootProduct s) (rootProduct t) := by
  apply coprimeRootProduct
  intro y hy
  rw [isCoprime_comm]
  apply coprimeRootProduct
  intro x hx
  exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (h x hx y hy).symm).isUnit

theorem polynomialRootSeparation : PolynomialRootSeparation := by
  intro f α hα hα1 hf
  classical
  let r := f.roots
  let radii := r.toFinset.image (fun z : ℂ ↦ ‖z‖)
  obtain ⟨ρ, hInterval, hAway⟩ :=
    (Set.Ioo_infinite hα1).exists_notMem_finset radii
  have hρ : 0 < ρ := hα.trans_lt hInterval.1
  let s := r.filter (fun z : ℂ ↦ ‖z‖ < ρ)
  let t := r.filter (fun z : ℂ ↦ ¬ ‖z‖ < ρ)
  let p := rootProduct s
  let q := rootProduct t
  have hIn (z : ℂ) (hz : z ∈ s) : ‖z‖ < ρ := (Multiset.mem_filter.1 hz).2
  have hOut (z : ℂ) (hz : z ∈ t) : ρ < ‖z‖ := by
    have hz' := Multiset.mem_filter.1 hz
    refine lt_of_le_of_ne (le_of_not_gt hz'.2) ?_
    intro he
    exact hAway (Finset.mem_image.2 ⟨z, Multiset.mem_toFinset.2 hz'.1, he.symm⟩)
  have hs : s + t = r := Multiset.filter_add_not _ _
  have hp : p.Monic := monic_multisetProd_X_sub_C s
  have hq : q.Monic := monic_multisetProd_X_sub_C t
  have hsplit : f = p * q := by
    have hfSplit : f.Splits := IsAlgClosed.splits f
    rw [hfSplit.eq_prod_roots_of_monic hf, ← show s + t = f.roots from hs,
      Multiset.map_add, Multiset.prod_add] <;> rfl
  refine ⟨ρ, p, q, hInterval.1, hInterval.2, hp, hq, hsplit,
    coprimeRootProducts s t (fun x hx y hy hxy ↦ ?_), ?_, ?_, ?_⟩
  · have h : ‖x‖ < ρ := hIn x hx
    exact (not_lt_of_ge (hOut y hy).le) (hxy ▸ h)
  · apply coprimeRootProduct
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      have hh : ρ < 0 := by simpa using hOut 0 hz
      exact (not_lt_of_ge hρ.le) hh
    simpa using (isCoprime_X_sub_C_of_isUnit_sub
      (a := (0 : ℂ)) (b := z) (sub_ne_zero.mpr (Ne.symm hz0)).isUnit)
  · intro z hz
    have hz' := (mem_roots hp.ne_zero).2 hz
    change z ∈ (rootProduct s).roots at hz'
    rw [rootProduct, roots_multiset_prod_X_sub_C] at hz'
    exact hIn z hz'
  · intro z hz
    have hz' := (mem_roots hq.ne_zero).2 hz
    change z ∈ (rootProduct t).roots at hz'
    rw [rootProduct, roots_multiset_prod_X_sub_C] at hz'
    exact hOut z hz'

end ForsytheCG
