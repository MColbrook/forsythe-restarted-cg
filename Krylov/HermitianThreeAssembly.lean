module
public import Krylov.HermitianShadowTransport

/-! Reduction of arbitrary cubic restarts to the five- and six-node cases. -/
@[expose] public section
noncomputable section
open Filter Set Polynomial
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian
def CubicFace (m : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → ℝ) (y : ℕ → I → ℝ) (p : ℕ → ℝ[X])
    (h : ℝ) (Q : ℝ[X]) (J : Finset I), Function.Injective x → (∀ i, x i≠0) →
    SignedRun 3 x y p → (∀ k i, 0 < weights y k i) → 0 < h → h < 1 →
    Q.natDegree ≤ 6 → Q.eval 0=1 →
    Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h) →
    (∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j))) →
    J.card=m → (∀ i ∈ J, Q.eval (x i)=h) → (∀ i ∉ J, Q.eval (x i)=-h) →
    ∃ W, Tendsto (fun k => weights y (2*k)) atTop (𝓝 W)

theorem three_of_faces (five : CubicFace 5) (six : CubicFace 6) {I : Type} [Fintype I]
    {x : I → ℝ} {y : ℕ → I → ℝ} {p : ℕ → ℝ[X]} (hx : Function.Injective x) (hx0 : ∀ i, x i≠0)
    (r : SignedRun 3 x y p) :
    ∃ e o, Tendsto (fun k => y (2*k)) atTop (𝓝 e) ∧ Tendsto (fun k => y (2*k+1)) atTop (𝓝 o) := by
  classical
  obtain ⟨h,_,Pe,Po,hh,_,hH,_,he,ho,_,_,_,_,hQ⟩ :=
    polynomial_limits hx hx0 (fun k i => sq_nonneg (y k i)) r.unit r.minimum r.positive r.weight_step
  let Q := Pe*Po
  have hd : Q.natDegree ≤ 6 := natDegree_mul_le.trans (Nat.add_le_add he.2 ho.2)
  have h0 : Q.eval 0=1 := by simp [Q,he.1,ho.1]
  have h1 := strict_energy_limit (by decide : 2 ≤ 3) hx0 (fun k i => sq_nonneg (y k i)) r.unit r.minimum hH
  let S := Map.retained x (weights y) Q h
  obtain ⟨w,_,f,hf,hw⟩ := (Map.return_regular (by decide) hx hx0 r).1.tendsto_subseq
    (x:=weights y) (fun k => subset_closure (mem_range_self k))
  have supp := support_of_limits hx0 (fun k i => sq_nonneg (y k i)) r.unit r.minimum r.positive r.weight_step
    h0 hd hH hQ _ _ hf.tendsto_atTop hw
  have inside : activeValues x w ⊆ S.image x := by
    intro t ht; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    have hwpos := (Finset.mem_filter.mp hi).2
    have ht' := supp.1 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      positive_at_every_step r hf.tendsto_atTop hw i hwpos,by rw [ht']⟩,rfl⟩
  have hcard := supp.2.1.trans ((Finset.card_le_card inside).trans Finset.card_image_le)
  apply retained_parity_of_classification (by decide) (by decide) hx hx0 r hh hd h0 hH hQ hcard
  intro u a run pos hHu hQu
  let μ := fun i : S => x i
  let J := Finset.univ.filter fun i : S => Q.eval (μ i)=h
  have hμ : Function.Injective μ := hx.comp Subtype.val_injective
  have hμ0 (i : S) : μ i≠0 := hx0 i
  have hj (i : S) (hi : i ∈ J) : Q.eval (μ i)=h := (Finset.mem_filter.mp hi).2
  have hg (i : S) (hi : i ∉ J) : Q.eval (μ i)=-h := by
    have hs : Q.eval (μ i)^2=h^2 := (Finset.mem_filter.mp i.property).2.2
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left (fun eq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))
  let D := Q-Polynomial.C h
  have hdne : D≠0 := by
    intro heq
    have := congrArg (Polynomial.eval 0) heq
    simp [D,h0] at this
    linarith
  have hsub : J.image μ ⊆ D.roots.toFinset := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    rw [Multiset.mem_toFinset,mem_roots hdne]; simp [IsRoot,D,hj i hi]
  have hj6 := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' D).trans ((natDegree_sub_le _ _).trans (max_le hd (by simp)))))
  rw [Finset.card_image_of_injective _ hμ] at hj6
  by_cases hv : J.card=5
  · exact five S μ u a h Q J hμ hμ0 run pos hh h1 hd h0 hHu hQu hv hj hg
  by_cases hu : J.card=6
  · exact six S μ u a h Q J hμ hμ0 run pos hh h1 hd h0 hHu hQu hu hj hg
  obtain ⟨e,o,he,_⟩ := minimal_support_parity hμ hμ0 run (fun seq v hs hlim => by
    have hwlim : Tendsto (weights u ∘ seq) atTop (𝓝 (fun i => v i^2)) :=
      tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hlim i).pow 2
    have supp' := support_of_limits hμ0 (fun k i => sq_nonneg (u k i)) run.unit run.minimum
      run.positive run.weight_step h0 hd hHu hQu _ _ hs.tendsto_atTop hwlim
    have hsub' : activeValues μ (fun i => v i^2) ⊆ J.image μ := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp,supp'.1 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩,rfl⟩
    exact (Finset.card_le_card hsub').trans (Finset.card_image_le.trans (by omega)))
  exact ⟨fun i => e i^2,tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp he i).pow 2⟩

end ForsytheKrylov.Hermitian
