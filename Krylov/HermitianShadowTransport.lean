module
public import Krylov.HermitianTwo

/-! The asymptotic energy and polynomial product on an exact retained face. -/
@[expose] public section
noncomputable section
open Filter Set Polynomial RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type} [Fintype ι]

private theorem transfer_close {E : Type*} [MetricSpace E] {f g : ℕ → E} {v : E}
    (hf : Tendsto f atTop (𝓝 v)) (hd : Tendsto (fun n => dist (f n) (g n)) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 v) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hd.add (tendsto_iff_dist_tendsto_zero.mp hf)
  rw [zero_add] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (f n) _).trans_eq
    (by rw [dist_comm (g n) (f n)])) h

theorem retained_parity_of_classification {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 0 < s) (hs3 : s ≤ 3) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    {Q : ℝ[X]} {h : ℝ} (hh : 0 < h) (hdeg : Q.natDegree ≤ 2*s) (hQ0 : Q.eval 0=1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j))) :
    let S := Map.retained x (weights y) Q h
    let μ := fun i : S => x i
    s+1 ≤ S.card →
    (∀ (u : ℕ → S → ℝ) (a : ℕ → ℝ[X]), SignedRun s μ u a → (∀ k i, 0 < weights u k i) →
      Tendsto (fun k => energy μ (weights u k) (a k)) atTop (𝓝 h) →
      (∀ j, Tendsto (fun k => (a k*a (k+1)).coeff j) atTop (𝓝 (Q.coeff j))) →
      ∃ W, Tendsto (fun k => weights u (2*k)) atTop (𝓝 W)) →
    ∃ ye yo, Tendsto (fun k => y (2*k)) atTop (𝓝 ye) ∧ Tendsto (fun k => y (2*k+1)) atTop (𝓝 yo) := by
  classical
  intro S mu hc1 finish
  by_cases hsmall : S.card ≤ s+3
  · exact small_retained_parity hs hx hx0 r hh hdeg hQ0 hH hQ hc1 hsmall
  have hbig : 2*s < S.card := by omega
  obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  let b' : S := ⟨b,hb⟩
  have hn : Nonempty {i : ↥S // i≠b'} := ⟨⟨⟨c,hc⟩,fun h => hbc (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨v,N,hv,hp,htrack⟩ := Map.retained_orbit hs hx hx0 r hh hdeg hQ0 hH hQ b' hn
  have hm : Function.Injective mu := hx.comp Subtype.val_injective
  have hm0 (i : S) : mu i ≠ 0 := hx0 i
  obtain ⟨u,a,run,hw⟩ := Map.realize_even hs hm hm0 (by simpa using (Nat.le_succ s).trans hc1) v hv hp
  let E := extendWeightsByZero S
  have hE : Continuous E := by
    apply continuous_pi; intro i
    by_cases hi : i∈S
    · simpa only [E,extendWeightsByZero,dite_eq_left hi] using (continuous_apply (⟨i,hi⟩ : S) : Continuous fun v : S → ℝ => v ⟨i,hi⟩)
    · simp [E,extendWeightsByZero,hi,continuous_const]
  have pos (k) (i : S) : 0 < weights u k i := by
    rcases Nat.even_or_odd' k with ⟨n,rfl|rfl⟩
    · rw [hw]; exact ((hp n).2.2.2.2 i).1
    · rw [← (Map.actual hs hm hm0 run _).2.2,hw]
      exact ((hp n).2.2.2.2 i).2
  obtain ⟨h',C,Pe,Po,hh',_,hH',_,he,ho,_,_,_,_,hQ'⟩ :=
    polynomial_limits hm hm0 (fun k i => sq_nonneg (u k i)) run.unit run.minimum run.positive run.weight_step
  let Q' := Pe*Po
  have hd' : Q'.natDegree ≤ 2*s := natDegree_mul_le.trans ((Nat.add_le_add he.2 ho.2).trans_eq (by omega))
  have h0' : Q'.eval 0=1 := by simp [Q',he.1,ho.1]
  have hk := (Map.return_regular hs hm hm0 run).1
  obtain ⟨z,hz,f,hf,hvlim⟩ := hk.tendsto_subseq (x:=v) fun k => by
    exact subset_closure ⟨2*k,hw k⟩
  have hrind : Tendsto (fun k => 2*(f k)) atTop atTop :=
    (strictMono_nat_of_lt_succ fun k => by have hfk : f k < f (k+1) := hf (Nat.lt_succ_self k); omega).tendsto_atTop
  have hoind : Tendsto (fun k => 2*(N+f k)) atTop atTop :=
    (strictMono_nat_of_lt_succ fun k => by have hfk : f k < f (k+1) := hf (Nat.lt_succ_self k); omega).tendsto_atTop
  have hsub : Tendsto (fun k => weights u (2*f k)) atTop (𝓝 z) := by
    simpa only [hw,Function.comp_def] using hvlim
  have horig : Tendsto (fun k => weights y (2*(N+f k))) atTop (𝓝 (E z)) :=
    transfer_close (hE.continuousAt.tendsto.comp hvlim) (htrack.comp hf.tendsto_atTop)
  obtain ⟨_,_,hE₁,_,hp₁,_⟩ := Map.subsequence_data hs hx hx0 r hdeg hQ0 hH hQ hoind horig
  obtain ⟨_,_,hE₂,_,hp₂,_⟩ := Map.subsequence_data hs hm hm0 run hd' h0' hH' hQ' hrind hsub
  have zero := Map.zero_extension s S x z
  have hEq : h'=h := hE₂.symm.trans (zero.2.2.1.symm.trans hE₁)
  have heval (i : S) : Q'.eval (mu i)=Q.eval (mu i) := by
    rw [← hp₁ i,← hp₂ i,zero.2.1 i,zero.2.2.2,(Map.zero_extension s S x _).2.1 i]
  have hpoly : Q'=Q := by
    apply sub_eq_zero.mp
    by_contra hne
    have hinc : Finset.univ.image mu ⊆ (Q'-Q).roots.toFinset := by
      rintro w hw'; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw'
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hne]
      simp [Polynomial.IsRoot,heval]
    have hc := (Finset.card_le_card hinc).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le hd' hdeg))))
    rw [Finset.card_image_of_injective _ hm,Finset.card_univ,Fintype.card_coe] at hc
    omega
  obtain ⟨W,hW₀⟩ := finish u a run pos (hEq ▸ hH') (hpoly ▸ hQ')
  have hW : Tendsto v atTop (𝓝 W) := by simpa only [hw] using hW₀
  have he' := hE.continuousAt.tendsto.comp hW
  apply signed_from_even_weights hs hx hx0 r (W:=E W)
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbnd := htrack.add (tendsto_iff_dist_tendsto_zero.mp he')
  rw [zero_add] at hbnd
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hbnd
  change dist (weights y (2*(n+N))) (E W) ≤ dist (E (v n)) (weights y (2*(N+n))) + dist (E (v n)) (E W)
  rw [Nat.add_comm n N,dist_comm (E (v n)) (weights y (2*(N+n)))]
  exact dist_triangle _ _ _

end ForsytheKrylov.Hermitian
