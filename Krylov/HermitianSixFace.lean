module
public import Krylov.HermitianSixCore
public import Krylov.HermitianPhaseOrthogonality
/-! # Three-step Hermitian residuals on a retained face with six positive-level nodes -/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG Set
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 4000000 in
theorem six_face_parity {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i,x i≠0) (r : SignedRun 3 x y p)
    (hy : ∀ k i,0<weights y k i) {h : ℝ} {Q : ℝ[X]} (hh : 0<h) (hh1 : h<1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j,Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    (I : Finset ι) (hI : I.card=6) (hJ : ∀ i∈I,Q.eval (x i)=h) (hA : ∀ i∉I,Q.eval (x i)=-h) :
    ∃ W,Tendsto (fun k => weights y (2*k)) atTop (𝓝 W) := by
  let z := fun i => (x i)⁻¹
  have hz : Function.Injective z := inv_injective.comp hx
  letI : LinearOrder I := LinearOrder.lift' (fun i : I => z i) (hz.comp Subtype.val_injective)
  let order := Fintype.orderIsoFinOfCardEq I (by simpa using hI : Fintype.card I=6)
  let f := order.toEquiv.toEmbedding.trans (Function.Embedding.subtype (fun i => i∈I))
  let e := fun i : Fin 6 => z (f i)
  have he : StrictMono e := fun _ _ h => order.strictMono h
  have hf i : f i∈I := (order i).property
  have he0 i : e i≠0 := inv_ne_zero (hx0 _)
  have hiE i : (∃ j,f j=i) ↔ i∈I := by
    constructor
    · rintro ⟨j,rfl⟩; exact hf j
    · intro hi; exact ⟨order.symm ⟨i,hi⟩,congrArg Subtype.val (order.apply_symm_apply ⟨i,hi⟩)⟩
  haveI : Nonempty ι := ⟨f 0⟩
  let J := Finset.univ.image e
  let A := Iᶜ.image z
  let S := J∪A
  have inJ (i : ι) : z i∈J ↔ i∈I := by
    constructor
    · intro h; obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact (hiE i).mp ⟨j,hz hj⟩
    · intro h; obtain ⟨j,rfl⟩ := (hiE i).mpr h; exact Finset.mem_image_of_mem e (Finset.mem_univ j)
  have inA (i : ι) : z i∈A ↔ i∉I := by simp [A,hz.mem_finset_image]
  have hS : S=Finset.univ.image z := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_union.mp ht with hj|ha
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj; exact Finset.mem_image_of_mem z (Finset.mem_univ (f j))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha; exact Finset.mem_image_of_mem z (Finset.mem_univ i)
    · intro ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      by_cases hi : i∈I
      · exact Finset.mem_union_left _ ((inJ i).mpr hi)
      · exact Finset.mem_union_right _ ((inA i).mpr hi)
  have hs (i : ι) : z i∈S := hS ▸ Finset.mem_image_of_mem z (Finset.mem_univ i)
  have hDj : Disjoint J A := by
    apply Finset.disjoint_left.mpr
    intro t ht ha; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact (inA _).mp ha (hf j)
  let idx := Function.invFun z
  have hiZ i : idx (z i)=i := Function.leftInverse_invFun hz i
  have hzI t (ht : t∈S) : z (idx t)=t := by
    rw [hS] at ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; rw [hiZ]
  have hxi t (ht : t∈S) : x (idx t)=t⁻¹ := by rw [←hzI t ht]; simp [hiZ,z]
  have hnz t (ht : t∈S) : t≠0 := hzI t ht ▸ inv_ne_zero (hx0 _)
  let w := fun k t => weights y k (idx t)
  let H := fun k => energy x (weights y k) (p k)
  let D := Lagrange.nodal S id
  have hcard : Fintype.card ι=I.card+A.card := by
    rw [show A.card=Iᶜ.card from Finset.card_image_of_injective _ hz]
    simpa only [Nat.add_comm] using (Finset.card_compl_add_card I).symm
  have hd : Fintype.card ι-3-1=A.card+2 := by omega
  obtain ⟨h',C,Pe,Po,_,_,hH',_,heP,hoP,heC,hoC,_,_,hPC⟩ := polynomial_limits hx hx0
    (fun k i => (hy k i).le) r.unit r.minimum r.positive r.weight_step
  have hheq : h'=h := tendsto_nhds_unique hH' hH
  subst h'
  have hpeq : Pe*Po=Q := Polynomial.ext fun j => tendsto_nhds_unique (hPC j) (hQ j)
  have h0 : Q.eval 0=1 := by simp [←hpeq,heP.1,hoP.1]
  have hdeg : Q.natDegree≤2*3 := hpeq ▸ (natDegree_mul_le.trans ((Nat.add_le_add heP.2 hoP.2).trans_eq (by decide)))
  have prodJ t (ht : t∈J) : (Pe*Po).eval t⁻¹=h := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    simpa [hpeq,e,z] using hJ (f i) (hf i)
  have hnode j : e j∈J := Finset.mem_image_of_mem e (Finset.mem_univ _)
  have hneg := six_nodal_negative e he Pe Po heP hoP hh hh1 he0 (fun i => prodJ _ (hnode i))
  have hnegA (t : ℝ) (ht : t∈A) : (Lagrange.nodal Finset.univ e).eval t<0 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    apply hneg.1 _ (inv_ne_zero (hx0 i)); simpa [hpeq,z] using hA i (Finset.mem_compl.mp hi)
  have hExt (t : ℝ) (ht : t∈A) := sixNodeNegativeNodalGaps e t he (by rw [sixNodeNodalImage e he]; exact hnegA t ht)
  have core (i : ι) (hi : Q.eval (x i)=h) : z i∈J := (inJ i).mpr (by by_contra ha; linarith [hA i ha])
  have cub (F : ℝ[X]) (hF : F=reflect 3 Pe ∨ F=reflect 3 Po) : AlternatingCubic e F := by
    have aux (G : ℝ[X]) (G1 : admissible 3 G) (b : ℕ)
        (hhc : ∀ j,Tendsto (fun k => (p (2*k+b)).coeff j) atTop (𝓝 (G.coeff j)))
        (hor : G=Pe ∨ G=Po) : AlternatingCubic e (reflect 3 G) := by
      obtain ⟨hp,T,v,hT,hTc,hv,hm⟩ := phase_core_orthogonality hx hx0 r h0 hdeg hH hQ b G1 hhc J core
      exact sixNodeCubicFactor e _ T v he hT hTc hp hv hm (fun t ht => by
        rw [sixNodeNodalImage e he]
        rcases hor with h1|h2
        · exact hneg.2 t (Or.inl (h1 ▸ ht))
        · exact hneg.2 t (Or.inr (h2 ▸ ht)))
    rcases hF with rfl|rfl
    · exact aux Pe heP 0 (by simpa using heC) (Or.inl rfl)
    · exact aux Po hoP 1 hoC (Or.inr rfl)
  have hEV i := coefficient_eval_limit (fun k => (r.minimum (2*k)).1.2) heP.2 heC (x i)
  have hOV i := coefficient_eval_limit (fun k => (r.minimum (2*k+1)).1.2) hoP.2 hoC (x i)
  have hqval i := coefficient_eval_limit (fun k => (natDegree_mul_le.trans (Nat.add_le_add (r.minimum k).1.2 (r.minimum (k+1)).1.2)))
    hdeg hQ (x i)
  have hdec (i) (hi : i∉I) : Tendsto (fun k => weights y k i) atTop (𝓝 0) := by
    have ht := zero_coordinate r.unit i (fun u φ hφ hu => by
      by_contra hne
      have hw' : Tendsto (weights y ∘ φ) atTop (𝓝 (fun j => u j^2)) := tendsto_pi_nhds.mpr fun j => (tendsto_pi_nhds.mp hu j).pow 2
      have ht := support_of_limits hx0 (fun k j => (hy k j).le) r.unit r.minimum r.positive r.weight_step h0 hdeg hH hQ _ _ hφ.tendsto_atTop hw'
      have hi' := ht.1 (x i) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,sq_pos_of_ne_zero hne⟩))
      linarith [hA i hi])
    simpa only [weights,zero_pow (by decide : (2:ℕ)≠0)] using ht.pow 2
  obtain ⟨K,ν,hKm,hν,hKn,horth,htransport,hrec,htransportK⟩ := reciprocal_set_data hx hx0 r (by omega) hy
  rw [←hS] at hν hKn horth htransport hrec
  rw [hd] at hKm horth
  have hratio (t : ℝ) (ht : t∈J) : Tendsto (fun k => (K (k+1)).eval t/(K k).eval t) atTop (𝓝 1) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    have hv := (hqval (f j)).div (hH.comp (tendsto_add_atTop_nat 1)) hh.ne'
    rw [hJ _ (hf j),div_self hh.ne'] at hv
    apply hv.congr; intro k
    apply (div_eq_div_iff (r.positive (k+1)).ne' (hKn k _ (hs (f j)))).mpr
    exact (htransportK k (f j)).symm.trans (mul_comm _ _)
  have hw k t (_ : t∈S) : 0<w k t ∧ w k t≤1 := by
    refine ⟨hy k _,?_⟩
    rw [←r.unit k]; exact Finset.single_le_sum (fun i _ => sq_nonneg (y k i)) (Finset.mem_univ (idx t))
  have hrec' k t (ht : t∈S) : w k t*(p k).eval t⁻¹*(t⁻¹)^3=H k*(K k).eval t/D.derivative.eval t := by
    have hr := hrec k (idx t)
    change weights y k (idx t)*(p k).eval (x (idx t))*x (idx t)^3=H k*(K k).eval (z (idx t))/D.derivative.eval (z (idx t)) at hr
    rw [hxi t ht,hzI t ht] at hr; exact hr
  have hlog (φ : ℕ → ℕ) (b : ℕ) (W : ℝ → ℝ) (hφ : StrictMono φ)
      (hW : ∀ t∈S,Tendsto (fun k => w (2*φ k+b) t) atTop (𝓝 (W t)))
      (t : ℝ) (ht : t∈A) := by
    have htS : t∈S := Finset.mem_union_right _ ht
    have hi : idx t∉I := (inA _).mp ((hzI t htS).symm ▸ ht)
    have hW' : Tendsto (fun k => weights y (2*φ k+b)) atTop (𝓝 (fun i => W (z i))) :=
      tendsto_pi_nhds.mpr fun i => by simpa only [w,hiZ] using hW (z i) (hs i)
    have h := six_outer_loss hx hx0 r hy hh1 hH hQ f (idx t) (fun h => hi ((hiE _).mp h))
      (fun i => hJ (f i) (hf i)) (hA _ hi) hφ hW' he
    change ((Lagrange.nodal Finset.univ e).eval (z (idx t))<0 →
      (z (idx t)∈Ioo (e 0) (e 1) → W (e 2)=0 ∨ W (e 4)=0) ∧
      (z (idx t)∈Ioo (e 4) (e 5) → W (e 1)=0 ∨ W (e 3)=0)) at h
    rw [hzI t htS] at h
    exact h (hnegA t ht)
  obtain ⟨G,hG⟩ := six_dual_convergence e A K p Pe Po w ν H he heP hoP (fun k => (r.minimum k).1)
    hDj hnz hh hExt cub (fun t ht => by simpa only [←eval_mul] using prodJ t ht) r.positive hH hKm hν hKn
    horth htransport hratio hw hrec'
    (fun k t ht => by simpa only [w,←hxi t ht] using r.weight_step k (idx t))
    (fun t ht => by simpa only [←hxi t ht] using hEV (idx t)) (fun t ht => by simpa only [←hxi t ht] using hOV (idx t))
    (fun t ht => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht; simpa only [w,hiZ] using hdec i (Finset.mem_compl.mp hi))
    (fun φ b W hφ hW => ⟨fun ⟨t,ht,hgap⟩ => (hlog φ b W hφ hW t ht).1 hgap, fun ⟨t,ht,hgap⟩ => (hlog φ b W hφ hW t ht).2 hgap⟩)
  have hwlim i : ∃ a,Tendsto (fun k => weights y (2*k) i) atTop (𝓝 a) := by
    have hind : StrictMono (fun k : ℕ => 2*k) := strictMono_nat_of_lt_succ (by intro k; omega)
    by_cases hi : i∈I
    · have hpne : Pe.eval (x i)≠0 := (mul_ne_zero_iff.mp (show Pe.eval (x i)*Po.eval (x i)≠0 by rw [←eval_mul,hpeq,hJ i hi]; exact hh.ne')).1
      have hl := (((hH.comp hind.tendsto_atTop).mul ((hG (z i)).comp hind.tendsto_atTop)).div_const (D.derivative.eval (z i))).div
        ((hEV i).mul_const (x i^3)) (mul_ne_zero hpne (pow_ne_zero 3 (hx0 i)))
      refine ⟨_,hl.congr fun k => ?_⟩
      have hpn : (p (2*k)).eval (x i)≠0 := by
        intro hz'
        exact (hy (2*k+1) i).ne' (by rw [r.weight_step,hz']; simp)
      apply (div_eq_iff (mul_ne_zero hpn (pow_ne_zero 3 (hx0 i)))).mpr
      exact (hrec (2*k) i).symm.trans (mul_assoc _ _ _)
    · exact ⟨0,(hdec i hi).comp hind.tendsto_atTop⟩
  choose W hW using hwlim
  exact ⟨W,tendsto_pi_nhds.mpr hW⟩

end ForsytheKrylov.Hermitian
