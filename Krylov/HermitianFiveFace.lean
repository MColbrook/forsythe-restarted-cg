module
public import Krylov.HermitianFivePhysical
public import Krylov.HermitianPhaseOrthogonality
public import Krylov.HermitianFiveData
public import Krylov.HermitianFiveCharge
public import Krylov.HermitianFiveExterior
/-! # A Hermitian residual orbit on a five-node positive level

Evaluation at reciprocal nodes relates the original and reflected residual polynomials. The
signed minimum-residual iteration gives the estimates and transport identities.
-/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG Set
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 4000000 in
theorem five_face_of_dual (finish : ∀ {J A : Finset ℝ} (d : FiveData J A),
    ∃ G : ℝ[X],∀ t,Tendsto (fun k => (d.K k).eval t) atTop (𝓝 (G.eval t)))
    {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i,x i≠0) (r : SignedRun 3 x y p)
    (hy : ∀ k i,0<weights y k i) {h : ℝ} {Q : ℝ[X]} (hh : 0<h) (hh1 : h<1)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j,Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    (I : Finset ι) (hI : I.card=5) (hJ : ∀ i∈I,Q.eval (x i)=h) (hA : ∀ i∉I,Q.eval (x i)=-h) :
    ∃ W,Tendsto (fun k => weights y (2*k)) atTop (𝓝 W) := by
  let z := fun i => (x i)⁻¹
  have hz : Function.Injective z := inv_injective.comp hx
  haveI : Nonempty ι := by
    obtain ⟨i,_⟩ := Finset.card_pos.mp (show 0<I.card by omega)
    exact ⟨i⟩
  let J := I.image z
  let A := Iᶜ.image z
  let S := J∪A
  have inJ (i : ι) : z i∈J ↔ i∈I := by simp [J,hz.mem_finset_image]
  have inA (i : ι) : z i∈A ↔ i∉I := by simp [A,hz.mem_finset_image]
  have hS : S=Finset.univ.image z := by simp [S,J,A,←Finset.image_union]
  have hs (i : ι) : z i∈S := hS ▸ Finset.mem_image_of_mem z (Finset.mem_univ i)
  have hDj : Disjoint J A := by
    apply Finset.disjoint_left.mpr
    intro t h1 h2; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h1
    exact (inA i).mp h2 hi
  have hJc : J.card=5 := (Finset.card_image_of_injective _ hz).trans hI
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
  have hd : Fintype.card ι-3-1=A.card+1 := by omega
  obtain ⟨h',C,Pe,Po,_,hmono,hH',hC,heP,hoP,heC,hoC,_,hbound,hPC⟩ := polynomial_limits hx hx0
    (fun k i => (hy k i).le) r.unit r.minimum r.positive r.weight_step
  have hheq : h'=h := tendsto_nhds_unique hH' hH
  subst h'
  have hpeq : Pe*Po=Q := Polynomial.ext fun j => tendsto_nhds_unique (hPC j) (hQ j)
  have h0 : Q.eval 0=1 := by simp [←hpeq,heP.1,hoP.1]
  have hdeg : Q.natDegree≤2*3 := hpeq ▸ (natDegree_mul_le.trans ((Nat.add_le_add heP.2 hoP.2).trans_eq (by decide)))
  have core (i : ι) (hi : Q.eval (x i)=h) : i∈I := by by_contra hn; linarith [hA i hn]
  rcases full_charge_or_even_limit hx hx0 r I hI core h0 hdeg hH hQ with done | ⟨φ₀,b₀,W₀,hφ₀,_,hW₀,hcharge⟩
  · exact done
  have hside := five_no_opposite_nodal_signs hx hx0 r hy hh1 hH hQ I hI hJ hφ₀ hW₀ hcharge
  have hDcore : Lagrange.nodal J id=Lagrange.nodal I z := by
    simp only [J,Lagrange.nodal,Finset.prod_image hz.injOn,id_eq]
  have oneSide : ¬ ∃ g∈A,∃ t∈A,(Lagrange.nodal J id).eval g<0 ∧ 0<(Lagrange.nodal J id).eval t := by
    rintro ⟨_,hg,_,ht,hg',ht'⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    rw [hDcore] at hg' ht'
    exact hside i j (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj) (hA i (Finset.mem_compl.mp hi)) (hA j (Finset.mem_compl.mp hj)) hg' ht'
  have prodJ t (ht : t∈J) : (Pe*Po).eval t⁻¹=h := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht; simpa only [hpeq,z,inv_inv] using hJ i hi
  have prodA t (ht : t∈A) : (Pe*Po).eval t⁻¹= -h := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht; simpa only [hpeq,z,inv_inv] using hA i (Finset.mem_compl.mp hi)
  have phase (F : ℝ[X]) (hF : F=reflect 3 Pe ∨ F=reflect 3 Po) :
      ∃ T : Finset ℝ, ∃ v : ℝ→ℝ,T⊆J ∧ 3<T.card ∧ (∀ t∈T,0<v t) ∧
        ∀ q : ℝ[X],q.natDegree<3 → (∑ t∈T,v t*(F*q).eval t)=0 := by
    rcases hF with rfl|rfl
    · exact (phase_core_orthogonality hx hx0 r h0 hdeg hH hQ 0 heP (by simpa using heC) J
        (fun i hi => (inJ i).mpr (core i hi))).2
    · exact (phase_core_orthogonality hx hx0 r h0 hdeg hH hQ 1 hoP hoC J
        (fun i hi => (inJ i).mpr (core i hi))).2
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
  obtain ⟨K,ν,hKm,hν,hKn,horth,htransport,hrec,htransportK,hdual⟩ := reciprocal_set_data_with_primal hx hx0 r (by omega) hy
  rw [←hS] at hν hKn horth htransport hrec hdual
  rw [hd] at hKm horth
  have hw k t (_ : t∈S) : 0<w k t ∧ w k t≤1 := by
    refine ⟨hy k _,?_⟩
    rw [←r.unit k]; exact Finset.single_le_sum (fun i _ => sq_nonneg (y k i)) (Finset.mem_univ (idx t))
  have hrec' k t (ht : t∈S) : w k t*(p k).eval t⁻¹*(t⁻¹)^3=H k*(K k).eval t/D.derivative.eval t := by
    have hr := hrec k (idx t)
    change weights y k (idx t)*(p k).eval (x (idx t))*x (idx t)^3=H k*(K k).eval (z (idx t))/D.derivative.eval (z (idx t)) at hr
    rw [hxi t ht,hzI t ht] at hr; exact hr
  let P := fun k => reflect 3 (p k)
  let E := reflect 3 Pe
  let O := reflect 3 Po
  let v := fun k t => (t⁻¹)^6*w k t
  have hP k : (P k).IsMonicOfDegree 3 := ⟨(reflected_monic (r.minimum k).1).2,(reflected_monic (r.minimum k).1).1⟩
  have hpEq k : P k*P (k+1)=reflect 6 (p k*p (k+1)) := (reflect_mul _ _ (r.minimum k).1.2 (r.minimum _).1.2).symm
  have hEO : E*O=reflect 6 (Pe*Po) := (reflect_mul _ _ heP.2 hoP.2).symm
  have hvariation (k j : ℕ) : |(P k*P (k+1)-E*O).coeff j|≤C*(h-H k) := by
    rw [hpEq,hEO,←reflect_sub,coeff_reflect]
    have hd' : (p k*p (k+1)-Pe*Po).natDegree≤6 := (natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans (Nat.add_le_add (r.minimum k).1.2 (r.minimum _).1.2)) (hpeq ▸ hdeg))
    exact (coefficient_le_euclidean _ _ hd' _).trans (hbound k)
  have hstep k t (ht : t∈S) : w (k+1) t=w k t*((p k).eval t⁻¹)^2/H k := by
    simpa only [w,←hxi t ht] using r.weight_step k (idx t)
  have heval t (ht : t∈S) : Tendsto (fun k => (p (2*k)).eval t⁻¹) atTop (𝓝 (Pe.eval t⁻¹)) := by
    simpa only [←hxi t ht] using hEV (idx t)
  have hoval t (ht : t∈S) : Tendsto (fun k => (p (2*k+1)).eval t⁻¹) atTop (𝓝 (Po.eval t⁻¹)) := by
    simpa only [←hxi t ht] using hOV (idx t)
  have hdec' (t) (ht : t∈A) : Tendsto (fun k => w k t) atTop (𝓝 0) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    simpa only [w,hiZ] using hdec i (Finset.mem_compl.mp hi)
  have hvpos (k t) (ht : t∈S) : 0<v k t := by
    have htn := hnz t ht
    exact mul_pos (by positivity : 0<(t⁻¹)^6) (hw k t ht).1
  let data : FiveData J A := {
    P:=P, K:=K, Pe:=E, Po:=O, H:=H, h:=h, w:=v, ν:=ν
    disjoint:=hDj, card:=hJc, nodes_ne:=hnz, hpos:=hh, hlt:=hh1, Hpos:=r.positive
    Hle:=fun k => le_of_tendsto_of_tendsto tendsto_const_nhds hH
      ((eventually_ge_atTop k).mono fun l hl => hmono hl)
    Hlim:=hH, deg:=hP
    de:=⟨(reflected_monic heP).2,(reflected_monic heP).1⟩
    do':=⟨(reflected_monic hoP).2,(reflected_monic hoP).1⟩
    even:=fun j => by simpa only [P,E,coeff_reflect] using heC (revAt 3 j)
    odd:=fun j => by simpa only [P,O,coeff_reflect] using hoC (revAt 3 j)
    product:=fun j => by simpa only [hpEq,hEO,coeff_reflect] using hPC (revAt 6 j)
    poslevel:=fun t ht => by rw [show E*O=reflect 3 Pe*reflect 3 Po from rfl,reflected_product_eval t (hnz t (Finset.mem_union_left _ ht)) _ _ heP hoP,prodJ t ht]
    neglevel:=fun t ht => by rw [show E*O=reflect 3 Pe*reflect 3 Po from rfl,reflected_product_eval t (hnz t (Finset.mem_union_right _ ht)) _ _ heP hoP,prodA t ht]
    error:=⟨C,hC.le,hvariation⟩
    Kdeg:=hKm, Npos:=hν, Wpos:=hvpos, Kne:=hKn, orth:=horth, dual:=hdual
    primal:=fun k t ht => (tilt_identity t (w k t) (p k) (r.minimum k).1 (hnz t ht)).trans (hrec' k t ht)
    update:=fun k t ht => by
      have hr := htransportK k (idx t)
      change H (k+1)*(K (k+1)).eval (z (idx t))=(p k*p (k+1)).eval (x (idx t))*(K k).eval (z (idx t)) at hr
      rw [hzI t ht,hxi t ht] at hr
      rw [hr,show P k*P (k+1)=reflect 3 (p k)*reflect 3 (p (k+1)) from rfl,
        reflected_product_eval t (hnz t ht) _ _ (r.minimum k).1 (r.minimum _).1]
      field_simp [hnz t ht]
    transport:=htransport, phase_orth:=phase
    common:=five_physical_common J A w p K Pe Po H h heP hoP hDj hJc hnz hh (fun k => (r.positive k).ne') hKm
      (fun k t ht => ⟨(hw k t ht).1.le,(hw k t ht).2⟩) hrec' hstep hH heval hoval hdec' (fun t ht => by simpa only [←eval_mul] using prodJ t ht)
    charge:=by
      refine ⟨fun k => 2*φ₀ k+b₀,fun t => (t⁻¹)^6*W₀ (idx t),fun i j hij => by dsimp only; have := hφ₀ hij; omega,?_⟩
      intro t ht
      have htS : t∈S := Finset.mem_union_left _ ht
      have htI : idx t∈I := (inJ _).mp ((hzI t htS).symm ▸ ht)
      have htn := hnz t htS
      exact ⟨(tendsto_pi_nhds.mp hW₀ (idx t)).const_mul _,mul_pos (by positivity) (hcharge _ htI)⟩
    one_side:=oneSide
  }
  obtain ⟨G,hG'⟩ := finish data
  have hG (t) : Tendsto (fun k => (K k).eval t) atTop (𝓝 (G.eval t)) := hG' t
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
