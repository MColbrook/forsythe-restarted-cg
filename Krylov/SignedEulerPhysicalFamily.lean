module
public import Krylov.SignedEulerControl

@[expose] public section
noncomputable section
open Filter Set Polynomial ProofProject RestartedCG KrylovAnalysis
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler

private theorem centralMass {s : ℕ} (ξ : Fin (s+2) → ℝ) (P Q H : ℝ[X]) (a c : ℝ)
    (hc : 0 < c) (hξ : Function.Injective ξ) (hQ : IsMonicOfDegree Q s)
    (product : P*Q=C c+Lagrange.nodal Finset.univ ξ*H) :
    (∀ i,P.eval (ξ i)≠0) ∧ 0 < ∑ i,genericCoreRawWeight s ξ P a i ∧
    bareCoreReconstructedWeights s ξ a P=Signed.phaseMass ξ a Q := by
  let Δ := Lagrange.nodal Finset.univ ξ
  have nodes i : P.eval (ξ i)*Q.eval (ξ i)=c := by
    simpa only [eval_mul,eval_add,eval_C,Lagrange.eval_nodal_at_node (Finset.mem_univ i),zero_mul,add_zero] using
      congrArg (fun R : ℝ[X] => R.eval (ξ i)) product
  have nonzero i : P.eval (ξ i)*Q.eval (ξ i)≠0 := nodes i ▸ hc.ne'
  have raw i : genericCoreRawWeight s ξ P a i=Signed.phaseMass ξ a Q i/c := by
    dsimp only [genericCoreRawWeight,Signed.phaseMass]
    rw [←nodes i]
    have den : (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i)≠0 :=
      (Mixed.nodalDerivative_eval ξ i).symm ▸ Mixed.nodalDerivative_ne_zero hξ i
    field_simp [left_ne_zero_of_mul (nonzero i),right_ne_zero_of_mul (nonzero i),den]
  have sm : (∑ i,genericCoreRawWeight s ξ P a i)=1/c := by
    simp only [raw,←Finset.sum_div,Signed.phaseMass_sum ξ hξ a Q hQ.monic hQ.natDegree_eq]
  refine ⟨fun i => left_ne_zero_of_mul (nonzero i),sm ▸ one_div_pos.mpr hc,?_⟩
  funext i
  change (∑ j,genericCoreRawWeight s ξ P a j)⁻¹*genericCoreRawWeight s ξ P a i=_
  rw [sm,raw]; field_simp [hc.ne']

theorem exists_control {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (P Q H : ℝ → ℝ[X]) (q₀ a₀ : ℝ) (e₀ : Fin 2 → ℝ)
    (fam : PolynomialFamily ξ η c P Q H q₀ a₀ e₀) :
    ∃ w : RawCoreChart s → Fin (s+2) → ℝ, Nonempty (FamilyControl hs ξ η c P Q H w q₀ a₀ e₀) := by
  let iU : Fin s := ⟨0,by omega⟩
  let v₀ : GenericWeightedState s := (a₀,0,e₀)
  let qa₀ := (q₀,a₀)
  have hmix := fam.distinct
  have ix : Function.Injective (ξ q₀) := fun i j eq => Sum.inl.inj (hmix (show Sum.elim (ξ q₀) (η q₀) (.inl i)=_ from eq))
  have neq (i j) : ξ q₀ i ≠ η q₀ j := fun eq => Sum.inl_ne_inr (hmix (show Sum.elim (ξ q₀) (η q₀) (.inl i)=Sum.elim (ξ q₀) (η q₀) (.inr j) from eq))
  have param := fam.regular
  obtain ⟨nX,nE,cc,_,_,dp,dq,prod,neg⟩ := param.self_of_nhds
  obtain ⟨nz,tot,raw⟩ := centralMass (ξ q₀) (P q₀) (Q q₀) (H q₀) a₀ (c q₀) fam.positive ix dq prod
  have union := fam.sign
  have coreSign : Signed.SameSign (ξ q₀) (bareCoreReconstructedWeights s (ξ q₀) a₀ (P q₀)) := by
    rw [raw]
    rcases union with h|h
    · exact Or.inl fun i => h (.inl i)
    · exact Or.inr fun i => h (.inl i)
  have negative : ∀ᶠ q in 𝓝 q₀, ∀ h,(C (c q)+nodal ξ q*H q).eval (η q h) = -c q := by
    filter_upwards [param] with q h j
    rw [←h.2.2.2.2.2.2.2.1,eval_mul,h.2.2.2.2.2.2.2.2 j]
  obtain ⟨w,canP,canQ,wa,laws,r,hr,ag,ex⟩ := signedSourceWeightedExpansion s hs (q₀,v₀) ξ η c H (P q₀) (Q q₀)
    ((param.and negative).mono fun q h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1,h.2⟩)
    dp dq fam.coprime prod.symm ix fam.positive nz (fun i => fam.nonzero (.inl i)) tot coreSign
    (fun i => fam.away (.inl i)) neq (fun i => fam.away (.inr i)) fam.strictP fam.strictQ
  let sec (z : ℝ × ℝ) : RawCoreChart s := (z,0)
  have secC : Continuous sec := continuous_id.prodMk continuous_const
  have fa : AnalyticAt ℝ (Prod.fst : ℝ × ℝ → ℝ) qa₀ := analyticAt_fst
  have sa : AnalyticAt ℝ (Prod.snd : ℝ × ℝ → ℝ) qa₀ := analyticAt_snd
  have cinj : ∀ᶠ q in 𝓝 q₀, Function.Injective (ξ q) := by
    have ij (i j : Fin (s+2)) : ∀ᶠ q in 𝓝 q₀, i≠j → ξ q i≠ξ q j := by
      by_cases hh : i=j
      · exact .of_forall fun _ eq => (eq hh).elim
      · exact ((nX i).continuousAt.sub (nX j).continuousAt).eventually_ne (sub_ne_zero.mpr (ix.ne hh)) |>.mono
          fun q h _ => sub_ne_zero.mp h
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (ij i)] with q h
    exact fun i j eq => by_contra fun n => h i j n eq
  have cp := cc.continuousAt.eventually (lt_mem_nhds fam.positive)
  have factor := movingSheet hs q₀ a₀ ξ P Q H c w nX fam.analyticP fam.analyticQ fam.coprime
    ((cinj.and (cp.and param)).mono fun q h => ⟨h.1,h.2.1,h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1⟩)
    wa canP canQ (laws.mono fun x hx => ⟨hx.1,hx.2.2⟩)
  have wcenter : w ((q₀,a₀),0)=Signed.phaseMass (ξ q₀) a₀ (Q q₀) := factor.self_of_nhds.2.2
  have hsheets := SignedRecovery.sheet_near hs ξ η c H w q₀ v₀ (fun i => (nX i).continuousAt)
    (fun i => (nE i).continuousAt) wa fam.nonzero (by
      change Signed.SameSign _ (Sum.elim (w ((q₀,a₀),0)) e₀)
      rw [wcenter]
      exact fam.sign) negative laws
  have hsep (x : ℝ → ℝ) (ax : AnalyticAt ℝ x q₀) (h0 : x q₀≠a₀) :
      ∀ᶠ v : ℝ × ℝ in 𝓝 qa₀,x v.1≠v.2 := by
    exact ((ax.comp_of_eq fa rfl).continuousAt.sub sa.continuousAt).eventually_ne
      (sub_ne_zero.mpr h0) |>.mono fun _ h => sub_ne_zero.mp h
  have hP : SpectralPolynomialCoeffAnalyticAt (fun v : ℝ × ℝ => P v.1) qa₀ :=
    fun i => (fam.analyticP i).comp_of_eq fa rfl
  have hQ : SpectralPolynomialCoeffAnalyticAt (fun v : ℝ × ℝ => Q v.1) qa₀ :=
    fun i => (fam.analyticQ i).comp_of_eq fa rfl
  have dP : ∀ᶠ v : ℝ × ℝ in 𝓝 qa₀,(P v.1).natDegree<s+1 :=
    fa.continuousAt.eventually (param.mono fun q h => h.2.2.2.2.2.1.natDegree_eq.trans_lt (Nat.lt_succ_self s))
  have dQ : ∀ᶠ v : ℝ × ℝ in 𝓝 qa₀,(Q v.1).natDegree<s+1 :=
    fa.continuousAt.eventually (param.mono fun q h => h.2.2.2.2.2.2.1.natDegree_eq.trans_lt (Nat.lt_succ_self s))
  have ptest := (hP.eval dP sa).continuousAt.eventually_ne fam.strictP
  have qtest := (hQ.eval dQ sa).continuousAt.eventually_ne fam.strictQ
  have ball : Metric.ball qa₀ r ∈ 𝓝 qa₀ := Metric.ball_mem_nhds _ hr
  have near : ∀ᶠ v in 𝓝 qa₀, Point hs ξ η c P Q H w v ∧ v∈Metric.ball qa₀ r := by
    have slaw := (show ContinuousAt sec qa₀ from secC.continuousAt).eventually laws
    filter_upwards [factor,slaw,ptest,qtest,ball,eventually_all.mpr (fun i => hsep _ (nX i) (fam.away (.inl i))),
      eventually_all.mpr (fun i => hsep _ (nE i) (fam.away (.inr i)))] with v f law hP hQ vb hnx hne
    have chart := law.2.2.2.2.2
    have co : bareCoreFactorCoordinates s (by omega) (ξ v.1) (w (v,0)) =
        bareCoreFactorState s v.2 0 (c v.1) (H v.1) := by
      simpa [sec,bareRawFactorC,bareRawFactorH,twoRestartLowerVariationPolynomial] using chart
    exact ⟨⟨fun B e => (ag (v.1,v.2,B,e) vb).1,hnx,hne,hP,hQ,f.1,f.2.1,law.1,law.2.2.1,law.2.2.2.1,co⟩,vb⟩
  obtain ⟨D,hd,op,base⟩ := eventually_nhds_iff.mp near
  refine ⟨w,⟨⟨D,op,base,fun z h => (hd z h).1,hsheets,?_⟩⟩⟩
  exact fun K hK sub => ex K hK (fun y hy => (hd _ (sub y hy)).2)

end ForsytheKrylov.SignedEuler