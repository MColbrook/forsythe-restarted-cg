module
public import Mathlib
/-! A one-sided inverse between coordinates and unit-mass weights is
locally a two-sided inverse. The dimensions agree after eliminating
the first mass by the normalisation constraint. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery

theorem other_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {g : F → E} {x : E} (dim : Module.finrank ℝ E=Module.finrank ℝ F)
    (hf : AnalyticAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hi : ∀ᶠ y in 𝓝 x, g (f y)=y) : ∀ᶠ z in 𝓝 (f x), f (g z)=z := by
  let L := fderiv ℝ f x
  let M := fderiv ℝ g (f x)
  have d : M.comp L=ContinuousLinearMap.id ℝ E :=
    ((hg.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 x] g ∘ f from hi.mono fun _ h ↦ h.symm)).unique
      (hasFDerivAt_id x)
  have inj : Function.Injective L := by
    intro a b h
    have ea := DFunLike.congr_fun d a
    have eb := DFunLike.congr_fun d b
    exact ea.symm.trans ((congrArg M h).trans eb)
  let e : E ≃L[ℝ] F := (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv
  have eq : HasFDerivAt f e.toContinuousLinearMap x := hf.differentiableAt.hasFDerivAt
  have h := (hf.contDiffAt (n:=1)).hasStrictFDerivAt' eq one_ne_zero
  rw [←h.map_nhds_eq_of_equiv]
  exact hi.mono fun y hy ↦ congrArg f hy

private def fill {n : ℕ} (v : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons (1-∑ j,v j) v

private theorem fill_tail {n : ℕ} (v : Fin (n+1) → ℝ) (hv : ∑ i,v i=1) :
    fill (Fin.tail v)=v := by
  funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.sum_univ_succ] at hv
    change 1-∑ j : Fin n,v j.succ=v 0
    linarith
  · rfl

private theorem analytic_fill {n : ℕ} (v : Fin n → ℝ) : AnalyticAt ℝ fill v := by
  apply AnalyticAt.pi
  intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · change AnalyticAt ℝ (fun t : Fin n → ℝ ↦ 1-∑ j,t j) v
    exact analyticAt_const.sub (Finset.univ.analyticAt_fun_sum fun i _ ↦
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _)
  · exact (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _

/-- The encoder and decoder are inverses on a full neighbourhood within
the hyperplane of unit total mass. -/
theorem core_other_inverse {s : ℕ} {core : (ℝ × (Fin s → ℝ)) → Fin (s+2) → ℝ}
    {decode : (Fin (s+2) → ℝ) → ℝ × (Fin s → ℝ)} {b : ℝ × (Fin s → ℝ)}
    (hw : AnalyticAt ℝ core b) (hd : DifferentiableAt ℝ decode (core b))
    (hm : ∀ᶠ z in 𝓝 b, (∑ i,core z i)=1)
    (hi : ∀ᶠ z in 𝓝 b, decode (core z)=z) :
    ∀ᶠ w in 𝓝 (core b), (∑ i,w i)=1 → core (decode w)=w := by
  let f (z : ℝ × (Fin s → ℝ)) := Fin.tail (core z)
  let g (v : Fin (s+1) → ℝ) := decode (fill v)
  have htail (w : Fin (s+2) → ℝ) : AnalyticAt ℝ Fin.tail w := AnalyticAt.pi
    (fun i ↦ (ContinuousLinearMap.proj i.succ : (Fin (s+2) → ℝ) →L[ℝ] ℝ).analyticAt _)
  have hf : AnalyticAt ℝ f b := (htail _).comp hw
  have hb : fill (f b)=core b := fill_tail _ hm.self_of_nhds
  have hg : DifferentiableAt ℝ g (f b) :=
    (hb.symm ▸ hd).comp (f b) (analytic_fill _).differentiableAt
  have hi' : ∀ᶠ z in 𝓝 b, g (f z)=z := by
    filter_upwards [hm,hi] with z h₁ h₂
    simpa only [g,f,fill_tail _ h₁] using h₂
  have dim : Module.finrank ℝ (ℝ × (Fin s → ℝ))=Module.finrank ℝ (Fin (s+1) → ℝ) := by simp [Nat.add_comm]
  have second := other_inverse dim hf hg hi'
  have td := (htail (core b)).continuousAt.tendsto
  have tdec : Tendsto decode (𝓝 (core b)) (𝓝 b) := by
    convert hd.continuousAt.tendsto using 1
    rw [hi.self_of_nhds]
  filter_upwards [td.eventually second,tdec.eventually hm] with w ht hmass uw
  have ht' : Fin.tail (core (decode w))=Fin.tail w := by
    simpa only [f,g,fill_tail w uw] using ht
  exact (fill_tail _ hmass).symm.trans ((congrArg fill ht').trans (fill_tail _ uw))

/-- Uniform inverse with a moving real parameter. Both coordinate maps
retain the parameter, so the inverse function theorem applies to their
product with the identity in the parameter. -/
theorem core_other_inverse_param {s : ℕ}
    {core : (ℝ × (ℝ × (Fin s → ℝ))) → Fin (s+2) → ℝ}
    {decode : (ℝ × (Fin (s+2) → ℝ)) → ℝ × (Fin s → ℝ)} {q : ℝ} {b : ℝ × (Fin s → ℝ)}
    (hw : AnalyticAt ℝ core (q,b)) (hd : DifferentiableAt ℝ decode (q,core (q,b)))
    (hm : ∀ᶠ z in 𝓝 (q,b), (∑ i,core z i)=1)
    (hi : ∀ᶠ z in 𝓝 (q,b), decode (z.1,core z)=z.2) :
    ∀ᶠ v in 𝓝 (q,core (q,b)), (∑ i,v.2 i)=1 → core (v.1,decode v)=v.2 := by
  let f (z : ℝ × (ℝ × (Fin s → ℝ))) := (z.1,Fin.tail (core z))
  let g (u : ℝ × (Fin (s+1) → ℝ)) := (u.1,decode (u.1,fill u.2))
  have ht (w : Fin (s+2) → ℝ) : AnalyticAt ℝ Fin.tail w := AnalyticAt.pi
    fun i ↦ (ContinuousLinearMap.proj i.succ : (Fin (s+2) → ℝ) →L[ℝ] ℝ).analyticAt _
  have hf : AnalyticAt ℝ f (q,b) := analyticAt_fst.prod ((ht _).comp hw)
  have hb : fill (f (q,b)).2=core (q,b) := fill_tail _ hm.self_of_nhds
  have ha : AnalyticAt ℝ (fun u : ℝ × (Fin (s+1) → ℝ) ↦ (u.1,fill u.2)) (f (q,b)) :=
    analyticAt_fst.prod ((analytic_fill _).comp analyticAt_snd)
  have hd' : DifferentiableAt ℝ decode ((f (q,b)).1,fill (f (q,b)).2) := by rw [hb]; exact hd
  have hg : DifferentiableAt ℝ g (f (q,b)) :=
    differentiableAt_fst.prodMk (hd'.comp (f (q,b)) ha.differentiableAt)
  have hgi : ∀ᶠ z in 𝓝 (q,b), g (f z)=z := by
    filter_upwards [hi,hm] with z hz hu
    refine Prod.ext ?_ ?_
    · rfl
    simpa only [g,f,fill_tail _ hu] using hz
  have dim : Module.finrank ℝ (ℝ × (ℝ × (Fin s → ℝ)))=Module.finrank ℝ (ℝ × (Fin (s+1) → ℝ)) := by
    simp [Nat.add_comm]
  have other := other_inverse dim hf hg hgi
  have proj : ContinuousAt (fun v : ℝ × (Fin (s+2) → ℝ) ↦ (v.1,Fin.tail v.2)) (q,core (q,b)) :=
    continuousAt_fst.prodMk ((ht _).continuousAt.comp continuousAt_snd)
  have dec : Tendsto (fun v : ℝ × (Fin (s+2) → ℝ) ↦ (v.1,decode v))
      (𝓝 (q,core (q,b))) (𝓝 (q,b)) := by
    have h := continuousAt_fst.prodMk hd.continuousAt
    convert h.tendsto using 1
    rw [hi.self_of_nhds]
  filter_upwards [proj.tendsto.eventually other,dec.eventually hm] with v hv hu hs
  have heq : Fin.tail (core (v.1,decode v))=Fin.tail v.2 := by
    simpa only [g,f,fill_tail _ hs] using congrArg Prod.snd hv
  exact (fill_tail _ hu).symm.trans ((congrArg fill heq).trans (fill_tail _ hs))

end ForsytheKrylov.SignedRecovery
