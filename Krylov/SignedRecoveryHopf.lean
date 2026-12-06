module
public import Krylov.SignedEulerControl
public import Krylov.SignedRecoveryFamily

/-! Selection of the reduced periodic orbit after localization of the
physical factor, sign and Euler conditions. -/
@[expose] public section
noncomputable section
open Filter Set Polynomial
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject KrylovAnalysis SignedEuler

def RealizesColumns {s : ℕ} (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (P Q : ℝ → ℝ[X]) (d : ℝ → ColumnData.Data) (q : ℝ) : Prop :=
  let X j := sourceX (nodal ξ q) (P q) (Q q) (c q) (η q j)
  (∀ A j, η q j≠A → (P q).eval A≠0 → (Q q).eval A≠0 → X j A = -(d q).col j (-A)) ∧
    (∀ h j, X j (η q h) = -(d q).m h j) ∧ ∀ h,η q h = -(d q).node h

theorem reduced_spectral {s : ℕ} (hs : 4 ≤ s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
    (P Q H : ℝ → ℝ[X]) (d : ℝ → ColumnData.Data) (q₀ : ℝ)
    (w : RawCoreChart s → Fin (s+2) → ℝ)
    (fam : PolynomialFamily ξ η c P Q H q₀ (-(d q₀).a) (d q₀).c)
    (u : FamilyControl hs ξ η c P Q H w q₀ (-(d q₀).a) (d q₀).c)
    (da : AnalyticAt ℝ (fun q ↦ (d q).a) q₀) (dc : ∀ h,ContinuousAt (fun q ↦ (d q).c h) q₀)
    (hneg : ∃ i,Sum.elim (ξ q₀) (η q₀) i<0) (hpos : ∃ i,0<Sum.elim (ξ q₀) (η q₀) i)
    (realizes : ∀ᶠ q in 𝓝 q₀, RealizesColumns ξ η c P Q d q)
    (hopf : ∀ K : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, AnalyticAt ℝ K (q₀,0) →
      ∀ (U : Set ℝ) (V : Set (Fin 6 → ℝ)), U ∈ 𝓝 q₀ → V ∈ 𝓝 0 →
       ∃ q∈U, ∃ T>0, ∃ y : ℝ → Fin 6 → ℝ, Function.Periodic y T ∧
       (∀ t, y t∈V ∧ HasDerivAt y (Mixed.secondOrder (ColumnData.force (d q)) (fun z ↦ K (q,z)) (y t)) t) ∧
       y 0 0≠y (T/2) 0) :
    Nonempty (MixedRealization.SpectralData s) := by
  let G := rawField hs ξ η c H w
  let F := bareRawRestart s hs ξ η c H w
  let x q := Sum.elim (ξ q) (η q)
  have reg := fam.regular.self_of_nhds
  have nx i : ContinuousAt (fun q ↦ x q i) q₀ := by
    cases i with | inl i => exact (reg.1 i).continuousAt | inr i => exact (reg.2.1 i).continuousAt
  have nodes := open_nodes x q₀ nx fam.distinct fam.nonzero hneg hpos
  apply from_local_family hs ξ η c H w G q₀ (-(d q₀).a) (d q₀).c
    (fun i ↦ (reg.1 i).continuousAt) (fun i ↦ (reg.2.1 i).continuousAt)
    reg.2.2.1.continuousAt fam.positive fam.distinct fam.nonzero hneg hpos
    u.sheets u.D u.openD u.base (fun y hy ↦ (u.point (y.1,y.2.1) hy).1 y.2.2.1 y.2.2.2) u.expansion
  intro W hW
  let A (v : ℝ × (Fin 3 → ℝ)) := -(d v.1).a+(-1)*v.2 0
  let K (v : ℝ × (Fin 3 → ℝ)) := correction hs (nodal ξ) η c F (-1) (v.1,A v)
  have kn : kappa (nodal ξ) c q₀ (-(d q₀).a)≠0 := by
    apply div_ne_zero _ fam.positive.ne'
    apply mul_ne_zero (by norm_num)
    rw [show ((nodal ξ q₀).eval (-(d q₀).a))=∏ i,(-(d q₀).a-ξ q₀ i) by simp [nodal,Lagrange.nodal,eval_prod]]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (fam.away (.inl i)).symm
  have kA := correctionAnalytic hs (nodal ξ) η c (phaseP ξ w) (phaseQ ξ w) F
    (-1) (q₀,-(d q₀).a) (u.point _ u.base).1 kn
  have aA : AnalyticAt ℝ A (q₀,0) :=
    (da.comp_of_eq analyticAt_fst rfl).neg.add
      (analyticAt_const.mul (((ContinuousLinearMap.proj 0 :
        (Fin 3 → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd))
  have kAnal : AnalyticAt ℝ K (q₀,0) := kA.comp_of_eq (analyticAt_fst.prod aA) (by simp [A])
  let obs (v : ℝ × (Fin 6 → ℝ)) : ℝ × ℝ × (Fin 2 → ℝ) :=
    let z := Mixed.posPart v.2
    (v.1,A (v.1,z),fun j ↦ (d v.1).c j*Real.exp (z j.succ))
  have proj (i : Fin 3) : Continuous (fun v : ℝ × (Fin 6 → ℝ) ↦ Mixed.posPart v.2 i) :=
    (continuous_apply _).comp continuous_snd
  have zc : Continuous (fun v : ℝ × (Fin 6 → ℝ) ↦ Mixed.posPart v.2) := continuous_pi proj
  have zero : Mixed.posPart (0 : Fin 6 → ℝ)=0 := by funext i; rfl
  have ca : ContinuousAt (fun v : ℝ × (Fin 6 → ℝ) ↦ A (v.1,Mixed.posPart v.2)) (q₀,0) :=
    aA.continuousAt.comp_of_eq (continuous_fst.prodMk zc).continuousAt (by rw [zero])
  have cp : ContinuousAt obs (q₀,0) :=
    continuousAt_fst.prodMk (ca.prodMk (continuousAt_pi.mpr fun i ↦
      ((dc i).comp_of_eq continuousAt_fst rfl).mul ((proj i.succ).continuousAt.rexp)))
  have obs₀ : obs (q₀,0)=(q₀,-(d q₀).a,(d q₀).c) := by simp [obs,A,zero]
  have cp' := cp.tendsto
  rw [obs₀] at cp'
  have td : Tendsto (fun v : ℝ × (Fin 6 → ℝ) ↦ (v.1,A (v.1,Mixed.posPart v.2)))
      (𝓝 (q₀,0)) (𝓝 (q₀,-(d q₀).a)) := by
    simpa [A,zero] using (continuousAt_fst.prodMk ca).tendsto
  have near := (cp'.eventually hW).and (td.eventually (u.openD.mem_nhds u.base))
  obtain ⟨U,hU,V,hV,inUV⟩ := mem_nhds_prod_iff.mp near
  have ok := (nodes.and ((continuousAt_const.eventually_lt reg.2.2.1.continuousAt fam.positive).and
    (fam.regular.and realizes)))
  obtain ⟨q,⟨qu,good⟩,T,hT,y,per,ypr,vis⟩ := hopf K kAnal _ V (inter_mem hU ok) hV
  have goodt (t) := inUV (a:=(q,y t)) ⟨qu,(ypr t).1⟩
  have here (t) := (goodt t).2
  have rc := good.2.2.2
  have law := good.2.2.1
  have gξ : Function.Injective (ξ q) := fun i j h ↦ Sum.inl.inj (good.1.1 (a₁:=Sum.inl i) (a₂:=Sum.inl j) h)
  have xη (i h) : ξ q i≠η q h := fun e ↦ Sum.inl_ne_inr (good.1.1 (a₁:=Sum.inl i) (a₂:=Sum.inr h) e)
  have factor := law.2.2.2.2.2.2.2.1
  have core (i) : (P q).eval (ξ q i)*(Q q).eval (ξ q i)=c q := by
    rw [←eval_mul,factor,eval_add,eval_C,eval_mul,show (nodal ξ q).eval (ξ q i)=0 from
      Lagrange.eval_nodal_at_node (Finset.mem_univ i),zero_mul,add_zero]
  obtain ⟨γ,γper,vγ,γpr⟩ := sourceOrbit hs ξ η c H w q (P q) (Q q) (d q) T hT y per vis
    (fun t ↦ (ypr t).2) (fun t j ↦ by
      have h := u.point _ (here t)
      have v := rc.1 _ j (h.2.2.1 j) h.2.2.2.1 h.2.2.2.2.1
      have eq : -(A (q,Mixed.posPart (y t)))=(d q).a+Mixed.posPart (y t) 0 := by
        dsimp [A]
        ring
      rw [eq] at v
      exact v)
    rc.2.1 rc.2.2 gξ good.2.1 xη core law.2.2.2.2.2.2.2.2 (fun t ↦ u.point _ (here t))
  refine ⟨q,T,γ,hT,γper,fun t ↦ ⟨?_,(γpr t).2.2⟩,vγ⟩
  rw [(γpr t).1,funext (γpr t).2.1]
  exact (goodt t).1

end ForsytheKrylov.SignedRecovery
