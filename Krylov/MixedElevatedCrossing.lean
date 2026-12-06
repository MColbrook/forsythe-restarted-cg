module

public import Krylov.MixedElevatedForce

@[expose] public section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Filter
open scoped Topology

abbrev BoundedNodes := Bool → Fin 8 → ℝ×ℝ → ℝ
abbrev ScaledNodes (m : Nat) := Fin m → ℝ×ℝ → ℝ

/-- The bounded root slots for the force use the coordinate opposite to
the physical reflected eigenvalues. -/
noncomputable def parameters (B : BoundedNodes) (v : ℝ×ℝ) (a : ℝ) : Nat → ℝ :=
  source a v.2 (fun j => -B true j v) (fun j => -B false j v)

noncomputable def normalized {m} (d : Formula) (p r : Fin m → ℝ)
    (B : BoundedNodes) (Z : ScaledNodes m) (u : (ℝ×ℝ)×ℝ) : ℝ :=
  d.value (parameters B u.1 u.2) u.1.1 p r (fun j => Z j u.1)

theorem analyticParameters (B : BoundedNodes) (q a : ℝ)
    (ba : ∀ s i,AnalyticAt ℝ (B s i) (0,q)) (i : Nat) :
    AnalyticAt ℝ (fun v : (ℝ×ℝ)×ℝ => parameters B v.1 v.2 i) ((0,q),a) := by
  by_cases i0 : i=0
  · subst i; simpa [parameters,source] using (analyticAt_snd : AnalyticAt ℝ Prod.snd (((0:ℝ),q),a))
  by_cases i1 : i=1
  · subst i; simpa [parameters,source,Function.comp_def] using (analyticAt_snd.comp
      (analyticAt_fst : AnalyticAt ℝ Prod.fst (((0:ℝ),q),a)) :
      AnalyticAt ℝ (Prod.snd ∘ Prod.fst) (((0:ℝ),q),a))
  by_cases i10 : i<10
  · let j : Fin 8 := ⟨i-2,by omega⟩
    simp only [parameters,source,if_neg i0,if_neg i1,dif_pos i10]
    exact ((ba true j).comp (f:=Prod.fst) (analyticAt_fst : AnalyticAt ℝ Prod.fst (((0:ℝ),q),a))).neg
  by_cases i18 : i<18
  · let j : Fin 8 := ⟨i-10,by omega⟩
    simp only [parameters,source,if_neg i0,if_neg i1,dif_neg i10,dif_pos i18]
    exact ((ba false j).comp (f:=Prod.fst) (analyticAt_fst : AnalyticAt ℝ Prod.fst (((0:ℝ),q),a))).neg
  · simp [parameters,source,i0,i1,i10,i18,analyticAt_const]

def Compatible {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a : ℝ) : Prop :=
  let x := fun i => B true (chosen i) v
  let z := fun j => Z j v/v.1
  ∀ first : Bool, let b := fun j => (if first then p j else r j)/v.1
    (∀ i,0<x i*boundedMass x z b (reflectedPhase first v.2) (-a) i) ∧
     ∀ j,0<z j*farMass x z b (reflectedPhase first v.2) (-a) j

def RegularCrossing {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a : ℝ) : Prop :=
  normalized discriminant p r B Z (v,a)<0 ∧ normalized determinant p r B Z (v,a)≠0 ∧
  (∀ i : Fin 2, (h i.val).eval (parameters B v a)-a≠0 ∧ normalized (externalSign i) p r B Z (v,a)<0) ∧
  AnalyticAt ℝ (normalized discriminant p r B Z) (v,a) ∧ AnalyticAt ℝ (normalized tr p r B Z) (v,a)

/-- The two physical scalar equilibrium/crossing equations for the
normalized enlarged polynomials have solutions on an analytic graph
over ε. The crossing derivative along the equilibrium stays negative.
For every small positive ε, both phases meet the sign inequalities at
every node on the very same graph. -/
theorem elevatedCrossing {m} (p r : Fin m → ℝ) (pp : ∀ j,0<p j)
    (pr : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j) :
    ∃ (a q : ℝ) (B : BoundedNodes) (Z : ScaledNodes m) (A : ℝ×ℝ → ℝ) (Q : ℝ → ℝ),
      aOK a ∧ qOK q ∧ AnalyticAt ℝ A (0,q) ∧ A (0,q)=a ∧ AnalyticAt ℝ Q 0 ∧ Q 0=q ∧
      (∀ s i,AnalyticAt ℝ (B s i) (0,q) ∧ B s i (0,q)= -branch s i q) ∧
      (∀ j,AnalyticAt ℝ (Z j) (0,q) ∧ Z j (0,q)=r j) ∧
      (∀ᶠ v in 𝓝 ((0:ℝ),q), normalized equilibrium p r B Z (v,A v)=0 ∧ RegularCrossing p r B Z v (A v)) ∧
      (∀ᶠ v in 𝓝 ((0:ℝ),q),
        (∀ s i,boundedSheet p r v.1 v.2 (B s i v)=level s) ∧
        (0<v.1 → (∀ j,boundedSheet p r v.1 v.2 (Z j v/v.1)=1) ∧ Compatible p r B Z v (A v))) ∧
      ∀ᶠ e in 𝓝 (0:ℝ),let v := (e,Q e)
        normalized equilibrium p r B Z (v,A v)=0 ∧ normalized crossing p r B Z (v,A v)=0 ∧
        deriv (fun u => normalized crossing p r B Z ((e,u),A (e,u))) (Q e)<0 ∧
        (∀ s i,boundedSheet p r e (Q e) (B s i v)=level s) ∧
        (0<e → (∀ j,boundedSheet p r e (Q e) (Z j v/e)=1) ∧ Compatible p r B Z v (A v)) := by
  classical
  obtain ⟨a,q,g,d,ha,hq,gv,ga,gf,h0,hs,db⟩ := canonicalTransverse
  choose B bv ba be bg using fun s i => boundedRoots_elevation p r q hq s i
  choose Z zv za zg ze using fun i => distantRoots_elevation p r pp pr gap i true q
  have nzp (i) := (pp i).ne'
  have nzr (i) := ((pp i).trans (pr i)).ne'
  have ins (a' : ℝ) : parameters B (0,q) a'=coords a' q := by
    simp only [parameters,coords,bv,neg_neg]
  have rr : (fun j => Z j (0,q))=r := funext zv
  have ana (D : Formula) (reg : D.original.regular (coords a q))
      (pts : ∀ t∈D.points,t.regular (coords a q)) : AnalyticAt ℝ (normalized D p r B Z) ((0,q),a) := by
    apply D.analytic (fun v : (ℝ×ℝ)×ℝ => parameters B v.1 v.2)
      (fun v => v.1.1) p r (fun v j => Z j v.1) (((0:ℝ),q),a)
      (analyticParameters B q a ba) (analyticAt_fst.comp analyticAt_fst)
      (fun j => (za j).comp (f:=Prod.fst) analyticAt_fst) rfl rr nzp nzr
    · rwa [ins]
    · rwa [ins]
  have reduce (D : Formula) (a' : ℝ) : normalized D p r B Z ((0,q),a')=D.original.eval (coords a' q) := by
    unfold normalized
    rw [ins,rr,D.value_zero _ _ _ nzp nzr]
  have slice : ∀ᶠ t in 𝓝 q,∀ D : Formula,∀ a' : ℝ,
      normalized D p r B Z ((0,t),a')=D.original.eval (coords a' t) := by
    filter_upwards [Filter.eventually_all.mpr fun s => Filter.eventually_all.mpr (bg s),
      Filter.eventually_all.mpr zg] with t bt zt
    intro D a'
    have rr' : (fun j => Z j (0,t))=r := funext zt
    simp only [normalized,parameters,coords,bt,neg_neg,rr',D.value_zero _ _ _ nzp nzr]
  have hi := contained ha hq
  have rf := match_regular _ hi _ _ (by decide) forceMatch
  have rh := match_regular _ hi _ _ (by decide) hopfMatch
  let F := normalized equilibrium p r B Z
  let H := normalized crossing p r B Z
  have fz : F ((0,q),a)=0 := by
    rw [show F ((0,q),a)=force.eval (coords a q) from reduce equilibrium a,←gv]; exact gf.self_of_nhds
  have hz : H ((0,q),a)=0 := (reduce crossing a).trans h0
  have fd : deriv (fun a' => F ((0,q),a')) a≠0 := by
    rw [show (fun a' => F ((0,q),a'))=(fun a' => force.eval (coords a' q)) from funext (reduce equilibrium)]
    rw [(Expr.hasDerivAt _ (fun t => coords t q) a _ (coords_a a q) rf).deriv]
    exact aNonzero a q ha hq
  have fv : ∀ᶠ t in 𝓝 q,F ((0,t),g t)=0 := by
    filter_upwards [slice,gf] with t eq v
    exact (eq equilibrium (g t)).trans v
  have chain : (fun t => H ((0,t),g t)) =ᶠ[𝓝 q] fun t => hopf.eval (coords (g t) t) :=
    slice.mono (fun t eq => eq crossing (g t))
  have negative : deriv (fun t => H ((0,t),g t)) q<0 := by
    rw [chain.deriv_eq,hs.deriv]; linarith [db.2]
  obtain ⟨A,Q,aa,av,qa,qv,ag,af,event⟩ := analyticCrossingContinuation F H a q
    (ana _ rf (points_equilibrium _)) (ana _ rh (points_crossing _)) fz hz fd g ga gv fv negative
  have signs := elevatedPhases p r pp pr gap a q ha hq (fun v => -A v) aa.continuousAt.neg (congrArg Neg.neg av)
    (fun i => B true (chosen i)) Z (fun i => bv true (chosen i)) (fun i => ba true (chosen i))
    (fun i => be true (chosen i)) zv za (fun j => (ze j).mono fun v h => h.2)
  have path : Tendsto (fun e : ℝ => (e,Q e)) (𝓝 0) (𝓝 ((0:ℝ),q)) := by
    rw [←qv]; exact (continuousAt_id.prodMk qa.continuousAt).tendsto
  have regular : ∀ᶠ v in 𝓝 ((0:ℝ),q), RegularCrossing p r B Z v (A v) := by
    let v₀ : (ℝ×ℝ)×ℝ := ((0,q),a)
    have graph : Tendsto (fun v => (v,A v)) (𝓝 ((0:ℝ),q)) (𝓝 v₀) := by
      change Tendsto _ _ (𝓝 ((0,q),a)); rw [←av]; exact (continuousAt_id.prodMk aa.continuousAt).tendsto
    obtain ⟨_,_,_,_,_,_,_,hd,_,sx⟩ := KrylovAnalysis.quarticValues _ hi
    have da := ana discriminant (match_regular _ hi _ _ (by decide) discMatch) (points_discriminant _)
    have detA := ana determinant (match_regular _ hi _ 1052 (by decide) (by decide +kernel)) (points_determinant _)
    have ta := ana tr (match_regular _ hi _ _ (by decide) tauMatch)
      (points_of_subset (by decide +kernel) _)
    have dneg : normalized discriminant p r B Z v₀<0 := (reduce discriminant a).trans_lt (hd.trans (by norm_num))
    have detN : normalized determinant p r B Z v₀≠0 := by
      rw [show normalized determinant p r B Z v₀=det.eval (coords a q) from reduce determinant a]
      exact det_nonzero _ hi
    have ext (i : Fin 2) : ∀ᶠ v in 𝓝 v₀, (h i.val).eval (parameters B v.1 v.2)-v.2≠0 ∧
        normalized (externalSign i) p r B Z v<0 := by
      have ar : (externalSign i).original.regular (coords a q) := by
        fin_cases i
        · exact ⟨trivial,match_regular _ hi _ _ (by decide) cminusMatch⟩
        · exact ⟨trivial,match_regular _ hi _ _ (by decide) cplusMatch⟩
      have signA := ana (externalSign i) ar (points_external i _)
      have sv : normalized (externalSign i) p r B Z v₀<0 := by
        exact (reduce _ a).trans_lt ((original_external i).symm ▸ sx i)
      have loc : (h i.val).regular (coords a q) := by fin_cases i <;> trivial
      have sepA := (expression_analytic (h i.val) (fun v : (ℝ×ℝ)×ℝ => parameters B v.1 v.2)
        v₀ (analyticParameters B q a ba) (by change (h i.val).regular (parameters B (0,q) a); rwa [ins])).sub
          (analyticAt_snd : AnalyticAt ℝ Prod.snd v₀)
      have sep : (h i.val).eval (parameters B (0,q) a)-a≠0 := by rw [ins]; exact nodeSeparation _ hi i
      exact (sepA.continuousAt.eventually_ne sep).and (signA.continuousAt.eventually_lt continuousAt_const sv)
    filter_upwards [graph.eventually (da.continuousAt.eventually_lt continuousAt_const dneg),
      graph.eventually (detA.continuousAt.eventually_ne detN),graph.eventually (Filter.eventually_all.mpr ext),
      graph.eventually da.eventually_analyticAt,graph.eventually ta.eventually_analyticAt] with v v1 v2 v3 v4 v5
    exact ⟨v1,v2,v3,v4,v5⟩
  have nodeEq := Filter.eventually_all.mpr fun s => Filter.eventually_all.mpr (be s)
  have side : ∀ᶠ v in 𝓝 ((0:ℝ),q), 0<v.1 →
      (∀ j,boundedSheet p r v.1 v.2 (Z j v/v.1)=1) ∧ Compatible p r B Z v (A v) := by
    filter_upwards [signs] with v sign ep
    obtain ⟨_,far,phases⟩ := sign ep
    refine ⟨far,fun first => ?_⟩
    cases first <;> exact phases _
  refine ⟨a,q,B,Z,A,Q,ha,hq,aa,av,qa,qv,fun s i => ⟨ba s i,bv s i⟩,fun j => ⟨za j,zv j⟩,
    af.and regular,nodeEq.and side,?_⟩
  filter_upwards [event,path.eventually (nodeEq.and side)] with e ev geo
  exact ⟨ev.1,ev.2.1,ev.2.2,geo⟩

#print axioms elevatedCrossing

end KrylovAnalysis.Mixed.Elevation
