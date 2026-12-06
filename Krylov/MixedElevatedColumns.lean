module

public import Krylov.MixedElevatedSpectrum

@[expose] public section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Filter
open scoped Topology BigOperators

variable {m : Nat}

private theorem productRule {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b : ι → ℝ) (e y : ℝ) (nb : ∀ i∈S, b i≠0) (nv : ∀ i∈S,a i+e*y≠0) :
    let F := fun t => ∏ i∈S,(a i+e*t)/b i
    F y≠0 ∧ HasDerivAt F (F y*∑ i∈S,e/(a i+e*y)) y := by
  induction S using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert j S jn ih =>
    have h := ih (fun i hi => nb i (Finset.mem_insert_of_mem hi))
      (fun i hi => nv i (Finset.mem_insert_of_mem hi))
    have bj := nb j (Finset.mem_insert_self j S)
    have aj := nv j (Finset.mem_insert_self j S)
    have d : HasDerivAt (fun t => (a j+e*t)/b j) (e/b j) y := by
      simpa using (((hasDerivAt_id' y).const_mul e).const_add (a j)).div_const (b j)
    dsimp only at *
    simp only [Finset.prod_insert jn,Finset.sum_insert jn]
    refine ⟨mul_ne_zero (div_ne_zero aj bj) h.1,?_⟩
    convert d.mul h.2 using 1 <;> first | rfl | (field_simp [aj,bj] <;> ring)

noncomputable def polyValue (k : Factor) (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (y : ℝ) :=
  productAt ins k.roots y * ∏ i,(centers p r z k i+e*y)/norms p r k i
noncomputable def logValue (k : Factor) (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (y : ℝ) :=
  logarithmicSum ins k.roots y + ∑ i,e/(centers p r z k i+e*y)

theorem polyValue_deriv (k : Factor) (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (y : ℝ)
    (old : ∀ d∈k.roots,y≠d.eval ins) (nn : ∀ i,norms p r k i≠0)
    (nz : ∀ i,centers p r z k i+e*y≠0) :
    polyValue k ins e p r z y≠0 ∧ HasDerivAt (polyValue k ins e p r z)
      (polyValue k ins e p r z y*logValue k ins e p r z y) y := by
  obtain ⟨ne,der⟩ := product_derivative ins k.roots old
  obtain ⟨nd,df⟩ := productRule Finset.univ (centers p r z k) (norms p r k) e y (fun j _ => nn j) (fun j _ => nz j)
  refine ⟨mul_ne_zero ne nd,?_⟩
  convert der.mul df using 1 <;> first | rfl | (unfold polyValue logValue; ring)

private theorem val_poly (k : Factor) (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (t : Expr) :
    (Formula.val k t).value ins e p r z=polyValue k ins e p r z (t.eval ins) := by
  simp only [Formula.value,pl_eval,polyValue]
private theorem val_log (k : Factor) (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (t : Expr) :
    (Formula.logD k t).value ins e p r z=logValue k ins e p r z (t.eval ins) := by
  simp only [Formula.value,ld_eval,logValue]
private lemma vadd (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (d f : Formula) :
    (d+f).value ins e p r z=d.value ins e p r z+f.value ins e p r z := rfl
private lemma vsub (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (d f : Formula) :
    (d-f).value ins e p r z=d.value ins e p r z-f.value ins e p r z := rfl
private lemma vmul (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (d f : Formula) :
    (d*f).value ins e p r z=d.value ins e p r z*f.value ins e p r z := rfl
private lemma vdiv (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (d f : Formula) :
    (d/f).value ins e p r z=d.value ins e p r z/f.value ins e p r z := rfl
private lemma vneg (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (d : Formula) :
    (-d).value ins e p r z= -d.value ins e p r z := rfl
private lemma vone (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) :
    (1:Formula).value ins e p r z=1 := by change ((1:ℤ):ℝ)/((1:ℕ):ℝ)=1; norm_num
private lemma vfour (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) :
    (4:Formula).value ins e p r z=4 := by change ((4:ℤ):ℝ)/((1:ℕ):ℝ)=4; norm_num

/-- The off-diagonal normalized column as a function of its spatial
argument, with all phase and core roots fixed. -/
noncomputable def spatialColumn (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (i : Fin 2) (y : ℝ) :=
  let g := (h i.val).eval ins
  let val := fun k => polyValue k ins e p r z
  4*val .P g*val .D y*((val .P g/val .P y-val .Q g/val .Q y)/(g-y))

theorem column_base (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (i : Fin 2) :
    (X i.val).value ins e p r z=spatialColumn ins e p r z i (ins 0) := by
  simp only [X,column,Bool.false_eq_true,ite_false,vdiv,vsub,vmul,val_poly,vfour,spatialColumn]
  rfl

/-- The derivative in the normalized force recipe is the spatial
derivative of the off-diagonal column for every elevated configuration. -/
theorem spatialColumn_deriv (ins : Nat → ℝ) (e : ℝ) (p r z : Fin m → ℝ) (i : Fin 2)
    (old : ∀ (k : Factor),∀ d∈k.roots,ins 0≠d.eval ins)
    (nn : ∀ k j,norms p r k j≠0) (nz : ∀ k j,centers p r z k j+e*ins 0≠0)
    (sep : (h i.val).eval ins-ins 0≠0) :
    HasDerivAt (spatialColumn ins e p r z i) ((Xprime i.val).value ins e p r z) (ins 0) := by
  let g := (h i.val).eval ins
  let val := fun k => polyValue k ins e p r z
  let ld := fun k => logValue k ins e p r z (ins 0)
  have hs (k : Factor) := polyValue_deriv k ins e p r z (ins 0) (old k) (nn k) (nz k)
  obtain ⟨p0,pd⟩ := hs .P
  obtain ⟨q0,qd⟩ := hs .Q
  obtain ⟨_,dd⟩ := hs .D
  have der := (dd.const_mul (4*val .P g)).mul
    ((((hasDerivAt_const (ins 0) (val .P g)).div pd p0).sub
      ((hasDerivAt_const (ins 0) (val .Q g)).div qd q0)).div
      ((hasDerivAt_const (ins 0) g).sub (hasDerivAt_id' (ins 0))) sep)
  convert der using 1
  · funext y; rfl
  · simp only [Xprime,vmul,vadd,vsub,vdiv,vneg,vone,vfour,val_poly,val_log,column_base]
    change spatialColumn ins e p r z i (ins 0)*(ld .D+1/(g-ins 0))+
      4*val .P g*val .D (ins 0)*(-val .P g/val .P (ins 0)*ld .P+val .Q g/val .Q (ins 0)*ld .Q)/(g-ins 0)=_
    unfold spatialColumn
    simp only [Pi.div_apply,Pi.sub_apply]
    dsimp only [g,val,ld] at *
    field_simp [p0,q0,sep]
    ring

#print axioms spatialColumn_deriv

private lemma root_parameter (B : BoundedNodes) (v : ℝ×ℝ) (a b : ℝ)
    (k : Factor) (d : Expr) (hd : d ∈ k.roots) :
    d.eval (parameters B v a)=d.eval (parameters B v b) := by
  cases k <;> simp [Factor.roots,p,r,core] at hd
  all_goals rcases hd with rfl|rfl|rfl|h
  all_goals first | rfl | rcases h with rfl|rfl|rfl <;> rfl

private lemma poly_parameter (B : BoundedNodes) (v : ℝ×ℝ) (a b : ℝ) (k : Factor)
    (e : ℝ) (p r z : Fin m → ℝ) (t : ℝ) :
    polyValue k (parameters B v a) e p r z t=polyValue k (parameters B v b) e p r z t := by
  unfold polyValue productAt
  have eq : k.roots.map (fun d => t-d.eval (parameters B v a))=k.roots.map (fun d => t-d.eval (parameters B v b)) :=
    List.map_congr_left fun d hd => congrArg (fun x => t-x) (root_parameter B v a b k d hd)
  rw [eq]

theorem trueColumn {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a y : ℝ) (i : Fin 2) :
    normalized (X i.val) p r B Z (v,y) =
      spatialColumn (parameters B v a) v.1 p r (fun j => Z j v) i y := by
  unfold normalized
  rw [column_base]
  change spatialColumn (parameters B v y) _ _ _ _ i y=_
  have hconst : (h i.val).eval (parameters B v y)=(h i.val).eval (parameters B v a) := by fin_cases i <;> rfl
  unfold spatialColumn
  simp only [hconst,poly_parameter B v y a]

theorem normalizedColumn_deriv {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (v : ℝ×ℝ) (a : ℝ) (i : Fin 2) (old : ∀ (k : Factor),∀ d∈k.roots,a≠d.eval (parameters B v a))
    (nn : ∀ k j,norms p r k j≠0) (nz : ∀ k j,centers p r (fun u => Z u v) k j+v.1*a≠0)
    (sep : (h i.val).eval (parameters B v a)-a≠0) :
    HasDerivAt (fun t => normalized (X i.val) p r B Z (v,t))
      (normalized (Xprime i.val) p r B Z (v,a)) a := by
  rw [show (fun t => normalized (X i.val) p r B Z (v,t))=spatialColumn (parameters B v a) v.1 p r (fun j => Z j v) i
    from funext (fun t => trueColumn p r B Z v a t i)]
  exact spatialColumn_deriv _ _ _ _ _ _ old nn nz sep

/-- Any lifted force expression regular at the original quartic gives
an analytic germ in all three parameters. The base value is the
original expression. This applies separately to every evaluation and
logarithmic derivative in the column and equilibrium formulas. -/
theorem normalizedGerm {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (q a : ℝ) (ba : ∀ s i, AnalyticAt ℝ (B s i) (0,q))
    (bv : ∀ s i,B s i (0,q)= -branch s i q)
    (za : ∀ j,AnalyticAt ℝ (Z j) (0,q)) (zv : ∀ j,Z j (0,q)=r j)
    (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0) (D : Formula)
    (reg : D.original.regular (coords a q)) (pts : ∀ t∈D.points,t.regular (coords a q)) :
    AnalyticAt ℝ (normalized D p r B Z) ((0,q),a) ∧
      normalized D p r B Z ((0,q),a)=D.original.eval (coords a q) := by
  have ins : parameters B (0,q) a=coords a q := by simp only [parameters,coords,bv,neg_neg]
  have rr : (fun j => Z j (0,q))=r := funext zv
  constructor
  · apply D.analytic (fun v : (ℝ×ℝ)×ℝ => parameters B v.1 v.2)
      (fun v => v.1.1) p r (fun v j => Z j v.1) (((0:ℝ),q),a)
      (analyticParameters B q a ba) (analyticAt_fst.comp analyticAt_fst)
      (fun j => (za j).comp (f:=Prod.fst) analyticAt_fst) rfl rr np nr
    · rwa [ins]
    · rwa [ins]
  · unfold normalized
    rw [ins,rr,D.value_zero _ _ _ np nr]

#print axioms normalizedColumn_deriv
#print axioms normalizedGerm

/-- All spatial columns, matrix entries and amplitudes are jointly
analytic near the quartic; at every nearby point the analytic spatial
derivative agrees with the lifted formula for X′. -/
theorem regularColumnsNear {m} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (q a : ℝ) (hq : qOK q) (ha : aOK a)
    (ba : ∀ s i, AnalyticAt ℝ (B s i) (0,q)) (bv : ∀ s i,B s i (0,q)= -branch s i q)
    (za : ∀ j,AnalyticAt ℝ (Z j) (0,q)) (zv : ∀ j,Z j (0,q)=r j)
    (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0) :
    ∀ᶠ w in 𝓝 (((0:ℝ),q),a),
      ∀ j : Fin 2, AnalyticAt ℝ (normalized (X j.val) p r B Z) w ∧
        HasDerivAt (fun y => normalized (X j.val) p r B Z (w.1,y)) (normalized (Xprime j.val) p r B Z w) w.2 ∧
        AnalyticAt ℝ (normalized (amplitude j.val) p r B Z) w ∧
        ∀ i : Fin 2, AnalyticAt ℝ (normalized (matrix i.val j.val) p r B Z) w := by
  classical
  let u : (ℝ×ℝ)×ℝ := ((0,q),a)
  let raw := fun w : (ℝ×ℝ)×ℝ => parameters B w.1 w.2
  have hraw : raw u=coords a q := by simp [raw,u,parameters,coords,bv]
  have par := analyticParameters B q a ba
  have hi := contained ha hq
  have avoid := force_root_avoid _ hi
  have avoid0 (k : Factor) : ∀ d∈k.roots,a≠d.eval (raw u) := by
    rw [hraw]; cases k
    · exact avoid.1
    · exact avoid.2.1
    · exact avoid.2.2
  have safe (k : Factor) (d : Expr) (hd : d∈k.roots) : d.regular (raw u) := by
    cases k <;> simp [Factor.roots,Quartic.p,Quartic.r,core] at hd
    all_goals rcases hd with rfl|rfl|rfl|h
    all_goals first | trivial | rcases h with rfl|rfl|rfl <;> trivial
  have old (k : Factor) : ∀ᶠ w in 𝓝 u,∀ d∈k.roots,w.2≠d.eval (raw w) := by
    let S := k.roots.toFinset
    have term (d : S) : ∀ᶠ w in 𝓝 u,w.2≠d.val.eval (raw w) := by
      have mem : d.val∈k.roots := List.mem_toFinset.mp (show d.val∈k.roots.toFinset from d.property)
      have valA := expression_analytic d.val raw u par (safe k d.val mem)
      have ev := (continuousAt_snd.sub valA.continuousAt).eventually_ne (sub_ne_zero.mpr (avoid0 k _ mem))
      exact ev.mono fun w hw => sub_ne_zero.mp hw
    filter_upwards [Filter.eventually_all.mpr term] with w all d hd
    exact all ⟨d,by simpa [S] using hd⟩
  have extra (k : Factor) : ∀ᶠ w in 𝓝 u,∀ j,centers p r (fun l => Z l w.1) k j+w.1.1*w.2≠0 := by
    apply Filter.eventually_all.mpr
    intro j
    have ac : ContinuousAt (fun w : (ℝ×ℝ)×ℝ => centers p r (fun l => Z l w.1) k j) u := by
      cases k <;> first | exact continuousAt_const | exact (za j).continuousAt.comp (f:=Prod.fst) continuousAt_fst
    apply (ac.add ((continuousAt_fst.comp (f:=Prod.fst) continuousAt_fst).mul continuousAt_snd)).eventually_ne
    cases k <;> simp [u,centers,zv,np,nr]
  have sep (j : Fin 2) : ∀ᶠ w in 𝓝 u,(h j.val).eval (raw w)-w.2≠0 := by
    have reg : (h j.val).regular (raw u) := by fin_cases j <;> trivial
    apply ((expression_analytic _ raw u par reg).continuousAt.sub continuousAt_snd).eventually_ne
    change (h j.val).eval (raw u)-a≠0
    rw [hraw]; exact nodeSeparation _ hi j
  have fac (D : Formula) (rr : D.original.regular (coords a q)) (hp : D.points⊆[Quartic.a,h 0,h 1]) :
      ∀ᶠ w in 𝓝 u,AnalyticAt ℝ (normalized D p r B Z) w :=
    (normalizedGerm p r B Z q a ba bv za zv np nr D rr (points_of_subset hp _)).1.eventually_analyticAt
  have rf := match_regular _ hi _ _ (by decide) forceMatch
  have rd : det.regular (coords a q) := match_regular _ hi _ 1052 (by decide) (by decide +kernel)
  have Xreg (j : Fin 2) : (X j.val).original.regular (coords a q) := by
    fin_cases j
    · exact rf.1.2.1
    · exact rf.2.1
  have Creg (j : Fin 2) : (amplitude j.val).original.regular (coords a q) := by
    fin_cases j
    · exact rf.1.2.2
    · exact rf.2.2
  have Mreg (i j : Fin 2) : (matrix i.val j.val).original.regular (coords a q) := by
    fin_cases i <;> fin_cases j
    · exact rd.1.1
    · exact rd.2.1
    · exact rd.2.2
    · exact rd.1.2
  have nn (k : Factor) (j) : norms p r k j≠0 := by cases k <;> first | exact np j | exact nr j
  apply Filter.eventually_all.mpr
  intro j
  have xx := fac _ (Xreg j) (by fin_cases j <;> decide +kernel)
  have cc := fac _ (Creg j) (by fin_cases j <;> decide +kernel)
  have mm (i : Fin 2) := fac _ (Mreg i j) (by fin_cases i <;> fin_cases j <;> decide +kernel)
  filter_upwards [xx,cc,Filter.eventually_all.mpr mm,old .P,old .Q,old .D,
    extra .P,extra .Q,extra .D,sep j] with w ax ac am op oq od xp xq xd sp
  refine ⟨ax,normalizedColumn_deriv p r B Z w.1 w.2 j ?_ nn ?_ sp,ac,am⟩
  · intro k; cases k <;> assumption
  · intro k; cases k <;> assumption

#print axioms regularColumnsNear

end KrylovAnalysis.Mixed.Elevation
