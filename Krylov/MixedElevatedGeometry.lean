module

public import Krylov.MixedPolynomialRealization

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Signed Polynomial Filter
open scoped Topology BigOperators

abbrev Labels (m : Nat) := Fin 8 ⊕ (Fin m ⊕ Fin m)

def sheetNodes {m} (B : BoundedNodes) (L Z : ScaledNodes m) (v : ℝ×ℝ) : Labels m → ℝ :=
  Sum.elim (fun i => B true i v) (Sum.elim (fun i => L i v/v.1) (fun i => Z i v/v.1))

def coreLabel {m} (i : Fin ((4+m)+2)) : Labels m :=
  Sum.elim (fun j => Sum.inl (chosen j)) (fun k => Sum.inr (Sum.inr k))
    ((joinEquiv (by omega : (4+m)+2=6+m)).symm i)
def complementLabel {m} (i : Fin ((4+m)-2)) : Labels m :=
  Sum.elim (fun j => Sum.inl (missing j)) (fun k => Sum.inr (Sum.inl k))
    ((joinEquiv (by omega : (4+m)-2=2+m)).symm i)

theorem core_as_sheet {m} (B : BoundedNodes) (L Z : ScaledNodes m) (v : ℝ×ℝ) (i) :
    splitCore B Z v i=sheetNodes B L Z v (coreLabel i) := by
  obtain ⟨j,rfl⟩ := (joinEquiv (by omega : (4+m)+2=6+m)).surjective i
  cases j <;> simp [splitCore,sheetNodes,coreLabel,joined_at]
theorem complement_as_sheet {m} (B : BoundedNodes) (L Z : ScaledNodes m) (v : ℝ×ℝ) (i) :
    splitRemaining B L v i=sheetNodes B L Z v (complementLabel i) := by
  obtain ⟨j,rfl⟩ := (joinEquiv (by omega : (4+m)-2=2+m)).surjective i
  cases j <;> simp [splitRemaining,sheetNodes,complementLabel,joined_at]

theorem labelInjectivity (m : Nat) : Function.Injective (@coreLabel m) ∧
    Function.Injective (@complementLabel m) ∧ ∀ i j, @coreLabel m i≠complementLabel j := by
  have ch : Function.Injective chosen := (show StrictMono chosen by decide +kernel).injective
  have mi : Function.Injective missing := (show StrictMono missing by decide +kernel).injective
  have dis : ∀ i j,chosen i≠missing j := by decide +kernel
  constructor
  · intro i j eq
    obtain ⟨i,rfl⟩ := (joinEquiv (by omega : (4+m)+2=6+m)).surjective i
    obtain ⟨j,rfl⟩ := (joinEquiv (by omega : (4+m)+2=6+m)).surjective j
    cases i <;> cases j <;> simp [coreLabel,ch.eq_iff] at *
    all_goals subst_vars; rfl
  constructor
  · intro i j eq
    obtain ⟨i,rfl⟩ := (joinEquiv (by omega : (4+m)-2=2+m)).surjective i
    obtain ⟨j,rfl⟩ := (joinEquiv (by omega : (4+m)-2=2+m)).surjective j
    cases i <;> cases j <;> simp [complementLabel,mi.eq_iff] at *
    all_goals subst_vars; rfl
  · intro i j
    obtain ⟨i,rfl⟩ := (joinEquiv (by omega : (4+m)+2=6+m)).surjective i
    obtain ⟨j,rfl⟩ := (joinEquiv (by omega : (4+m)-2=2+m)).surjective j
    cases i <;> cases j <;> simp [coreLabel,complementLabel,dis]

theorem differentFar {ι κ : Type} [Fintype ι] [Fintype κ] {q : ℝ}
    (old : ι → ℝ×ℝ → ℝ) (far : κ → ℝ×ℝ → ℝ)
    (oc : ∀ i,ContinuousAt (old i) (0,q)) (fc : ∀ j,ContinuousAt (far j) (0,q))
    (oi : Function.Injective (fun i => old i (0,q))) (fi : Function.Injective (fun j => far j (0,q)))
    (fp : ∀ j,0<far j (0,q)) :
    ∀ᶠ v in 𝓝 ((0:ℝ),q),0<v.1 →
      Function.Injective (Sum.elim (fun i => old i v) (fun j => far j v/v.1)) := by
  classical
  let u : ℝ×ℝ := (0,q)
  have localInj {α : Type} [Fintype α] (f : α → ℝ×ℝ → ℝ) (an : ∀ j,ContinuousAt (f j) u)
      (inj : Function.Injective (fun j => f j u)) :
      ∀ᶠ v in 𝓝 u, Function.Injective (fun i => f i v) := by
    have ne (i j : α) : ∀ᶠ v in 𝓝 u, i≠j → f i v≠f j v := by
      by_cases eq : i=j
      · exact .of_forall (fun _ ne => (ne eq).elim)
      · have h := ((an i).sub (an j)).eventually_ne (sub_ne_zero.mpr (inj.ne eq))
        exact h.mono fun v hv _ => sub_ne_zero.mp hv
    filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (ne i)] with v hv
    exact fun {i j} eq => by_contra (fun neq => hv i j neq eq)
  have ne (i j) : ∀ᶠ v in 𝓝 u, v.1*old i v<far j v :=
    (continuousAt_fst.mul (oc i)).eventually_lt (fc j) (by simpa [u] using fp j)
  filter_upwards [localInj old oc oi,localInj far fc fi,
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (ne i)] with v io iff nx ve
  have dis (i j) : old i v≠far j v/v.1 :=
    ((lt_div_iff₀ ve).mpr ((mul_comm _ _).trans_lt (nx i j))).ne
  intro i j eq
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Sum.inl (io eq)
    | inr j => exact (dis i j eq).elim
  | inr i => cases j with
    | inl j => exact (dis j i eq.symm).elim
    | inr j => exact congrArg Sum.inr (iff ((div_left_inj' ve.ne').mp eq))

theorem interleaved_injective {m} (p r : Fin m → ℝ) (pr : ∀ j,p j<r j)
    (gap : ∀ i j,i<j → r i<p j) : Function.Injective (Sum.elim p r) := by
  have pm : StrictMono p := fun i j ij => (pr i).trans (gap i j ij)
  have rm : StrictMono r := fun i j ij => (gap i j ij).trans (pr j)
  have dis (i j) : p i ≠ r j := by
    rcases lt_trichotomy i j with hj|rfl|hj
    · exact ((pm hj).trans (pr j)).ne
    · exact (pr i).ne
    · exact (gap j i hj).ne'
  intro i j eq
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Sum.inl (pm.injective eq)
    | inr j => exact (dis i j eq).elim
  | inr i => cases j with
    | inl j => exact (dis j i eq.symm).elim
    | inr j => exact congrArg Sum.inr (rm.injective eq)

theorem boundedSheet_injective (q : ℝ) (hq : qOK q) (s : Bool) :
    Function.Injective (fun i => -branch s i q) := by
  have inj : StrictMono (fun i => branch s i q) := by
    intro i j ij
    have gap : ((boxAt wholeInputs s i).hi:ℝ)<(boxAt wholeInputs s j).lo := by exact_mod_cast wholeOrdered s i j ij
    have wide := inside_holds (qInterior hq)
    exact lt_of_mul_lt_mul_right ((branch_spec _ wide s i).1.2.trans_lt
      (gap.trans_le (branch_spec _ wide s j).1.1)) (by norm_num [scale])
  exact fun _ _ eq => inj.injective (neg_injective eq)

theorem sheet_injective_near {m} (p r : Fin m → ℝ) (pp : ∀ j,0<p j)
    (pr : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j)
    (B : BoundedNodes) (L Z : ScaledNodes m) (q : ℝ) (hq : qOK q)
    (bc : ∀ i,ContinuousAt (B true i) (0,q)) (bv : ∀ i,B true i (0,q)= -branch true i q)
    (lc : ∀ i,ContinuousAt (L i) (0,q)) (lv : ∀ i,L i (0,q)=p i)
    (zc : ∀ i,ContinuousAt (Z i) (0,q)) (zv : ∀ i,Z i (0,q)=r i) :
    ∀ᶠ v in 𝓝 ((0:ℝ),q), 0<v.1 → Function.Injective (sheetNodes B L Z v) := by
  let far := Sum.elim L Z
  have fc (i) : ContinuousAt (far i) (0,q) := by cases i <;> first | apply lc | apply zc
  have feq : (fun i => far i (0,q))=Sum.elim p r := by funext i; cases i <;> first | apply lv | apply zv
  have fi := feq ▸ interleaved_injective p r pr gap
  have bi : Function.Injective (fun i => B true i (0,q)) := (funext bv) ▸ boundedSheet_injective q hq true
  have pos (i) : 0<far i (0,q) := by
    cases i with
    | inl j => change 0<L j (0,q); rw [lv]; exact pp j
    | inr j => change 0<Z j (0,q); rw [zv]; exact (pp j).trans (pr j)
  filter_upwards [differentFar (B true) far bc fc bi fi pos] with v hv he
  have eq : sheetNodes B L Z v=Sum.elim (fun i => B true i v) (fun j => far j v/v.1) := by
    funext i; cases i with
    | inl i => rfl
    | inr i => cases i <;> rfl
  exact eq ▸ hv he

#print axioms sheet_injective_near

private theorem sum_injective {ι κ : Type*} (x : ι → ℝ) (y : κ → ℝ)
    (xi : Function.Injective x) (yi : Function.Injective y) (dis : ∀ i j,x i≠y j) :
    Function.Injective (Sum.elim x y) := by
  intro i j eq
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Sum.inl (xi eq)
    | inr j => exact (dis i j eq).elim
  | inr i => cases j with
    | inl j => exact (dis j i eq.symm).elim
    | inr j => exact congrArg Sum.inr (yi eq)

private theorem oldPhase_separation (q a : ℝ) (hq : qOK q) (ha : aOK a) :
    Function.Injective (Sum.elim
      (Sum.elim (fun i => -phaseNodes true q i) (fun i => -phaseNodes false q i))
      (fun _ : Unit => -a)) := by
  have qq : 3<q ∧ q<4 := by
    obtain ⟨l,r⟩ := abs_le.mp hq
    norm_num [MixedContract.qCenter,MixedContract.radius] at l r
    constructor <;> linarith
  have aa : 10<a := by
    obtain ⟨l,r⟩ := abs_le.mp ha
    norm_num [MixedContract.aCenter,MixedContract.radius] at l r
    linarith
  have sorted (f : Bool) : StrictMono (phaseNodes f q) := by
    intro i j ij
    cases f <;> fin_cases i <;> fin_cases j <;> norm_num [phaseNodes] at * <;> linarith
  apply sum_injective
  · apply sum_injective
    · exact fun _ _ eq => (sorted true).injective (neg_injective eq)
    · exact fun _ _ eq => (sorted false).injective (neg_injective eq)
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [phaseNodes] <;> linarith
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro i _
    cases i with
    | inl i => fin_cases i <;> norm_num [phaseNodes] <;> linarith
    | inr i => fin_cases i <;> norm_num [phaseNodes] <;> linarith

theorem phases_coprime_near {m} (p r : Fin m → ℝ) (pp : ∀ j,0<p j)
    (pr : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j)
    (q a : ℝ) (hq : qOK q) (ha : aOK a) (A : ℝ×ℝ → ℝ) (aa : ContinuousAt A (0,q)) (av : A (0,q)=a) :
    ∀ᶠ v in 𝓝 ((0:ℝ),q), 0<v.1 →
      IsCoprime (physicalPhase p v.1 v.2 true) (physicalPhase r v.1 v.2 false) ∧
      (physicalPhase p v.1 v.2 true).eval (-A v)≠0 ∧ (physicalPhase r v.1 v.2 false).eval (-A v)≠0 := by
  let pool : (Fin 4⊕Fin 4)⊕Unit → ℝ×ℝ → ℝ :=
    Sum.elim (Sum.elim (fun i v => -phaseNodes true v.2 i) (fun i v => -phaseNodes false v.2 i)) (fun _ v => -A v)
  let far : Fin m⊕Fin m → ℝ×ℝ → ℝ := fun i _ => Sum.elim p r i
  have pc (i) : ContinuousAt (pool i) (0,q) := by
    cases i with
    | inl i => cases i <;> exact ((phaseNodes_continuous _ _).comp continuous_snd).continuousAt.neg
    | inr i => exact aa.neg
  have fi : Function.Injective (fun i => far i (0,q)) := interleaved_injective p r pr gap
  have pi : Function.Injective (fun i => pool i (0,q)) := by
    have eq : (fun i => pool i (0,q))=Sum.elim
        (Sum.elim (fun i => -phaseNodes true q i) (fun i => -phaseNodes false q i)) (fun _ : Unit => -a) := by
      funext i; cases i with
      | inl i => cases i <;> rfl
      | inr i => exact congrArg Neg.neg av
    rw [eq]; exact oldPhase_separation q a hq ha
  have fp (i) : 0<far i (0,q) := by cases i with
    | inl i => exact pp i
    | inr i => exact (pp i).trans (pr i)
  filter_upwards [differentFar pool far pc (fun _ => continuousAt_const) pi fi fp] with v inj ep
  have distinct := inj ep
  let left : Fin (4+m) → ((Fin 4⊕Fin 4)⊕Unit)⊕(Fin m⊕Fin m) := fun i =>
    Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inl j))) (fun j => Sum.inr (Sum.inl j)) (finSumFinEquiv.symm i)
  let right : Fin (4+m) → ((Fin 4⊕Fin 4)⊕Unit)⊕(Fin m⊕Fin m) := fun i =>
    Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inr j))) (fun j => Sum.inr (Sum.inr j)) (finSumFinEquiv.symm i)
  let geom := Sum.elim (fun i => pool i v) (fun j => far j v/v.1)
  have le (i) : phaseList p v.1 v.2 true i=geom (left i) := by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=4) (n:=m)).surjective i
    cases j <;> simp [phaseList,joinNodes,joinEquiv,geom,left,pool,far]
  have re (i) : phaseList r v.1 v.2 false i=geom (right i) := by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=4) (n:=m)).surjective i
    cases j <;> simp [phaseList,joinNodes,joinEquiv,geom,right,pool,far]
  have de (i j) : left i≠right j := by
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=4) (n:=m)).surjective i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=4) (n:=m)).surjective j
    cases i <;> cases j <;> simp [left,right]
  have center : geom (Sum.inl (Sum.inr ()))= -A v := rfl
  constructor
  · apply coprime_nodal
    intro i j; rw [le,re]; exact distinct.ne (de i j)
  constructor
  · unfold physicalPhase nodal
    apply Lagrange.eval_nodal_not_at_node
    intro i _; rw [←center,le]; apply distinct.ne
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=4) (n:=m)).surjective i
    cases i <;> simp [left]
  · unfold physicalPhase nodal
    apply Lagrange.eval_nodal_not_at_node
    intro i _; rw [←center,re]; apply distinct.ne
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=4) (n:=m)).surjective i
    cases i <;> simp [right]

#print axioms phases_coprime_near
end KrylovAnalysis.Mixed.Elevation
end
