module

public import Krylov.MixedElevatedGeometry
public import Krylov.MixedPolynomialColumns
public import ProofProject.SpectralAnalyticPolynomialFamilies

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Signed Polynomial Filter ProofProject
open scoped Topology BigOperators

structure PhysicalAt {m} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m)
    (A : ℝ×ℝ → ℝ) (v : ℝ×ℝ) : Prop where
  cpos : 0<scaleC p r v.1
  monicP : (physicalPhase p v.1 v.2 true).IsMonicOfDegree (4+m)
  monicQ : (physicalPhase r v.1 v.2 false).IsMonicOfDegree (4+m)
  monicH : (nodal (splitRemaining B L v)).IsMonicOfDegree (4+m-2)
  coprime : IsCoprime (physicalPhase p v.1 v.2 true) (physicalPhase r v.1 v.2 false)
  factor : physicalPhase p v.1 v.2 true*physicalPhase r v.1 v.2 false =
    C (scaleC p r v.1)+nodal (splitCore B Z v)*nodal (splitRemaining B L v)
  inj : Function.Injective (splitCore B Z v)
  core0 : ∀ i,splitCore B Z v i≠0
  mixed : (∃ i,splitCore B Z v i<0) ∧ ∃ i,0<splitCore B Z v i
  coreCenter : ∀ i,splitCore B Z v i≠ -A v
  disjoint : ∀ i j,splitCore B Z v i≠physicalExternal B v j
  externalCenter : ∀ j,physicalExternal B v j≠ -A v
  external0 : ∀ j,physicalExternal B v j≠0
  externalDistinct : Function.Injective (physicalExternal B v)
  centerP : (physicalPhase p v.1 v.2 true).eval (-A v)≠0
  centerQ : (physicalPhase r v.1 v.2 false).eval (-A v)≠0
  positiveLevel : ∀ i,(physicalPhase p v.1 v.2 true).eval (splitCore B Z v i)*
    (physicalPhase r v.1 v.2 false).eval (splitCore B Z v i)=scaleC p r v.1
  negativeLevel : ∀ j,(physicalPhase p v.1 v.2 true).eval (physicalExternal B v j)*
    (physicalPhase r v.1 v.2 false).eval (physicalExternal B v j)= -scaleC p r v.1
  phaseRatio : ∀ first : Bool,let b := if first then p else r
    ∀ i,0<phaseMass (s:=4+m) (splitCore B Z v) (-A v) (physicalPhase b v.1 v.2 first) i/splitCore B Z v i
  externalSign : ∀ j,0<physicalExternal B v j*normalized (amplitude j.val) p r B Z (v,A v)

theorem external_slot (B : BoundedNodes) (v : ℝ×ℝ) (a : ℝ) (i : Fin 2) :
    (h i.val).eval (parameters B v a)= -physicalExternal B v i := by fin_cases i <;> rfl

private theorem enduringSigns (B : BoundedNodes) (q : ℝ) (hq : qOK q)
    (ba : ∀ s i, AnalyticAt ℝ (B s i) (0,q)) (bv : ∀ s i,B s i (0,q)= -branch s i q) :
    ∀ᶠ v in 𝓝 ((0:ℝ),q),0<B true 0 v ∧ B true 7 v<0 ∧ Function.Injective (physicalExternal B v) := by
  have pos : 0<(scale:ℝ) := by norm_num [scale]
  have nlow := (branch_spec q (inside_holds (qInterior hq)) true 0).1.2
  have nhigh := (branch_spec q (inside_holds (qInterior hq)) true 7).1.1
  have low : (boxAt wholeInputs true 0).hi<0 := by decide +kernel
  have high : 0<(boxAt wholeInputs true 7).lo := by decide +kernel
  have lp : 0<B true 0 (0,q) := by
    rw [bv,neg_pos]
    exact neg_of_mul_neg_left (nlow.trans_lt (by exact_mod_cast low)) pos.le
  have hp : B true 7 (0,q)<0 := by
    rw [bv,neg_lt_zero]
    exact pos_of_mul_pos_left ((by exact_mod_cast high : (0:ℝ)<(boxAt wholeInputs true 7).lo).trans_le nhigh) pos.le
  have extIn : Function.Injective (fun i => B false i (0,q)) := (funext (bv false)) ▸ boundedSheet_injective q hq false
  have ext : B false 2 (0,q)≠B false 5 (0,q) := extIn.ne (by decide)
  have ex := ((ba false 2).continuousAt.sub (ba false 5).continuousAt).eventually_ne (sub_ne_zero.mpr ext)
  filter_upwards [continuousAt_const.eventually_lt (ba true 0).continuousAt lp,
    (ba true 7).continuousAt.eventually_lt continuousAt_const hp,ex] with v vv vw neq
  refine ⟨vv,vw,?_⟩
  have dis := sub_ne_zero.mp neq
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | exact (dis eq).elim | exact (dis eq.symm).elim

theorem physicalRecipeNear {m} (p r : Fin m → ℝ) (pp : ∀ j,0<p j)
    (pr : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j)
    (B : BoundedNodes) (Z : ScaledNodes m) (A : ℝ×ℝ → ℝ) (q a : ℝ) (hq : qOK q) (ha : aOK a)
    (ba : ∀ s i, AnalyticAt ℝ (B s i) (0,q)) (bv : ∀ s i,B s i (0,q)= -branch s i q)
    (za : ∀ j,AnalyticAt ℝ (Z j) (0,q)) (zv : ∀ j,Z j (0,q)=r j)
    (aa : ContinuousAt A (0,q)) (av : A (0,q)=a)
    (safe : ∀ᶠ v in 𝓝 ((0:ℝ),q), RegularCrossing p r B Z v (A v))
    (geo : ∀ᶠ v in 𝓝 ((0:ℝ),q), (∀ s i,boundedSheet p r v.1 v.2 (B s i v)=level s) ∧
      (0<v.1 → (∀ j,boundedSheet p r v.1 v.2 (Z j v/v.1)=1) ∧ Compatible p r B Z v (A v))) :
    ∃ L : ScaledNodes m, (∀ j,AnalyticAt ℝ (L j) (0,q) ∧ L j (0,q)=p j) ∧
      ∀ᶠ v in 𝓝 ((0:ℝ),q), 0<v.1 → PhysicalAt p r B L Z A v := by
  classical
  choose L lv la lg le using fun i => distantRoots_elevation p r pp pr gap i false q
  have rp (j) := (pp j).trans (pr j)
  have inj := sheet_injective_near p r pp pr gap B L Z q hq (fun i => (ba true i).continuousAt)
    (bv true) (fun i => (la i).continuousAt) lv (fun i => (za i).continuousAt) zv
  obtain ⟨ci,ui,cdis⟩ := labelInjectivity m
  refine ⟨L,fun j => ⟨la j,lv j⟩,?_⟩
  filter_upwards [inj,geo,safe,phases_coprime_near p r pp pr gap q a hq ha A aa av,
    Filter.eventually_all.mpr le,enduringSigns B q hq ba bv] with v inj geo reg co lroot ends ep
  let P := physicalPhase p v.1 v.2 true
  let Q := physicalPhase r v.1 v.2 false
  let c := scaleC p r v.1
  let x := splitCore B Z v
  let y := splitRemaining B L v
  let eta := physicalExternal B v
  let nodes := sheetNodes B L Z v
  have cp : 0<c := positive_scaleC p r v.1 ep pp rp
  have iz : Function.Injective nodes := inj ep
  have ix : Function.Injective x := by rw [show x=nodes ∘ coreLabel from funext (core_as_sheet B L Z v)]; exact iz.comp ci
  have iy : Function.Injective y := by rw [show y=nodes ∘ complementLabel from funext (complement_as_sheet B L Z v)]; exact iz.comp ui
  have xy (i j) : x i≠y j := by
    rw [show x i=nodes (coreLabel i) from core_as_sheet B L Z v i,
      show y j=nodes (complementLabel j) from complement_as_sheet B L Z v j]
    exact iz.ne (cdis i j)
  have lvls (i : Labels m) : boundedSheet p r v.1 v.2 (nodes i)=1 := by
    cases i with
    | inl i => exact geo.1 true i
    | inr i => cases i with
      | inl i => exact ((lroot i).2 ep).1
      | inr i => exact (geo.2 ep).1 i
  have prod (t) : P.eval t*Q.eval t=c*boundedSheet p r v.1 v.2 t :=
    physicalProduct p r v.1 v.2 t ep.ne' (fun j => (pp j).ne') (fun j => (rp j).ne')
  have nx i : P.eval (x i)*Q.eval (x i)=c := by
    rw [prod,show x i=nodes (coreLabel i) from core_as_sheet B L Z v i,lvls,mul_one]
  have ny i : P.eval (y i)*Q.eval (y i)=c := by
    rw [prod,show y i=nodes (complementLabel i) from complement_as_sheet B L Z v i,lvls,mul_one]
  have ne j : P.eval (eta j)*Q.eval (eta j)= -c := by
    rw [prod,show boundedSheet p r v.1 v.2 (eta j)= -1 from geo.1 false (![2,5] j),mul_neg_one]
  have sgn := compatible_signed_phases p r B Z v (A v) (geo.2 ep).2
  have ext j : 0<eta j*normalized (amplitude j.val) p r B Z (v,A v) := by
    have h := (reg.2.2.1 j).2
    change (Quartic.h j.val).eval (parameters B v (A v))*normalized (amplitude j.val) p r B Z (v,A v)<0 at h
    rw [external_slot,neg_mul,neg_lt_zero] at h
    exact h
  have hp : P.IsMonicOfDegree (4+m) := nodal_monic _
  have hq' : Q.IsMonicOfDegree (4+m) := nodal_monic _
  refine ⟨cp,hp,hq',nodal_monic _,(co ep).1,factorAtLevel (by omega) P Q hp hq' c x y ix iy xy nx ny,ix,
    ?_,?_,?_,?_,?_,?_,ends.2.2,(co ep).2.1,(co ep).2.2,nx,ne,?_,ext⟩
  · intro i
    exact (mul_ne_zero_iff.mp (sgn true i).ne').1
  · let h : (4+m)+2=6+m := by omega
    refine ⟨⟨joinEquiv h (Sum.inl 5),?_⟩,⟨joinEquiv h (Sum.inl 0),?_⟩⟩
    · simpa [splitCore,joined_at,chosen] using ends.2.1
    · simpa [splitCore,joined_at,chosen] using ends.1
  · intro i eq
    change x i= -A v at eq
    have hz := (sgn true i)
    change 0<x i*phaseMass (s:=4+m) x (-A v) P i at hz
    simp [phaseMass,eq] at hz
  · intro i j eq
    change x i=eta j at eq
    have h := nx i
    rw [eq,ne j] at h
    linarith
  · intro j eq
    have h := (reg.2.2.1 j).1
    rw [external_slot,eq,neg_neg,sub_self] at h
    exact h rfl
  · intro j
    exact (mul_ne_zero_iff.mp (ext j).ne').1
  · intro first b i
    rcases mul_pos_iff.mp (sgn first i) with pos|neg
    · exact div_pos pos.2 pos.1
    · exact div_pos_of_neg_of_neg neg.2 neg.1

#print axioms physicalRecipeNear

theorem nodal_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n} (x : E → Fin n → ℝ) (v : E) (xa : ∀ i,AnalyticAt ℝ (fun y => x y i) v) :
    SpectralPolynomialCoeffAnalyticAt (fun y => nodal (x y)) v := by
  have prodA (S : Finset (Fin n)) : SpectralPolynomialCoeffAnalyticAt
      (fun y => ∏ i∈S,(Polynomial.X-C (x y i))) v := by
    induction S using Finset.induction_on with
    | empty => intro j; simp [analyticAt_const]
    | @insert i S h ih =>
      simp only [Finset.prod_insert h]
      apply SpectralPolynomialCoeffAnalyticAt.mul _ ih
      exact (show SpectralPolynomialCoeffAnalyticAt (fun _ : E => Polynomial.X) v from
        fun j => analyticAt_const).sub (spectralPolynomialC_coeffAnalyticAt (xa i))
  exact prodA Finset.univ

structure PhysicalAnalytic {m} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m) (v : ℝ×ℝ) : Prop where
  core : ∀ i,AnalyticAt ℝ (fun t => splitCore B Z t i) v
  external : ∀ j,AnalyticAt ℝ (fun t => physicalExternal B t j) v
  complement : ∀ i,AnalyticAt ℝ (fun t => splitRemaining B L t i) v
  phaseP : SpectralPolynomialCoeffAnalyticAt (fun t : ℝ×ℝ => physicalPhase p t.1 t.2 true) v
  phaseQ : SpectralPolynomialCoeffAnalyticAt (fun t : ℝ×ℝ => physicalPhase r t.1 t.2 false) v
  quotient : SpectralPolynomialCoeffAnalyticAt (fun t => nodal (splitRemaining B L t)) v
  level : AnalyticAt ℝ (fun t : ℝ×ℝ => scaleC p r t.1) v

theorem physicalAnalyticNear {m} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m) (q : ℝ)
    (ba : ∀ s i,AnalyticAt ℝ (B s i) (0,q)) (la : ∀ i,AnalyticAt ℝ (L i) (0,q))
    (za : ∀ i,AnalyticAt ℝ (Z i) (0,q)) :
    ∀ᶠ v in 𝓝 ((0:ℝ),q),v.1≠0 → PhysicalAnalytic p r B L Z v := by
  have b := Filter.eventually_all.mpr fun s => Filter.eventually_all.mpr fun i => (ba s i).eventually_analyticAt
  filter_upwards [b,Filter.eventually_all.mpr fun j => (la j).eventually_analyticAt,
    Filter.eventually_all.mpr fun j => (za j).eventually_analyticAt] with v b l z nz
  have joined {l r n : Nat} (h : n=l+r) (x : ℝ×ℝ → Fin l → ℝ) (y : ℝ×ℝ → Fin r → ℝ)
      (xa : ∀ i,AnalyticAt ℝ (fun t => x t i) v) (ya : ∀ i,AnalyticAt ℝ (fun t => y t i) v) (i) :
      AnalyticAt ℝ (fun t => joinNodes h (x t) (y t) i) v := by
    obtain ⟨i,rfl⟩ := (joinEquiv h).surjective i
    cases i <;> simp only [joined_at,Sum.elim_inl,Sum.elim_inr] <;> first | apply xa | apply ya
  have coreA i : AnalyticAt ℝ (fun t => splitCore B Z t i) v :=
    joined _ _ _ (fun j => b true (chosen j)) (fun j => (z j).div analyticAt_fst nz) i
  have compA i : AnalyticAt ℝ (fun t => splitRemaining B L t i) v :=
    joined _ _ _ (fun j => b true (missing j)) (fun j => (l j).div analyticAt_fst nz) i
  have phaseA (first : Bool) (root : Fin m → ℝ) : SpectralPolynomialCoeffAnalyticAt
      (fun t : ℝ×ℝ => physicalPhase root t.1 t.2 first) v := by
    apply nodal_analytic (fun t : ℝ×ℝ => phaseList root t.1 t.2 first)
    intro i
    apply joined rfl (fun t j => -phaseNodes first t.2 j) (fun t j => root j/t.1)
    · intro j; cases first <;> fin_cases j <;> simp [phaseNodes] <;> first | exact analyticAt_const | exact analyticAt_snd.neg
    · intro j; exact analyticAt_const.div analyticAt_fst nz
  have scaleA (root : Fin m → ℝ) : AnalyticAt ℝ (fun t : ℝ×ℝ => ∏ j,-root j/t.1) v :=
    Finset.univ.analyticAt_fun_prod fun _ _ => analyticAt_const.div analyticAt_fst nz
  exact ⟨coreA,fun j => b false (![2,5] j),compA,phaseA true p,phaseA false r,
    nodal_analytic _ _ compA,(scaleA p).mul (scaleA r)⟩

#print axioms physicalAnalyticNear
end KrylovAnalysis.Mixed.Elevation
end
