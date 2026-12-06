module

public import Krylov.MixedTransverse

@[expose] public section

namespace KrylovAnalysis.Mixed
open Polynomial ProofProject Filter
open scoped Topology BigOperators

/-- Continuation of a simple real root with an arbitrary finite-dimensional
parameter. The parameter used below is (ε,q), where ε=1/R. -/
theorem analytic_zero_unique_of_simple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (u : E) (x : ℝ) (an : AnalyticAt ℝ F (u,x))
    (value : F (u,x)=0) (simple : deriv (fun t => F (u,t)) x≠0) :
    ∃ f : E → ℝ, f u=x ∧ AnalyticAt ℝ f u ∧ (∀ᶠ b in 𝓝 u, F (b,f b)=0) ∧
      ∀ᶠ z in 𝓝 (u,x), F z=0 ↔ f z.1=z.2 := by
  have inv : (fderiv ℝ F (u,x) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
    rw [ProofProject.AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice an]
    exact simple
  let f := an.hasStrictFDerivAt.implicitFunctionOfProdDomain inv
  have val : f u=x := eq_of_tendsto_nhds (an.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain inv)
  refine ⟨f,val,ProofProject.AnalyticAt.implicitFunctionOfProdDomain an inv,?_,?_⟩
  · filter_upwards [an.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain inv] with b h
    exact h.trans value
  · simpa only [value] using an.hasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv

theorem analytic_zero_of_simple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (u : E) (x : ℝ) (an : AnalyticAt ℝ F (u,x))
    (value : F (u,x)=0) (simple : deriv (fun t => F (u,t)) x≠0) :
    ∃ f : E → ℝ, f u=x ∧ AnalyticAt ℝ f u ∧ ∀ᶠ b in 𝓝 u, F (b,f b)=0 := by
  obtain ⟨f,v,a,z,_⟩ := analytic_zero_unique_of_simple F u x an value simple
  exact ⟨f,v,a,z⟩

noncomputable def pairProduct {m : Nat} (p r : Fin m → ℝ) (z : ℝ) : ℝ :=
  ∏ i, (1-z/p i)*(1-z/r i)

private theorem pair_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Nat} (p r : Fin m → ℝ) {z : E → ℝ} {b : E} (h : AnalyticAt ℝ z b) :
    AnalyticAt ℝ (fun b => pairProduct p r (z b)) b := by
  exact Finset.univ.analyticAt_fun_prod fun i _ =>
    (analyticAt_const.sub (h.div_const (c:=p i))).mul (analyticAt_const.sub (h.div_const (c:=r i)))

noncomputable def boundedSheet {m : Nat} (p r : Fin m → ℝ) (e q t : ℝ) :=
  phaseProduct (-t) q*pairProduct p r (e*t)

/-- All the original roots on each of the two reflected quartic sheets
continue analytically as the pairs Rp_i,Rr_i are attached. -/
theorem boundedRoots_elevation {m : Nat} (p r : Fin m → ℝ) (q : ℝ) (hq : qOK q)
    (positive : Bool) (j : Fin 8) :
    ∃ f : ℝ × ℝ → ℝ, f (0,q)= -branch positive j q ∧ AnalyticAt ℝ f (0,q) ∧
      (∀ᶠ b in 𝓝 ((0:ℝ),q), boundedSheet p r b.1 b.2 (f b)=level positive) ∧
      (∀ᶠ t in 𝓝 q, f (0,t)= -branch positive j t) := by
  let u := branch positive j q
  let l := level positive
  let F := fun z : (ℝ × ℝ) × ℝ => boundedSheet p r z.1.1 z.1.2 z.2 - l
  let base : (ℝ × ℝ) × ℝ := ((0,q),-u)
  have e : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.1) base := analyticAt_fst.comp analyticAt_fst
  have q' : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) base := analyticAt_snd.comp analyticAt_fst
  have t' : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => -z.2) base := analyticAt_snd.neg
  have fix : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => fixedPoly.eval (-z.2)) base := by
    simpa [aeval_def] using t'.aeval_polynomial fixedPoly
  have an : AnalyticAt ℝ F base := by
    change AnalyticAt ℝ (fun z : (ℝ×ℝ)×ℝ => phaseProduct (-z.2) z.1.2*pairProduct p r (z.1.1*z.2)-l) base
    simp only [phase_factor]
    exact ((fix.mul (t'.sub q')).mul (pair_analytic p r (e.mul analyticAt_snd))).sub analyticAt_const
  have simpl (t : ℝ) : F ((0,q),t) = (levelPoly q l).eval (-t) := by
    simp [F,boundedSheet,levelPoly_eval,pairProduct]
  have qwide := inside_holds (qInterior hq)
  have at0 : F base=0 := by
    rw [show F base=F ((0,q),-u) from rfl,simpl,neg_neg,levelPoly_eval,(branch_spec q qwide positive j).2,sub_self]
  have nz := branch_simple q qwide positive j
  have der : HasDerivAt (fun x => F ((0,q),x)) (-((levelPoly q l).derivative.eval u)) (-u) := by
    have comp := ((levelPoly q l).hasDerivAt (-(-u))).comp (-u) (hasDerivAt_id' (-u)).neg
    simpa [simpl,Function.comp_def] using comp
  obtain ⟨f,v,a,eq,uniq⟩ := analytic_zero_unique_of_simple F (0,q) (-u) an at0
    (by rw [der.deriv]; exact neg_ne_zero.mpr nz)
  refine ⟨f,v,a,eq.mono (fun b h => sub_eq_zero.mp h),?_⟩
  have rootCont : ContinuousAt (branch positive j) q := (branch_analytic_and_deriv q (qInterior hq) positive j).1.continuousAt
  have path : Tendsto (fun t : ℝ => (((0:ℝ),t),-branch positive j t)) (𝓝 q) (𝓝 ((0,q),-u)) :=
    (continuousAt_const.prodMk continuousAt_id |>.prodMk rootCont.neg).tendsto
  have qi : {t | Inside wholeInputs[1]! t} ∈ 𝓝 q :=
    (isOpen_lt continuous_const (continuous_id.mul_const _)).inter
      (isOpen_lt (continuous_id.mul_const _) continuous_const) |>.mem_nhds (qInterior hq)
  filter_upwards [path.eventually uniq,qi] with t ut ht
  apply ut.mp
  have root := (branch_spec t (inside_holds ht) positive j).2
  simp [F,boundedSheet,pairProduct,root,l]

/-- After reflection and the change of variables z=εt, each root rᵢ of the initial polynomial
gives a factor z+εrᵢ. -/
noncomputable def scaledOld (e q z : ℝ) : ℝ := ∏ i : Fin 8, (z+e*phaseRoots q i)

noncomputable def farSheet {m : Nat} (p r : Fin m → ℝ) (e q z : ℝ) := scaledOld e q z*pairProduct p r z

theorem scaledIdentity {m : Nat} (p r : Fin m → ℝ) (e q z : ℝ) (he : e≠0) :
    e^8*boundedSheet p r e q (z/e)=farSheet p r e q z := by
  have old : e^8*phaseProduct (-(z/e)) q = scaledOld e q z := by
    norm_num [phaseProduct,scaledOld,phaseRoots,Fin.prod_univ_succ]
    field_simp [he] <;> ring
  unfold boundedSheet farSheet
  rw [← mul_assoc,old,show e*(z/e)=z by field_simp]

private theorem scaled_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e q z : E → ℝ} {b : E} (he : AnalyticAt ℝ e b) (hq : AnalyticAt ℝ q b) (hz : AnalyticAt ℝ z b) :
    AnalyticAt ℝ (fun x => scaledOld (e x) (q x) (z x)) b := by
  apply Finset.univ.analyticAt_fun_prod
  intro i _
  apply hz.add
  apply he.mul
  fin_cases i <;> first | exact hq | exact analyticAt_const

private noncomputable def farCofactor {m : Nat} (p r : Fin m → ℝ) (k : Fin m) (right : Bool)
    (e q z : ℝ) : ℝ :=
  let y := if right then r k else p k
  let mate := if right then p k else r k
  scaledOld e q z * (-1/y)*(1-z/mate) * ∏ j ∈ (Finset.univ.erase k), (1-z/p j)*(1-z/r j)

private theorem far_factor {m : Nat} (p r : Fin m → ℝ) (k : Fin m) (right : Bool)
    (hp : p k≠0) (hr : r k≠0) (e q z : ℝ) :
    farSheet p r e q z = (z-(if right then r k else p k))*farCofactor p r k right e q z := by
  unfold farSheet pairProduct farCofactor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> field_simp [hp,hr] <;> ring

private theorem cofactor_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Nat} (p r : Fin m → ℝ) (k : Fin m) (right : Bool)
    {e q z : E → ℝ} {b : E} (he : AnalyticAt ℝ e b) (hq : AnalyticAt ℝ q b) (hz : AnalyticAt ℝ z b) :
    AnalyticAt ℝ (fun x => farCofactor p r k right (e x) (q x) (z x)) b := by
  unfold farCofactor
  exact (((scaled_analytic he hq hz).mul analyticAt_const).mul (analyticAt_const.sub hz.div_const)).mul
    (Finset.analyticAt_fun_prod _ fun j _ =>
      (analyticAt_const.sub hz.div_const).mul (analyticAt_const.sub hz.div_const))

private theorem base_signs {m : Nat} (p r : Fin m → ℝ) (pos : ∀ j,0<p j)
    (pair : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j) (k : Fin m) (q : ℝ) :
    0<farCofactor p r k true 0 q (r k) ∧ farCofactor p r k false 0 q (p k)<0 := by
  have rp (j) := (pos j).trans (pair j)
  have rest (x : ℝ) (left : p k≤x) (right : x≤r k) :
      0 < ∏ j ∈ (Finset.univ.erase k), (1-x/p j)*(1-x/r j) := by
    apply Finset.prod_pos
    intro j mem
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase mem) with below|above
    · have h := (gap _ _ below).trans_le left
      exact mul_pos_of_neg_of_neg (sub_neg.mpr ((one_lt_div (pos _)).mpr ((pair j).trans h)))
        (sub_neg.mpr ((one_lt_div (rp _)).mpr h))
    · have h := right.trans_lt (gap _ _ above)
      exact mul_pos (sub_pos.mpr ((div_lt_one (pos _)).mpr h))
        (sub_pos.mpr ((div_lt_one (rp _)).mpr (h.trans (pair j))))
  have basePos (x : ℝ) (hx : 0<x) : 0<scaledOld 0 q x := by simp [scaledOld]; positivity
  constructor
  · change 0 < scaledOld 0 q (r k)*(-1/r k)*(1-r k/p k)*_
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (basePos _ (rp _)) (div_neg_of_neg_of_pos (by norm_num) (rp _)))
      (sub_neg.mpr ((one_lt_div (pos _)).mpr (pair _)))) (rest _ (pair _).le le_rfl)
  · change scaledOld 0 q (p k)*(-1/p k)*(1-p k/r k)*_ < 0
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (basePos _ (pos _))
      (div_neg_of_neg_of_pos (by norm_num) (pos _))) (sub_pos.mpr ((div_lt_one (rp _)).mpr (pair _)))) (rest _ le_rfl (pair _).le)

/-- Near each distant pair the positive sheet has two analytic branches.
For ε>0, the branch near p_k lies strictly to its left, and the branch
near r_k strictly to its right. -/
theorem distantRoots_elevation {m : Nat} (p r : Fin m → ℝ) (pos : ∀ j,0<p j)
    (pair : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j) (k : Fin m) (right : Bool) (q : ℝ) :
    let x := if right then r k else p k
    ∃ f : ℝ × ℝ → ℝ, f (0,q)=x ∧ AnalyticAt ℝ f (0,q) ∧
      (∀ᶠ v in 𝓝 q, f (0,v)=x) ∧
      ∀ᶠ b in 𝓝 ((0:ℝ),q), farSheet p r b.1 b.2 (f b)=b.1^8 ∧
        (0<b.1 → boundedSheet p r b.1 b.2 (f b/b.1)=1 ∧
          (if right then r k<f b else f b<p k)) := by
  let x := if right then r k else p k
  let base : (ℝ×ℝ)×ℝ := ((0,q),x)
  let F := fun z : (ℝ×ℝ)×ℝ => farSheet p r z.1.1 z.1.2 z.2-z.1.1^8
  let B := fun z : (ℝ×ℝ)×ℝ => farCofactor p r k right z.1.1 z.1.2 z.2
  have fact (b : ℝ×ℝ) (z : ℝ) : farSheet p r b.1 b.2 z = (z-x)*B (b,z) :=
    far_factor p r k right (pos k).ne' ((pos k).trans (pair k)).ne' _ _ _
  have e : AnalyticAt ℝ (fun z : (ℝ×ℝ)×ℝ => z.1.1) base := analyticAt_fst.comp analyticAt_fst
  have q' : AnalyticAt ℝ (fun z : (ℝ×ℝ)×ℝ => z.1.2) base := analyticAt_snd.comp analyticAt_fst
  have an : AnalyticAt ℝ F base := ((scaled_analytic e q' analyticAt_snd).mul (pair_analytic p r analyticAt_snd)).sub (e.pow 8)
  have bn : AnalyticAt ℝ B base := cofactor_analytic p r k right e q' analyticAt_snd
  have at0 : F base=0 := by
    have h := fact ((0:ℝ),q) x
    change farSheet p r 0 q x=(x-x)*B ((0,q),x) at h
    change farSheet p r 0 q x-0^8=0
    rw [h]; simp
  have both := base_signs p r pos pair gap k q
  have bne : B base≠0 := by cases right; exact both.2.ne; exact both.1.ne'
  have ba : AnalyticAt ℝ (fun z => B ((0,q),z)) x := bn.comp (f:=fun z => ((0,q),z)) (analyticAt_const.prod analyticAt_id)
  have slope : HasDerivAt (fun z => F ((0,q),z)) (B base) x := by
    have dr := ((hasDerivAt_id' x).sub_const x).mul ba.hasStrictDerivAt.hasDerivAt
    convert dr using 1
    · funext z; change farSheet p r 0 q z - 0^8 = _; rw [fact (0,q) z]; simp
    · simp [base]
  obtain ⟨f,v,fa,eq,unique⟩ := analytic_zero_unique_of_simple F (0,q) x an at0 (by rw [slope.deriv]; exact bne)
  have slice : ∀ᶠ u in 𝓝 q, f (0,u)=x := by
    have tp : Tendsto (fun u : ℝ => (((0:ℝ),u),x)) (𝓝 q) (𝓝 ((0,q),x)) :=
      (continuousAt_const.prodMk continuousAt_id |>.prodMk continuousAt_const).tendsto
    filter_upwards [tp.eventually unique] with t ht
    apply ht.mp
    change farSheet p r 0 t x-0^8=0
    rw [fact (0,t) x]; simp
  have comp : ContinuousAt (fun b : ℝ×ℝ => B (b,f b)) (0,q) := by
    have b' : AnalyticAt ℝ B ((0,q),f (0,q)) := by rw [v]; exact bn
    exact (b'.comp (f:=fun b => (b,f b)) (analyticAt_id.prod fa)).continuousAt
  have loc : ∀ᶠ b in 𝓝 ((0:ℝ),q), if right then 0<B (b,f b) else B (b,f b)<0 := by
    cases right
    · exact comp.eventually_lt continuousAt_const (by rw [v]; exact both.2)
    · exact continuousAt_const.eventually_lt comp (by rw [v]; exact both.1)
  refine ⟨f,v,fa,slice,?_⟩
  filter_upwards [eq,loc] with b hz sign
  have h : farSheet p r b.1 b.2 (f b)=b.1^8 := sub_eq_zero.mp hz
  refine ⟨h,?_⟩
  intro hp
  constructor
  · have ee := (scaledIdentity p r b.1 b.2 (f b) hp.ne').trans h
    exact (mul_left_cancel₀ (pow_ne_zero 8 hp.ne')) (ee.trans (mul_one _).symm)
  · rw [fact b (f b)] at h
    have pp : 0<(f b-x)*B (b,f b) := by rw [h]; positivity
    cases right <;> simp only [ite_true,ite_false,Bool.false_eq_true] at sign ⊢
    · exact sub_neg.mp ((mul_pos_iff.mp pp).resolve_left (fun j => (not_lt_of_ge sign.le) j.2)).1
    · exact sub_pos.mp ((mul_pos_iff.mp pp).resolve_right (fun j => (not_lt_of_ge sign.le) j.2)).1

#print axioms boundedRoots_elevation
#print axioms distantRoots_elevation

end KrylovAnalysis.Mixed
