module

public import Krylov.MixedZero
public import Krylov.MixedTransverseContract
public import ProofProject.AnalyticImplicitFunction
import all Init.Data.Array.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic MixedContract Filter
open scoped Topology

theorem expression_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Expr) (ins : E → Nat → ℝ) (z : E) (hi : ∀ i, AnalyticAt ℝ (fun y => ins y i) z)
    (hr : e.regular (ins z)) : AnalyticAt ℝ (fun y => e.eval (ins y)) z := by
  induction e with
  | input i => exact hi i
  | const => exact analyticAt_const
  | neg x ix => exact (ix hr).neg
  | add x y ix iy => exact (ix hr.1).add (iy hr.2)
  | mul x y ix iy => exact (ix hr.1).mul (iy hr.2)
  | inv x ix => exact (ix hr.1).inv hr.2

theorem parameter_analytic (av qv : ℝ) (qwide : Inside wholeInputs[1]! qv) (j : Nat) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => coords z.2 z.1 j) (qv,av) := by
  by_cases h0 : j=0
  · subst j; simpa [coords,source] using (analyticAt_snd : AnalyticAt ℝ Prod.snd (qv,av))
  by_cases h1 : j=1
  · subst j; simpa [coords,source] using (analyticAt_fst : AnalyticAt ℝ Prod.fst (qv,av))
  by_cases h10 : j<10
  · let i : Fin 8 := ⟨j-2,by omega⟩
    simpa [coords,source,h0,h1,h10,i,Function.comp_def] using
      (branch_analytic_and_deriv _ qwide true i).1.comp (analyticAt_fst : AnalyticAt ℝ Prod.fst (qv,av))
  by_cases h18 : j<18
  · let i : Fin 8 := ⟨j-10,by omega⟩
    simpa [coords,source,h0,h1,h10,h18,i,Function.comp_def] using
      (branch_analytic_and_deriv _ qwide false i).1.comp (analyticAt_fst : AnalyticAt ℝ Prod.fst (qv,av))
  · simpa [coords,source,h0,h1,h10,h18] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => (0:ℝ)) (qv,av))

theorem aNonzero (av qv : ℝ) (ha : aOK av) (hq : qOK qv) :
    (force.tangent aSlope).eval (coords av qv) ≠ 0 := by
  have hm : checkFormula certRow (force.tangent aSlope) 1676 = true := by decide +kernel
  rw [matches_sound _ _ _ hm]
  have hs : (certRow 1676).whole.hi < 0 ∨ 0 < (certRow 1676).whole.lo := by decide +kernel
  intro hz
  have en := wholeEncloses _ (contained ha hq) 1676 (by decide)
  rw [Holds,hz,zero_mul] at en
  rcases hs with hn | hp
  · exact (lt_irrefl (0:ℝ)) (en.2.trans_lt (by exact_mod_cast hn))
  · exact (lt_irrefl (0:ℝ)) ((by exact_mod_cast hp : 0 < ((certRow 1676).whole.lo:ℝ)).trans_le en.1)

private theorem path_derivative (F : ℝ × ℝ → ℝ) (q a da dq : ℝ)
    (an : AnalyticAt ℝ F (q,a)) (hq : HasDerivAt (fun t => F (t,a)) dq q)
    (ha : HasDerivAt (fun t => F (q,t)) da a)
    (g : ℝ → ℝ) (d : ℝ) (hg : HasDerivAt g d q) (hv : g q = a) :
    HasDerivAt (fun t => F (t,g t)) (dq+da*d) q := by
  let L := fderiv ℝ F (q,a)
  have hf : HasFDerivAt F L (q,a) := an.hasStrictFDerivAt.hasFDerivAt
  have h₁ := hf.comp_hasDerivAt q ((hasDerivAt_id' q).prodMk (hasDerivAt_const q a))
  have h₂ := hf.comp_hasDerivAt a ((hasDerivAt_const a q).prodMk (hasDerivAt_id' a))
  have l₁ : L (1,0) = dq := h₁.unique hq
  have l₂ : L (0,1) = da := h₂.unique ha
  have hL : L (1,d) = dq+da*d := by
    rw [show ((1,d):ℝ × ℝ) = (1,0) + d • (0,1) by ext <;> simp]
    rw [map_add,map_smul,l₁,l₂,smul_eq_mul,mul_comm d da]
  have hf' : HasFDerivAt F L (q,g q) := by simpa [hv] using hf
  simpa only [hL,Function.comp_def] using hf'.comp_hasDerivAt q ((hasDerivAt_id' q).prodMk hg)

/-- A parametrization of the equilibrium branch in the canonical, ordered
root coordinates. The variable q is the physical parameter. -/
theorem canonicalTransverse :
    ∃ (a q : ℝ) (g : ℝ → ℝ) (d : ℝ), aOK a ∧ qOK q ∧ g q = a ∧ AnalyticAt ℝ g q ∧
      (∀ᶠ t in 𝓝 q, force.eval (coords (g t) t) = 0) ∧ hopf.eval (coords a q) = 0 ∧
      HasDerivAt (fun t => hopf.eval (coords (g t) t)) d q ∧ -5 < d ∧ d < -3 := by
  obtain ⟨z,⟨⟨ha,hq⟩,fzero,hzero⟩,_⟩ := uniqueZero
  let q := z.2
  let a := z.1
  let ins := coords a q
  let F := fun x : ℝ × ℝ => force.eval (coords x.2 x.1)
  let H := fun x : ℝ × ℝ => hopf.eval (coords x.2 x.1)
  have hi := contained ha hq
  have qw := qInterior hq
  have rf := match_regular _ hi _ _ (by decide) forceMatch
  have rh := match_regular _ hi _ _ (by decide) hopfMatch
  have anF : AnalyticAt ℝ F (q,a) := expression_analytic _ _ _ (parameter_analytic a q qw) rf
  have anH : AnalyticAt ℝ H (q,a) := expression_analytic _ _ _ (parameter_analytic a q qw) rh
  let fa := (force.tangent aSlope).eval ins
  let fq := (force.tangent qSlope).eval ins
  let ha' := (hopf.tangent aSlope).eval ins
  let hq' := (hopf.tangent qSlope).eval ins
  have fA : HasDerivAt (fun t => F (q,t)) fa a :=
    Expr.hasDerivAt _ (fun t => coords t q) a _ (coords_a a q) rf
  have fQ : HasDerivAt (fun t => F (t,a)) fq q :=
    Expr.hasDerivAt _ (fun t => coords a t) q _ (coords_q a q hq) rf
  have hA : HasDerivAt (fun t => H (q,t)) ha' a :=
    Expr.hasDerivAt _ (fun t => coords t q) a _ (coords_a a q) rh
  have hQ : HasDerivAt (fun t => H (t,a)) hq' q :=
    Expr.hasDerivAt _ (fun t => coords a t) q _ (coords_q a q hq) rh
  have fa0 : fa ≠ 0 := aNonzero a q ha hq
  have invert : (fderiv ℝ F (q,a) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply ProofProject.realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
    rw [ProofProject.AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice anF, fA.deriv]
    exact fa0
  let g : ℝ → ℝ := anF.hasStrictFDerivAt.implicitFunctionOfProdDomain invert
  have ga : AnalyticAt ℝ g q := ProofProject.AnalyticAt.implicitFunctionOfProdDomain anF invert
  have gv : g q = a := eq_of_tendsto_nhds (anF.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain invert)
  have gf : ∀ᶠ t in 𝓝 q, F (t,g t) = 0 := by
    filter_upwards [anF.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain invert] with t ht
    exact ht.trans fzero
  have gd := ga.hasStrictDerivAt.hasDerivAt
  have chainF := path_derivative F q a fa fq anF fQ fA g (deriv g q) gd gv
  have chainH := path_derivative H q a ha' hq' anH hQ hA g (deriv g q) gd gv
  have zD : HasDerivAt (fun t => F (t,g t)) 0 q := (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq gf
  have linear : fq+fa*deriv g q = 0 := chainF.unique zD
  have derivG : deriv g q = -fq/fa := (eq_div_iff fa0).2 (by linarith [mul_comm fa (deriv g q)])
  have same : hq'+ha' * deriv g q = branchSlope.eval ins := by
    change hq'+ha' * deriv g q = hq' - ha'*fq/fa
    rw [derivG]
    ring
  have bounds := branchSlope_bound _ hi
  exact ⟨a,q,g,_,ha,hq,gv,ga,gf,hzero,chainH,by rw [same]; exact bounds.1,
    by rw [same]; exact bounds.2⟩

theorem transverseBranch : MixedContract.TransverseBranch := by
  obtain ⟨a,q,g,d,ha,hq,gv,ga,gf,hzero,chainH,bounds⟩ := canonicalTransverse
  have qw := qInterior hq
  let u := fun q j => branch true j q
  let v := fun q j => branch false j q
  refine ⟨a,q,ha,hq,g,u,v,_,gv,ga,fun i => ⟨(branch_analytic_and_deriv _ qw true i).1,
    (branch_analytic_and_deriv _ qw false i).1⟩,?_,hzero,chainH,?_,?_⟩
  · have qneigh : {t | Inside wholeInputs[1]! t} ∈ 𝓝 q := by
      exact (isOpen_lt continuous_const (continuous_id.mul_const _)).inter
        (isOpen_lt (continuous_id.mul_const _) continuous_const) |>.mem_nhds qw
    filter_upwards [qneigh,gf] with t ht hf
    have wt := inside_holds ht
    have increasing (pos : Bool) : StrictMono (fun i => branch pos i t) := by
      intro i j hij
      have gap : ((boxAt wholeInputs pos i).hi:ℝ) < (boxAt wholeInputs pos j).lo := by
        exact_mod_cast wholeOrdered pos i j hij
      exact lt_of_mul_lt_mul_right ((branch_spec t wt pos i).1.2.trans_lt
        (gap.trans_le (branch_spec t wt pos j).1.1)) (by norm_num [scale])
    exact ⟨increasing true,increasing false,fun i => (branch_spec t wt true i).2,
      fun i => (branch_spec t wt false i).2,hf⟩
  · exact bounds.1
  · exact bounds.2

#print axioms transverseBranch

end KrylovAnalysis.Mixed
