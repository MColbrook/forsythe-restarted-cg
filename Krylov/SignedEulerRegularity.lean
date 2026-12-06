module
public import Krylov.SignedEulerField
public import RestartedCG.SourceWeightedFieldAnalytic

/-! Coefficients of the lifted differential equation and their parameter
regularity, obtained by evaluating the same analytic first-order field
on the coordinate axes. -/
@[expose] public section
noncomputable section
open Filter Polynomial ProofProject RestartedCG
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler
variable {s : ℕ} (hs : 4 ≤ s) (Δ : ℝ → ℝ[X]) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
  (P Q : ℝ × ℝ → ℝ[X]) (F : RawRestartInput s → GenericWeightedState s)

theorem coefficientAnalytic (v₀ : ℝ × ℝ)
    (hg : ∀ B : Fin s → ℝ, ∀ e : Fin 2 → ℝ,
      AnalyticAt ℝ (sourceWeightedRestartField s hs Δ η c P Q F) (v₀.1,v₀.2,B,e)) :
    AnalyticAt ℝ (fun v : ℝ × ℝ => kappa Δ c v.1 v.2) v₀ ∧
    (∀ h, AnalyticAt ℝ (fun v : ℝ × ℝ => ell Δ η c v.1 h v.2) v₀) ∧
    AnalyticAt ℝ (fun v : ℝ × ℝ => pure hs F v.1 v.2) v₀ ∧
    (∀ g,AnalyticAt ℝ (fun v : ℝ × ℝ => column η P Q F v.1 g v.2) v₀) ∧
    (∀ h (b : ℝ × ℝ → Fin s → ℝ), AnalyticAt ℝ b v₀ →
      AnalyticAt ℝ (fun v : ℝ × ℝ => tangent hs (Δ v.1) (c v.1) (η v.1 h) (b v)) v₀) := by
  let G := sourceWeightedRestartField s hs Δ η c P Q F
  have ev (B : ℝ × ℝ → Fin s → ℝ) (b : AnalyticAt ℝ B v₀) (e : Fin 2 → ℝ) :
      AnalyticAt ℝ (fun v : ℝ × ℝ => G (v.1,v.2,B v,e)) v₀ :=
    (hg (B v₀) e).comp_of_eq (analyticAt_fst.prod (analyticAt_snd.prod (b.prod analyticAt_const))) rfl
  let unit : Fin s → ℝ := pack 1 0
  have a := ev (fun _ => unit) analyticAt_const 0
  have b := ev (fun _ => unit) analyticAt_const 1
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [Function.comp_def,G,sourceWeightedRestartField,unit,pack,kappa] using analyticAt_fst.comp a
  · intro h
    have val := analyticAt_pi_iff.mp (analyticAt_snd.comp (analyticAt_snd.comp b)) h
    simpa [G,sourceWeightedRestartField,unit,pack,ell,weightedLogTangential,twoRestartLowerVariationPolynomial] using val
  · apply analyticAt_pi_iff.mpr; intro j
    have val := analyticAt_pi_iff.mp (analyticAt_fst.comp (analyticAt_snd.comp a)) j
    simpa [G,sourceWeightedRestartField,unit,pack,pure] using val
  · intro g
    let e (h : Fin 2) : ℝ := if h=g then 1 else 0
    have ax := ev (fun _ => 0) analyticAt_const e
    apply analyticAt_pi_iff.mpr; intro j
    have val := analyticAt_pi_iff.mp (analyticAt_fst.comp (analyticAt_snd.comp ax)) j
    simpa [G,sourceWeightedRestartField,column,slope,e,ite_mul] using val
  · intro h B hb
    have ap : AnalyticAt ℝ (fun v => pack 0 (B v)) v₀ := by
      apply analyticAt_pi_iff.mpr; intro j; by_cases hj : j.val=0
      · simpa only [pack,hj,if_pos] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => (0:ℝ)) v₀)
      · simpa only [pack,if_neg hj] using analyticAt_pi_iff.mp hb j
    have ax := ev (fun v => pack 0 (B v)) ap 1
    have val := analyticAt_pi_iff.mp (analyticAt_snd.comp (analyticAt_snd.comp ax)) h
    simpa [G,sourceWeightedRestartField,←tangent_apply,tangent_pack,pack] using val

theorem analytic_partial_right {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun v : ℝ × ℝ => deriv (fun a => f (v.1,a)) v.2) z := by
  have der : AnalyticAt ℝ (fun v => (fderiv ℝ f v) (0,1)) z :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt _).comp h.fderiv
  apply der.congr
  filter_upwards [h.eventually_analyticAt] with v hv
  have ins : HasDerivAt (fun a : ℝ => (v.1,a)) (0,1) v.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact (hv.differentiableAt.hasFDerivAt.comp_hasDerivAt v.2 ins).deriv.symm

end ForsytheKrylov.SignedEuler