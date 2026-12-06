module
public import Krylov.SignedEulerRegularity

@[expose] public section
noncomputable section
open Filter Polynomial ProofProject RestartedCG
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler
variable {s : ℕ} (hs : 4 ≤ s) (Δ : ℝ → ℝ[X]) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
  (P Q : ℝ × ℝ → ℝ[X]) (F : RawRestartInput s → GenericWeightedState s)

/-- The quadratic correction to the physical second-order equation at
fixed q, with orientation σ in the first component. -/
def correction (σ : ℝ) (v : ℝ × ℝ) (i : Fin 3) : ℝ :=
  let q := v.1
  let a := v.2
  let K := kappa Δ c q
  let U := beta hs F q a
  if i.val=0 then σ*(deriv K a+U)/K a
  else let h : Fin 2 := ⟨i.val-1,by omega⟩
       let ed := deriv (ell Δ η c q h) a
       (K a*ed + ell Δ η c q h a*U + tangent hs (Δ q) (c q) (η q h) (pure hs F q a))/(K a)^2

theorem correctionAnalytic (σ : ℝ) (v₀ : ℝ × ℝ)
    (hg : ∀ B : Fin s → ℝ, ∀ e : Fin 2 → ℝ,
      AnalyticAt ℝ (sourceWeightedRestartField s hs Δ η c P Q F) (v₀.1,v₀.2,B,e))
    (hne : kappa Δ c v₀.1 v₀.2 ≠ 0) :
    AnalyticAt ℝ (correction hs Δ η c F σ) v₀ := by
  obtain ⟨k,el,pu,_,da⟩ := coefficientAnalytic hs Δ η c P Q F v₀ hg
  have be : AnalyticAt ℝ (fun v : ℝ × ℝ => beta hs F v.1 v.2) v₀ :=
    analyticAt_pi_iff.mp pu _
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i.val=0
  · simpa only [correction,hi,↓reduceIte,Pi.div_def,Pi.mul_def,Pi.add_def,Pi.pow_def] using
      (analyticAt_const.mul ((analytic_partial_right k).add be)).div k hne
  · let h : Fin 2 := ⟨i.val-1,by omega⟩
    have d := da h _ pu
    simpa only [correction,if_neg hi,Pi.div_def,Pi.mul_def,Pi.add_def,Pi.pow_def] using
      (((k.mul (analytic_partial_right (el h))).add ((el h).mul be)).add d).div (k.pow 2) (pow_ne_zero _ hne)

theorem correction_eq (q a σ : ℝ) (hσ : σ^2=1) (hn : kappa Δ c q a≠0) :
    (kappa Δ c q a)^2*(σ*correction hs Δ η c F σ (q,a) 0)=
      kappa Δ c q a*(deriv (kappa Δ c q) a+beta hs F q a) ∧
    ∀ h : Fin 2, (kappa Δ c q a)^2*correction hs Δ η c F σ (q,a) h.succ =
      kappa Δ c q a*deriv (ell Δ η c q h) a + ell Δ η c q h a*beta hs F q a+
        tangent hs (Δ q) (c q) (η q h) (pure hs F q a) := by
  constructor
  · simp only [correction,Fin.val_zero,if_true]
    field_simp [hn]; linear_combination (deriv (kappa Δ c q) a+beta hs F q a)*hσ
  · intro h
    simp [correction,Fin.succ]; field_simp [hn]

end ForsytheKrylov.SignedEuler