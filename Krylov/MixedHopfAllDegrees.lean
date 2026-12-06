module
public import Krylov.MixedHopfElevatedOrbit

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic ProofProject Filter Set
open scoped Topology

/-- The crossing parameter can be frozen after choosing the neighborhoods
of the moving spectrum and of its normalized core phase. -/
theorem periodic_at_crossings {m : ℕ} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (A : ℝ×ℝ → ℝ) (Q : ℝ → ℝ) (q a : ℝ) (hq : qOK q) (ha : aOK a)
    (aa : AnalyticAt ℝ A (0,q)) (av : A (0,q)=a)
    (qa : AnalyticAt ℝ Q 0) (qv : Q 0=q)
    (ba : ∀ s i, AnalyticAt ℝ (B s i) (0,q)) (bv : ∀ s i,B s i (0,q)= -branch s i q)
    (za : ∀ j,AnalyticAt ℝ (Z j) (0,q)) (zv : ∀ j,Z j (0,q)=r j)
    (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0)
    (equil : ∀ᶠ v in 𝓝 ((0:ℝ),q), normalized equilibrium p r B Z (v,A v)=0 ∧ RegularCrossing p r B Z v (A v))
    (crossings : ∀ᶠ e in 𝓝 (0:ℝ),
      normalized crossing p r B Z ((e,Q e),A (e,Q e))=0 ∧
      deriv (fun t => normalized crossing p r B Z ((e,t),A (e,t))) (Q e)<0) :
    ∀ᶠ e in 𝓝 (0:ℝ),
      let W := fun δ : ℝ => ((e,Q e+δ),A (e,Q e+δ))
      ∀ K : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, AnalyticAt ℝ K (0,0) →
      ∀ (U : Set ℝ) (V : Set (Fin 6 → ℝ)), U∈𝓝 0 → V∈𝓝 0 →
      ∃ δ∈U, ∃ T>0, ∃ y : ℝ → Fin 6 → ℝ, Function.Periodic y T ∧
        (∀ t, y t∈V ∧ HasDerivAt y (secondOrder (ColumnData.force (columns p r B Z (W δ)))
          (fun z => K (δ,z)) (y t)) t) ∧ y 0 0≠y (T/2) 0 := by
  let w := fun v : ℝ×ℝ => (v,A v)
  have wcont : Tendsto w (𝓝 (0,q)) (𝓝 ((0,q),a)) := by
    rw [←av]; exact (continuousAt_id.prodMk aa.continuousAt).tendsto
  have cc := regularColumnsNear p r B Z q a hq ha ba bv za zv np nr
  have nodeA (j : Fin 2) : AnalyticAt ℝ
      (fun t : (ℝ×ℝ)×ℝ => (h j.val).eval (parameters B t.1 t.2)) ((0,q),a) := by
    fin_cases j
    · exact analyticParameters B q a ba 12
    · exact analyticParameters B q a ba 15
  have allnodes : ∀ᶠ w' in 𝓝 (((0:ℝ),q),a),∀ j : Fin 2, AnalyticAt ℝ
      (fun t : (ℝ×ℝ)×ℝ => (h j.val).eval (parameters B t.1 t.2)) w' :=
    Filter.eventually_all.mpr fun j => (nodeA j).eventually_analyticAt
  have agg := equil.and ((wcont.eventually cc).and (wcont.eventually allnodes))
  have mov : Tendsto (fun e : ℝ => (e,Q e)) (𝓝 0) (𝓝 (0,q)) := by
    rw [←qv]; exact (continuousAt_id.prodMk qa.continuousAt).tendsto
  filter_upwards [mov.eventually agg.eventually_nhds,mov.eventually aa.eventually_analyticAt,crossings] with e ge ae ce
  dsimp only
  let v := fun t : ℝ => (e,Q e+t)
  let W := fun t : ℝ => (v t,A (v t))
  have atv : AnalyticAt ℝ v 0 := analyticAt_const.prod (analyticAt_const.add analyticAt_id)
  have tv : Tendsto v (𝓝 0) (𝓝 (e,Q e)) := by simpa [v] using atv.continuousAt.tendsto
  have ae' : AnalyticAt ℝ A (v 0) := by simpa [v] using ae
  have wa : AnalyticAt ℝ W 0 := atv.prod (ae'.comp (f:=v) atv)
  have gd : ∀ᶠ t in 𝓝 (0:ℝ), RegularCrossing p r B Z (W t).1 (W t).2 ∧
      normalized equilibrium p r B Z (W t)=0 ∧ ColumnGerm p r B Z (W t) ∧
      ∀ j : Fin 2, AnalyticAt ℝ (fun w : (ℝ×ℝ)×ℝ => (h j.val).eval (parameters B w.1 w.2)) (W t) := by
    filter_upwards [tv.eventually ge] with t h
    exact ⟨h.1.2,h.1.1,h.2.1,h.2.2⟩
  have zc : normalized crossing p r B Z (W 0)=0 := by simpa [W,v] using ce.1
  let H := fun t => normalized crossing p r B Z ((e,t),A (e,t))
  have dh : DifferentiableAt ℝ H (Q e) := differentiableAt_of_deriv_ne_zero ce.2.ne
  have dx : HasDerivAt (fun t : ℝ => Q e+t) 1 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_add (Q e)
  have dh' : HasDerivAt H (deriv H (Q e)) (Q e+0) := by simpa using dh.hasDerivAt
  have speed : deriv (fun t => normalized crossing p r B Z (W t)) 0≠0 := by
    simpa [W,v,H,Function.comp_def] using ((dh'.comp 0 dx).deriv.trans (mul_one _)) ▸ ce.2.ne
  exact periodic_along p r B Z W wa gd zc speed
end KrylovAnalysis.Mixed.Elevation
