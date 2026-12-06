module
public import Krylov.MixedPhysicalFamily
public import Krylov.MixedHopfAllDegrees
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Filter
open scoped Topology

structure Selected {m : ℕ} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m)
    (A : ℝ×ℝ → ℝ) (e q : ℝ) : Prop where
  positive : 0<e
  physical : ∀ᶠ t in 𝓝 q, PhysicalSlice p r B L Z A e t
  amplitudes : ∀ j : Fin 2, ContinuousAt (fun t => normalized (amplitude j.val) p r B Z ((e,t),A (e,t))) q
  periodic :
    ∀ K : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, AnalyticAt ℝ K (0,0) →
    ∀ (U : Set ℝ) (V : Set (Fin 6 → ℝ)), U∈𝓝 0 → V∈𝓝 0 →
    ∃ δ∈U, ∃ T>0, ∃ y : ℝ → Fin 6 → ℝ, Function.Periodic y T ∧
      (∀ t,y t∈V ∧ HasDerivAt y (secondOrder (ColumnData.force (columns p r B Z ((e,q+δ),A (e,q+δ))))
        (fun z => K (δ,z)) (y t)) t) ∧ y 0 0≠y (T/2) 0

theorem select_positive {m : ℕ} (p r : Fin m → ℝ) (pp : ∀ j,0<p j)
    (pr : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j) :
    ∃ (B : BoundedNodes) (L Z : ScaledNodes m) (A : ℝ×ℝ → ℝ) (e q : ℝ), Selected p r B L Z A e q := by
  obtain ⟨a,q,B,Z,A,Q,ha,hq,aa,av,qa,qv,hb,hz,reg,geo,cross⟩ := elevatedCrossing p r pp pr gap
  have ba := fun s i => (hb s i).1
  have bv := fun s i => (hb s i).2
  have za := fun j => (hz j).1
  have zv := fun j => (hz j).2
  have np := fun j => (pp j).ne'
  have nr := fun j => ((pp j).trans (pr j)).ne'
  obtain ⟨L,_,physical⟩ := physicalFamily_of_crossing p r pp pr gap B Z A Q q a hq ha ba bv za zv
    aa av qa.continuousAt qv reg geo
  have periodic := periodic_at_crossings p r B Z A Q q a hq ha aa av qa qv ba bv za zv np nr reg
    (cross.mono (fun _ h => ⟨h.2.1,h.2.2.1⟩))
  have eqcont : Tendsto (fun e : ℝ => (e,Q e)) (𝓝 0) (𝓝 ((0:ℝ),q)) := by
    rw [←qv]; exact (continuousAt_id.prodMk qa.continuousAt).tendsto
  have lift : Tendsto (fun v : ℝ×ℝ => (v,A v)) (𝓝 (0,q)) (𝓝 ((0,q),a)) := by
    rw [←av]; exact (continuousAt_id.prodMk aa.continuousAt).tendsto
  have cols := regularColumnsNear p r B Z q a hq ha ba bv za zv np nr
  have combo := (physical.and periodic).and (eqcont.eventually (lift.eventually cols))
  obtain ⟨d,dp,ball⟩ := Metric.mem_nhds_iff.mp combo
  let e := d/2
  have ep : 0<e := half_pos dp
  have inside : e∈Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ep]
    exact half_lt_self dp
  obtain ⟨⟨phy,per⟩,co⟩ := ball inside
  have slice := phy ep
  have ba' := slice.self_of_nhds.analyticA
  let S := fun t : ℝ => ((e,t),A (e,t))
  have ac : ContinuousAt S (Q e) := (continuousAt_const.prodMk continuousAt_id).prodMk ba'.continuousAt
  exact ⟨B,L,Z,A,e,Q e,ep,slice,fun j => ((co j).2.2.1.continuousAt.comp (f:=S) ac),per⟩

end KrylovAnalysis.Mixed.Elevation
