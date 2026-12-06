module

public import RestartedCG.GenericWeightedReturnFromOrdersStatement
public import RestartedCG.GenericWeightedReturn
public import RestartedCG.AnalyticScaleDivision

@[expose] public section


namespace RestartedCG

open Filter ProofProject
open scoped Topology

theorem genericWeightedReturnFromOrders : genericWeightedReturnFromOrdersStatement := by
  intro m q₀ z₀ raw g
  dsimp only
  intro hRaw hG hOrders
  let E := ℝ × GenericWeightedState m
  let base : GenericWeightedPoint m := ((q₀, z₀), 0)
  let defect := fun x ↦ raw x - genericWeightedRawLeading m g x
  have hLead : AnalyticAt ℝ (genericWeightedRawLeading m g) base := by
    have hy : AnalyticAt ℝ (Prod.fst : GenericWeightedPoint m → E) base := analyticAt_fst
    have hG' : AnalyticAt ℝ g base.1 := hG
    have hv : AnalyticAt ℝ (g ∘ Prod.fst) base := hG'.comp hy
    have hz : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ x.1.2) base := analyticAt_snd.comp hy
    have ht : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ x.2) base := analyticAt_snd
    have ha : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ x.1.2.1) base := analyticAt_fst.comp hz
    have hga : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ (g x.1).1) base := analyticAt_fst.comp hv
    have hcore : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ x.1.2.2.1) base :=
      analyticAt_fst.comp (analyticAt_snd.comp hz)
    have hgcore : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ (g x.1).2.1) base :=
      analyticAt_fst.comp (analyticAt_snd.comp hv)
    have he : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ x.1.2.2.2) base :=
      analyticAt_snd.comp (analyticAt_snd.comp hz)
    have hge : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ (g x.1).2.2) base :=
      analyticAt_snd.comp (analyticAt_snd.comp hv)
    exact (ha.add (ht.mul hga)).prod
      (((ht.smul hcore).add ((ht.pow 2).smul hgcore)).prod
        (((ht.pow 2).smul he).add ((ht.pow 3).smul hge)))
  have hDef : AnalyticAt ℝ defect base := hRaw.sub hLead
  have hA : AnalyticAt ℝ (fun x ↦ (defect x).1) base := analyticAt_fst.comp hDef
  have hCore : AnalyticAt ℝ (fun x ↦ (defect x).2.1) base := analyticAt_fst.comp (analyticAt_snd.comp hDef)
  have hE : AnalyticAt ℝ (fun x ↦ (defect x).2.2) base := analyticAt_snd.comp (analyticAt_snd.comp hDef)
  obtain ⟨rA, hrA, heqA⟩ := analyticScaleDivision E 2 (fun x ↦ (defect x).1) (q₀, z₀) hA
    (hOrders.mono fun _ h ↦ h.1)
  have hcorej (j : Fin m) : AnalyticAt ℝ (fun x ↦ (defect x).2.1 j) base :=
    (analyticAt_pi_iff.mp hCore) j
  have heh (h : Fin 2) : AnalyticAt ℝ (fun x ↦ (defect x).2.2 h) base :=
    (analyticAt_pi_iff.mp hE) h
  choose rCore hrCore heqCore using fun j : Fin m ↦
    analyticScaleDivision E 3 (fun x ↦ (defect x).2.1 j) (q₀, z₀) (hcorej j)
      (hOrders.mono fun _ h ↦ h.2.1 j)
  choose rExt hrExt heqExt using fun h : Fin 2 ↦
    analyticScaleDivision E 4 (fun x ↦ (defect x).2.2 h) (q₀, z₀) (heh h)
      (hOrders.mono fun _ hy ↦ hy.2.2 h)
  let r : GenericWeightedPoint m → GenericWeightedState m := fun x ↦
    (rA x, fun j ↦ rCore j x, fun h ↦ rExt h x)
  have hr : AnalyticAt ℝ r base := hrA.prod ((AnalyticAt.pi hrCore).prod (AnalyticAt.pi hrExt))
  apply genericWeightedReturnCommonDomain m q₀ z₀ raw r g hr hG
  filter_upwards [heqA, Filter.eventually_all.mpr heqCore, Filter.eventually_all.mpr heqExt] with x ha hc he
  have hBl : defect x = ((x.2 ^ 2) * rA x, x.2 ^ 3 • (fun j ↦ rCore j x), x.2 ^ 4 • (fun h ↦ rExt h x)) := by
    refine Prod.ext ha (Prod.ext ?_ ?_)
    · funext j
      exact hc j
    · funext h
      exact he h
  have heq := sub_eq_iff_eq_add.mp hBl
  simpa only [genericWeightedRawLeading, r, Prod.add_def, add_comm, add_left_comm, add_assoc] using heq

end RestartedCG

#print axioms RestartedCG.genericWeightedReturnFromOrders
