module

public import RestartedCG.WeightedJetsFromActualReturnStatement
public import RestartedCG.GenericWeightedInsertionExpansion
public import RestartedCG.AnalyticInsertionJet

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

theorem weightedJetsFromActualReturn : WeightedJetsFromActualReturn := by
  intro s q₀ z₀ F pure M base scale hF hPure hM hPureEq hMEq hNeutral
  let y₀ := (q₀,z₀)
  let face (y : ℝ × GenericWeightedState s) : GenericWeightedPoint s := (y,0)
  have hFace : AnalyticAt ℝ face y₀ := analyticAt_id.prod analyticAt_const
  have hScale : AnalyticAt ℝ scale base := analyticAt_id.prod (analyticAt_snd.pow 2)
  have hScale₀ : scale base = (base,0) := by simp [scale,base]
  have hFj (j : Fin s) :
      AnalyticAt ℝ (fun x ↦ (F x).2.1 j) (base,0) :=
    (analyticAt_pi_iff.mp (analyticAt_fst.comp (analyticAt_snd.comp hF))) j
  have hMh (h : Fin 2) : AnalyticAt ℝ (fun x ↦ M (scale x) h) base := by
    exact (analyticAt_pi_iff.mp (hM.comp_of_eq hScale hScale₀)) h
  have hJ (j : Fin s) := analyticInsertionJet (GenericWeightedPoint s) (fun x ↦ (F x).2.1 j) base (hFj j)
  choose J hJan _ hJderiv using hJ
  have hT (h : Fin 2) := analyticInsertionJet (ℝ × GenericWeightedState s) (fun x ↦ M (scale x) h) y₀ (hMh h)
  choose T hTan _ hTderiv using hT
  let g (y : ℝ × GenericWeightedState s) : GenericWeightedState s :=
    ((pure (face y)).1, (fun j ↦ (pure (face y)).2 j + J j (face y,0)),
      fun h ↦ y.2.2.2 h * T h (face y))
  have hPface := hPure.comp_of_eq hFace rfl
  have hJface : AnalyticAt ℝ (fun y ↦ (face y,(0 : ℝ))) y₀ := hFace.prod analyticAt_const
  have hState : AnalyticAt ℝ (fun y : ℝ × GenericWeightedState s ↦ y.2.2.2) y₀ :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hg : AnalyticAt ℝ g y₀ :=
    (analyticAt_fst.comp hPface).prod
      ((analyticAt_pi_iff.mpr fun j ↦ ((analyticAt_pi_iff.mp (analyticAt_snd.comp hPface)) j).add
        ((hJan j).comp_of_eq hJface rfl)).prod
        (analyticAt_pi_iff.mpr fun h ↦ ((analyticAt_pi_iff.mp hState) h).mul ((hTan h).comp_of_eq hFace rfl)))
  have hJpull (j : Fin s) := hFace.continuousAt.eventually (hJderiv j)
  have hAllJ := Filter.eventually_all.mpr hJpull
  have hAllT := Filter.eventually_all.mpr hTderiv
  have hGjets : ∀ᶠ y in 𝓝 y₀,
        (g y).1 = (pure (y,0)).1 ∧
        (∀ j, HasDerivAt (fun r ↦ (F ((y,0),r)).2.1 j) ((g y).2.1 j-(pure (y,0)).2 j) 0) ∧
        (∀ h, ∃ md : ℝ, HasDerivAt (fun t ↦ M (scale (y,t)) h) md 0 ∧
          (g y).2.2 h = y.2.2.2 h*md) := by
    filter_upwards [hAllJ,hAllT] with y hyJ hyT
    refine ⟨rfl, ?_, fun h ↦ ⟨T h (y,0),hyT h,rfl⟩⟩
    intro j
    change HasDerivAt _ ((pure (y,0)).2 j + J j ((y,0),0) - (pure (y,0)).2 j) 0
    simpa only [add_sub_cancel_left] using hyJ j
  refine ⟨g,hg,hGjets,?_⟩
  apply genericWeightedInsertionExpansion s q₀ z₀ F pure M g hF hPure hM hg hPureEq hMEq
  filter_upwards [hGjets,hNeutral] with y hy hn
  refine ⟨hy.1,hy.2.1,?_⟩
  intro h
  obtain ⟨md,hh,he⟩ := hy.2.2 h
  exact ⟨hn h, md, hh, he.symm⟩

end RestartedCG
