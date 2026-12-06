module

public import RestartedCG.SourceWeightedFieldAnalyticStatement
public import RestartedCG.SourceWeightedExpansion

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

theorem sourceWeightedFieldAnalytic : SourceWeightedFieldAnalytic := by
  intro s hs Δ η c P Q F M y₀ hLocal
  let Y := ℝ × GenericWeightedState s
  let E := GenericWeightedPoint s
  let g := sourceWeightedRestartField s hs Δ η c P Q F
  let raw := F ∘ rawWeightedInput s
  let K : Set Y := {y₀}
  have hPoint : y₀ ∈ K := Set.mem_singleton _
  obtain ⟨C,N,_,hN,hEstimate⟩ := sourceWeightedExpansion s hs Δ η c P Q F M K isCompact_singleton
    (fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hLocal)
  obtain ⟨_,_,hF,_,_⟩ := hLocal
  have hInput : AnalyticAt ℝ (rawWeightedInput s) ((y₀,0) : E) :=
    (((analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))).prod
      (analyticAt_snd.smul (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))))).prod
      ((analyticAt_snd.pow 2).smul (analyticAt_snd.comp (analyticAt_snd.comp
        (analyticAt_snd.comp analyticAt_fst))))
  have hInput₀ : rawWeightedInput s (y₀,0) = (((y₀.1,y₀.2.1),0),0) := by
    simp [rawWeightedInput]
  have hRaw : AnalyticAt ℝ raw (y₀,0) := hF.comp_of_eq hInput hInput₀
  have hT : Tendsto (fun n : ℕ ↦ (y₀,(n : ℝ)⁻¹)) atTop (𝓝 (y₀,(0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn,hRn⟩ := ((eventually_ge_atTop N).and (hT.eventually hRaw.eventually_analyticAt)).exists
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let out (x : Y) := genericWeightedReturn s raw n (x,(n : ℝ)⁻¹)
  let err (x : Y) := genericWeightedDefect s raw g n x
  let normadd (x : Y) : GenericWeightedState s := (0,x.2.2.1,(2 : ℝ) • x.2.2.2)
  have hao : AnalyticAt ℝ (fun x : Y ↦ raw (x,(n : ℝ)⁻¹)) y₀ :=
    hRn.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hNext : AnalyticAt ℝ (fun _ : Y ↦ (n : ℝ)+1) y₀ := analyticAt_const
  have hOut : AnalyticAt ℝ out y₀ :=
    (analyticAt_fst.comp hao).prod
      ((hNext.smul (analyticAt_fst.comp (analyticAt_snd.comp hao))).prod
        ((hNext.pow 2).smul (analyticAt_snd.comp (analyticAt_snd.comp hao))))
  have hErr : AnalyticAt ℝ err y₀ := (hEstimate n hn y₀ hPoint).1
  have hTwo : AnalyticAt ℝ (fun _ : Y ↦ (2 : ℝ)) y₀ := analyticAt_const
  have hNorm : AnalyticAt ℝ normadd y₀ :=
    analyticAt_const.prod ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).prod
      (hTwo.smul (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))
  have hExpr : (fun x : Y ↦ (n : ℝ) • (out x-x.2-err x)-normadd x) = g := by
    funext x
    have hS : out x-x.2-err x = (n : ℝ)⁻¹ • genericWeightedLeading s g x := by
      change out x-x.2-(out x-(x.2+(n : ℝ)⁻¹ • genericWeightedLeading s g x)) = _
      abel
    rw [hS,smul_smul,mul_inv_cancel₀ hn0,one_smul]
    apply Prod.ext
    · simp [genericWeightedLeading,normadd]
    · apply Prod.ext
      · simp [genericWeightedLeading,normadd,add_comm]
      · simp [genericWeightedLeading,normadd,add_comm]
  change AnalyticAt ℝ g y₀
  rw [← hExpr]
  have hN' : AnalyticAt ℝ (fun _ : Y ↦ (n : ℝ)) y₀ := analyticAt_const
  exact (hN'.smul ((hOut.sub analyticAt_snd).sub hErr)).sub hNorm

end RestartedCG
