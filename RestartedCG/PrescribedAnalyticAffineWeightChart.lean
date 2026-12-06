module

public import RestartedCG.PrescribedAnalyticAffineWeightChartStatement
public import RestartedCG.QuarticExampleRawAffineChart
public import ProofProject.RestartFourAffineJointAnalyticity

@[expose] public section


open ProofProject Polynomial

namespace ForsytheCG

set_option maxHeartbeats 1500000 in
theorem prescribedAnalyticAffineWeightChart : PrescribedAnalyticAffineWeightChart := by
  intro α c v qStar omega d q hq
  let W (i : Fin 6) := fun qa : ℝ × ℝ ↦ restartFourWeightP d qa.1 qa.2 i
  have hW (a : ℝ) (i : Fin 6) : AnalyticAt ℝ (W i) (q,a) := by
    let ξ := fun (j : Fin 6) (x : ℝ × ℝ) ↦ restartFourCoreRoot d x.1 j
    have hξ (j : Fin 6) : AnalyticAt ℝ (ξ j) (q,a) := by
      let pr : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (restartFourCoreIndex j)
      have hr : AnalyticAt ℝ (pr ∘ d.minusRoots) q :=
        (pr.analyticAt _).comp (restartFourDataOf_minusRoots_analyticOnNhd α c v qStar omega q hq)
      change AnalyticAt ℝ ((pr ∘ d.minusRoots) ∘ (Prod.fst : ℝ × ℝ → ℝ)) (q,a)
      exact hr.comp analyticAt_fst
    let Δ' := fun qa : ℝ × ℝ ↦ (restartFourDelta d qa.1).derivative.eval (ξ i qa)
    have hDen : AnalyticAt ℝ Δ' (q,a) := by
      rw [show Δ' = fun qa ↦ ∏ j ∈ (Finset.univ.erase i), (ξ i qa-ξ j qa) by
        funext qa
        simpa only [Δ',ξ,restartFourDelta,Lagrange.nodal,eval_prod,eval_sub,eval_X,eval_C] using
          (Lagrange.eval_nodal_derivative_eval_node_eq
            (R := ℝ) (s := (Finset.univ : Finset (Fin 6))) (v := restartFourCoreRoot d qa.1)
            (Finset.mem_univ i))]
      exact Finset.analyticAt_fun_prod _ (fun j _ ↦ (hξ i).sub (hξ j))
    have hDenNe : Δ' (q,a) ≠ 0 :=
      restartFourDelta_derivative_coreRoot_ne_zero
        (restartFourDataOf_coreRoot_strictMono α c v qStar omega hq).injective i
    have hQ : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ (restartFourQ qa.1).eval (ξ i qa)) (q,a) := by
      simp only [restartFourQ,eval_mul,eval_sub,eval_X,eval_C,eval_prod]
      apply ((hξ i).sub analyticAt_fst).mul
      exact Finset.analyticAt_fun_prod _ (fun j _ ↦ (hξ i).sub analyticAt_const)
    exact (((hξ i).sub analyticAt_snd).mul hQ).div hDen hDenNe
  have hSlope : AnalyticAt ℝ (prescribedChartSlopeValue d) q := by
    have h₁ : AnalyticAt ℝ (fun q' ↦ W 0 (q',1)) q :=
      (hW 1 0).comp (f := fun t ↦ (t,1)) (analyticAt_id.prod analyticAt_const)
    have h₀ : AnalyticAt ℝ (fun q' ↦ W 0 (q',0)) q :=
      (hW 0 0).comp (f := fun t ↦ (t,0)) (analyticAt_id.prod analyticAt_const)
    refine (h₁.sub h₀).congr (Filter.Eventually.of_forall ?_)
    intro t
    dsimp [W,restartFourWeightP,prescribedChartSlopeValue]
    ring
  constructor
  · intro z
    let x : ℝ × (Fin 7 → ℝ) := (q,z)
    have hz (j : Fin 7) : AnalyticAt ℝ (fun s : ℝ × (Fin 7 → ℝ) ↦ s.2 j) x :=
      ((ContinuousLinearMap.proj j : (Fin 7 → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
    have hWa (i : Fin 6) : AnalyticAt ℝ (fun s : ℝ × (Fin 7 → ℝ) ↦ W i (s.1,s.2 0)) x := by
      let f := fun s : ℝ × (Fin 7 → ℝ) ↦ (s.1,s.2 0)
      have hf : AnalyticAt ℝ f x := analyticAt_fst.prod (hz 0)
      exact AnalyticAt.comp (x := x) (g := W i) (f := f) (hW (z 0) i) hf
    apply analyticAt_fst.prod
    change AnalyticAt ℝ (fun s : ℝ × (Fin 7 → ℝ) ↦ prescribedRawChartInv d s.1 s.2) x
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact hWa 0
    · exact (hWa 1).add (hz 1)
    · exact (hWa 2).add (hz 2)
    · exact (hWa 3).add (hz 3)
    · exact (hWa 4).add (hz 4)
    · exact ((((((hWa 5).sub (hz 1)).sub (hz 2)).sub (hz 3)).sub (hz 4)).sub (hz 5)).sub (hz 6)
    · exact hz 5
    · exact hz 6
  · intro w
    let x : ℝ × (Fin 8 → ℝ) := (q,w)
    have hw (j : Fin 8) : AnalyticAt ℝ (fun s : ℝ × (Fin 8 → ℝ) ↦ s.2 j) x :=
      ((ContinuousLinearMap.proj j : (Fin 8 → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
    let a := fun s : ℝ × (Fin 8 → ℝ) ↦
      (s.2 0-W 0 (s.1,0))/prescribedChartSlopeValue d s.1
    have h0 : AnalyticAt ℝ (fun s : ℝ × (Fin 8 → ℝ) ↦ W 0 (s.1,0)) x := by
      let f := fun s : ℝ × (Fin 8 → ℝ) ↦ (s.1,(0 : ℝ))
      have hf : AnalyticAt ℝ f x := analyticAt_fst.prod analyticAt_const
      exact AnalyticAt.comp (x := x) (g := W 0) (f := f) (hW 0 0) hf
    have hs := (prescribedRawAffineChart α c v qStar omega q hq).1
    have hS : AnalyticAt ℝ (fun s : ℝ × (Fin 8 → ℝ) ↦ prescribedChartSlopeValue d s.1) x :=
      AnalyticAt.comp (x := x) (f := Prod.fst) (g := prescribedChartSlopeValue d) hSlope analyticAt_fst
    have ha : AnalyticAt ℝ a x := ((hw 0).sub h0).div hS (by linarith)
    have hWa (i : Fin 6) : AnalyticAt ℝ (fun s : ℝ × (Fin 8 → ℝ) ↦ W i (s.1,a s)) x := by
      let f := fun s : ℝ × (Fin 8 → ℝ) ↦ (s.1,a s)
      have hf : AnalyticAt ℝ f x := analyticAt_fst.prod ha
      exact AnalyticAt.comp (x := x) (g := W i) (f := f) (hW (a x) i) hf
    apply analyticAt_fst.prod
    change AnalyticAt ℝ (fun s : ℝ × (Fin 8 → ℝ) ↦ prescribedRawChart d s.1 s.2) x
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact ha
    · exact (hw 1).sub (hWa 1)
    · exact (hw 2).sub (hWa 2)
    · exact (hw 3).sub (hWa 3)
    · exact (hw 4).sub (hWa 4)
    · exact hw 6
    · exact hw 7

end ForsytheCG
