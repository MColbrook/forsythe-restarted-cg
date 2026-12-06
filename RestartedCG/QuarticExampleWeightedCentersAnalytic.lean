module

public import RestartedCG.QuarticExampleWeightedCenter
public import RestartedCG.QuarticExampleLiftRootBounds
public import RestartedCG.QuarticExampleRawAffineChart
public import ProofProject.RestartFourAffineJointAnalyticity
public import ProofProject.RestartFourFixedSheetReturn

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

set_option maxHeartbeats 900000 in
theorem prescribedWeightedCentersAnalytic
    (hb : RestartFourCriticalAlphaBounds)
    {d : RestartFourAlgebraicData} (hdActual : d = restartFourBranchSelectedData hb)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticOnNhd ℝ (prescribedScaledNormalCenter d) restartFourQInterval ∧
    AnalyticOnNhd ℝ (prescribedWeightedCenter d) restartFourQInterval := by
  subst d
  let d := restartFourBranchSelectedData hb
  have hData := hd
  obtain ⟨hMinus, _, hAlpha, hMass, hTangent, hAll, _⟩ := hData
  have hNormal : AnalyticOnNhd ℝ (prescribedScaledNormalCenter d) restartFourQInterval := by
    intro q hq
    obtain ⟨hOrdered, _, hFactor, ha, _, _, _, _⟩ := hAll q hq
    let ξ (r : ℝ) (i : Fin 6) := restartFourCoreRoot d r i
    have hξ (i : Fin 6) : AnalyticAt ℝ (fun r ↦ ξ r i) q := by
      let L : (Fin 8 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (restartFourCoreIndex i)
      change AnalyticAt ℝ (L ∘ d.minusRoots) q
      exact (L.analyticAt _).comp (hMinus q hq)
    have hCoreA : Function.Injective (ξ q) := by
      have hIndex : StrictMono restartFourCoreIndex := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i <;> decide
      exact (hOrdered.1.comp hIndex).injective
    have hqa : AnalyticAt ℝ (fun r : ℝ ↦ (r, d.alpha r)) q :=
      analyticAt_id.prod (hAlpha q hq)
    have hT : AnalyticAt ℝ (fun r ↦ d.tangent r (d.alpha r)) q := by
      change AnalyticAt ℝ
        ((fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2) ∘ (fun r : ℝ ↦ (r, d.alpha r))) q
      exact (hTangent (q, d.alpha q) ⟨hq, ha⟩).comp
        (f := fun r : ℝ ↦ (r, d.alpha r)) hqa
    have hC (g : Fin 2) : AnalyticAt ℝ (fun r ↦ d.amplitude r g) q := by
      let L : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) g
      exact (L.analyticAt _).comp (hMass q hq)
    have hV (g : Fin 2) (j : Fin 3) : AnalyticAt ℝ (fun r ↦ d.tangent r (d.alpha r) g j) q := by
      let L : (Fin 2 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj (R := ℝ) g
      let P : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
      exact (P.analyticAt _).comp ((L.analyticAt _).comp hT)
    let B (j : Fin 3) (r : ℝ) := restartFourCriticalB d r j
    have hB (j : Fin 3) : AnalyticAt ℝ (B j) q := by
      change AnalyticAt ℝ (fun r ↦ -(∑ g : Fin 2, d.amplitude r g * d.tangent r (d.alpha r) g j)) q
      exact (Finset.analyticAt_fun_sum Finset.univ fun g _ ↦ (hC g).mul (hV g j)).neg
    have hQ (z : ℝ → ℝ) (hz : AnalyticAt ℝ z q) :
        AnalyticAt ℝ (fun r ↦ (restartFourQ r).eval (z r)) q := by
      simp only [restartFourQ, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
      exact (hz.sub analyticAt_id).mul
        (Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hz.sub analyticAt_const)
    have hP (z : ℝ → ℝ) (hz : AnalyticAt ℝ z q) :
        AnalyticAt ℝ (fun r ↦ restartFourP.eval (z r)) q := by
      simp only [restartFourP, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hz.sub analyticAt_const
    have hΔ (z : ℝ → ℝ) (hz : AnalyticAt ℝ z q) :
        AnalyticAt ℝ (fun r ↦ (restartFourDelta d r).eval (z r)) q := by
      simp only [restartFourDelta, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hz.sub (hξ j)
    have hΔderiv (i : Fin 6) : AnalyticAt ℝ
        (fun r ↦ (restartFourDelta d r).derivative.eval (ξ r i)) q := by
      rw [show (fun r ↦ (restartFourDelta d r).derivative.eval (ξ r i)) =
          (fun r ↦ ∏ j ∈ (Finset.univ.erase i), (ξ r i - ξ r j)) by
        funext r
        simpa only [ξ, restartFourDelta, Lagrange.nodal, eval_prod, eval_sub, eval_X, eval_C] using
          (Lagrange.eval_nodal_derivative_eval_node_eq
            (R := ℝ) (s := (Finset.univ : Finset (Fin 6)))
            (v := restartFourCoreRoot d r) (Finset.mem_univ i))]
      exact Finset.analyticAt_fun_prod (Finset.univ.erase i) fun j _ ↦ (hξ i).sub (hξ j)
    have hΔnz (i : Fin 6) : (restartFourDelta d q).derivative.eval (ξ q i) ≠ 0 :=
      restartFourDelta_derivative_coreRoot_ne_zero hCoreA i
    have hW (i : Fin 6) : AnalyticAt ℝ (fun r ↦ restartFourWeightP d r (d.alpha r) i) q :=
      (((hξ i).sub (hAlpha q hq)).mul (hQ _ (hξ i))).div (hΔderiv i) (hΔnz i)
    have hS (i : Fin 6) : AnalyticAt ℝ (fun r ↦ prescribedCoreWeightSlope d i r) q :=
      ((hQ _ (hξ i)).neg).div (hΔderiv i) (hΔnz i)
    have hSlope0 : AnalyticAt ℝ (fun r ↦ prescribedChartSlopeValue d r) q := hS 0
    have hSlopeNZ : prescribedChartSlopeValue d q ≠ 0 := by
      have h := (prescribedRawAffineChart (restartFourCriticalAlpha hb)
        (restartFourCriticalAmplitudeBranch hb) restartFourDirectTangentVector d.qStar d.omegaStar q hq).1
      exact ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 16).trans h)
    let p (r : ℝ) := prescribedIncomingLift d r (d.alpha r) 0 (B 1 r) (B 2 r) (B 0 r)
    have hp (i : Fin 6) : AnalyticAt ℝ (fun r ↦ (p r).eval (ξ r i)) q := by
      apply prescribedIncomingLift_eval_analyticAt d d.alpha (fun _ ↦ 0) (B 1) (B 2) (B 0)
        (fun r ↦ ξ r i) q (hξ i)
      intro j
      let t := restartFourPRoot j
      simp only [prescribedLiftNodalValue, mul_zero, add_zero]
      have hQnz : (restartFourQ q).eval t ≠ 0 :=
        abs_pos.mp (zero_lt_one.trans (prescribedLiftRootSeparation q hq (d.alpha q) ha j).2.2)
      exact (((hΔ (fun _ ↦ t) analyticAt_const).mul ((hB 1).add
        ((hB 2).mul analyticAt_const))).add (hB 0)).div (hQ (fun _ ↦ t) analyticAt_const) hQnz
    have hPnz (i : Fin 6) : restartFourP.eval (ξ q i) ≠ 0 := by
      intro h
      have hProduct := restartFour_coreRoot_product_eq_C hFactor i
      change restartFourP.eval (ξ q i) * (restartFourQ q).eval (ξ q i) = restartFourC at hProduct
      rw [h, zero_mul] at hProduct
      norm_num [restartFourC] at hProduct
    have hVar (i : Fin 6) :
        AnalyticAt ℝ (fun r ↦ prescribedCoreWeightVariation d r (d.alpha r) (p r) (B 0 r) i) q :=
      (hW i).mul (((hB 0).div analyticAt_const (by norm_num [restartFourC])).sub
        ((hp i).div (hP _ (hξ i)) (hPnz i)))
    apply analyticAt_pi_iff.mpr
    intro i
    let j := i.succ.castAdd 1
    change AnalyticAt ℝ (fun r ↦ prescribedCoreWeightVariation d r (d.alpha r) (p r) (B 0 r) j -
      (prescribedCoreWeightSlope d j r / prescribedChartSlopeValue d r) *
        prescribedCoreWeightVariation d r (d.alpha r) (p r) (B 0 r) 0) q
    exact (hVar j).sub (((hS j).div hSlope0 hSlopeNZ).mul (hVar 0))
  refine ⟨hNormal, ?_⟩
  intro q hq
  have hN := analyticAt_pi_iff.mp (hNormal q hq)
  have hC := analyticAt_pi_iff.mp (hMass q hq)
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact hAlpha q hq
  · exact hN 0
  · exact hN 1
  · exact hN 2
  · exact hN 3
  · exact hC 0
  · exact hC 1

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightedCentersAnalytic
