module

public import RestartedCG.BareCoreInverseChartStatement
public import RestartedCG.BareCoreFactorTargetAnalytic
public import RestartedCG.BareCoreReconstructionIdentity
public import RestartedCG.BareMonicProductSplit

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareCoreInverseChart : BareCoreInverseChart := by
  intro E _ _ s hs ξ a U c H P Q p Δ target hξ ha hU hc hH hHDeg hP hQ hcoprime
    hBase hξBase hcPos hPEval hPos
  classical
  obtain ⟨hTarget, hMonic⟩ := bareCoreFactorTargetAnalytic E s ξ a U c H p hs hξ ha hU hc hH hHDeg
  obtain ⟨D, DPlus, hD₀, hDPlus₀, hD, hDPlus, hDeg, hProd, hUnique⟩ :=
    bareMonicProductSplit E s P Q target p (by omega) hP hQ hcoprime hBase hTarget hMonic
  let v (x : E) (i : Fin (s+2)) :=
    (ξ x i - a x) / ((D x).eval (ξ x i) * (Δ x).derivative.eval (ξ x i))
  have hEval (i : Fin (s+2)) : AnalyticAt ℝ (fun x ↦ (D x).eval (ξ x i)) p :=
    hD.eval (d := s+1) (Eventually.of_forall fun x ↦ by rw [(hDeg x).1.natDegree_eq]; omega) (hξ i)
  have hΔEval (i : Fin (s+2)) : AnalyticAt ℝ
      (fun x ↦ (Δ x).derivative.eval (ξ x i)) p := by
    rw [show (fun x ↦ (Δ x).derivative.eval (ξ x i)) =
        fun x ↦ ∏ j ∈ Finset.univ.erase i, (ξ x i - ξ x j) by
      funext x
      simpa only [Δ, Lagrange.nodal, eval_prod, eval_sub, eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (s+2))))
          (v := ξ x) (Finset.mem_univ i))]
    exact (Finset.univ.erase i).analyticAt_fun_prod fun j _ ↦ (hξ i).sub (hξ j)
  have hΔne (i : Fin (s+2)) : (Δ p).derivative.eval (ξ p i) ≠ 0 := by
    have h := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := ξ p) hξBase.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at h
    intro hzero
    exact h (by rw [show (Lagrange.nodal Finset.univ (ξ p)).derivative.eval (ξ p i) = 0 from hzero, inv_zero])
  have hEvalNe (i : Fin (s+2)) : (D p).eval (ξ p i) ≠ 0 := by rw [hD₀]; exact hPEval i
  have hv (i : Fin (s+2)) : AnalyticAt ℝ (fun x ↦ v x i) p :=
    ((hξ i).sub ha).div ((hEval i).mul (hΔEval i)) (mul_ne_zero (hEvalNe i) (hΔne i))
  have hPosV (i : Fin (s+2)) : 0 < v p i := by dsimp only [v]; rw [hD₀]; exact hPos i
  have hSum : AnalyticAt ℝ (fun x ↦ ∑ i, v x i) p :=
    Finset.univ.analyticAt_fun_sum (fun i _ ↦ hv i)
  have hSumPos : 0 < ∑ i, v p i :=
    Finset.sum_pos (fun i _ ↦ hPosV i) Finset.univ_nonempty
  have hWeight : AnalyticAt ℝ (fun x ↦ bareCoreReconstructedWeights s (ξ x) (a x) (D x)) p := by
    apply AnalyticAt.pi
    intro i
    exact (hSum.inv hSumPos.ne').mul (hv i)
  have hξLoc : ∀ᶠ x in 𝓝 p, Function.Injective (ξ x) := by
    have hSep (i j : Fin (s+2)) : ∀ᶠ x in 𝓝 p, i ≠ j → ξ x i ≠ ξ x j := by
      by_cases h : i = j
      · exact Eventually.of_forall fun x hn ↦ False.elim (hn h)
      · have hf : ContinuousAt (fun x ↦ ξ x i - ξ x j) p := ((hξ i).sub (hξ j)).continuousAt
        have hne : ξ p i - ξ p j ≠ 0 := sub_ne_zero.mpr (hξBase.ne h)
        have hev : ∀ᶠ x in 𝓝 p, ξ x i - ξ x j ≠ 0 :=
          hf.eventually (compl_singleton_mem_nhds_iff.mpr hne)
        exact hev.mono fun x hx _ ↦ sub_ne_zero.mp hx
    filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (hSep i))] with x hx
    intro i j h
    by_contra hij
    exact hx i j hij h
  have hCLoc : ∀ᶠ x in 𝓝 p, 0 < c x := hc.continuousAt.eventually (Ioi_mem_nhds hcPos)
  have hEvalLoc : ∀ᶠ x in 𝓝 p, ∀ i, (D x).eval (ξ x i) ≠ 0 :=
    eventually_all.mpr fun i ↦ (hEval i).continuousAt.eventually
      (compl_singleton_mem_nhds_iff.mpr (hEvalNe i))
  have hVLoc : ∀ᶠ x in 𝓝 p, ∀ i, 0 < v x i :=
    eventually_all.mpr fun i ↦ (hv i).continuousAt.eventually (Ioi_mem_nhds (hPosV i))
  refine ⟨D, DPlus, hD₀, hDPlus₀, hD, hDPlus, hWeight, ?_, hUnique⟩
  filter_upwards [hξLoc, hCLoc, hEvalLoc, hVLoc, hProd] with x hξx hcx hex hvx hpx
  obtain ⟨hSumW, hPosW, hGW, hGWPlus, hP, hPPlus, hCoordinate⟩ :=
    bareCoreReconstructionIdentity s hs (ξ x) (D x) (DPlus x) (H x) (a x) (U x) (c x)
      hξx (hDeg x).1 (hDeg x).2 hcx hex hvx hpx
  exact ⟨hpx, hSumW, hPosW, hGW, hGWPlus, hP, hPPlus, hCoordinate⟩

end RestartedCG
