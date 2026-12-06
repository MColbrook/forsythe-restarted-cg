module

public import RestartedCG.BareCoreNormalCoordinateJetStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareCoreNormalCoordinateJet : BareCoreNormalCoordinateJet := by
  intro s ξ a U Ccurve D DPlus S Cg Ag Δ dd hξ hΔ hU₀ ha hU hProd hS hEvt
  let i : Fin (s+2) := ⟨0, by omega⟩
  let j : Fin (s+2) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have h' := congrArg Fin.val h
    norm_num [i,j] at h'
  have hNodal (k : Fin (s+2)) : (ξ k-a 0) * (dd 0).eval (ξ k) = -Δ.eval (a 0) := by
    have h := modByMonic_add_div Δ (X-C (a 0))
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    have hc := congrArg (fun F : ℝ[X] ↦ F.eval (ξ k)) h
    have hz : Δ.eval (ξ k) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ k)
    simp only [eval_X, eval_mul, eval_add, eval_sub, eval_C, hz] at hc
    change Δ.eval (a 0) + (ξ k - a 0) * (dd 0).eval (ξ k) = 0 at hc
    linarith only [hc]
  have hNe : (dd 0).eval (ξ i) - (dd 0).eval (ξ j) ≠ 0 := by
    intro hz
    have hj := hNodal j
    have hh : (dd 0).eval (ξ j) ≠ 0 := by
      intro h
      rw [h,mul_zero] at hj
      exact hΔ (by linarith only [hj])
    have hi := hNodal i
    rw [sub_eq_zero.mp hz] at hi
    have hsub := mul_right_cancel₀ hh (hi.trans hj.symm)
    exact (hξ.ne hij) (by linarith only [hsub])
  let M (t : ℝ) := (dd t).eval (ξ i) - (dd t).eval (ξ j)
  have hM : AnalyticAt ℝ M 0 := by
    let recov (t : ℝ) : ℝ[X] := X - C (a t)
    have hrec : SpectralPolynomialCoeffAnalyticAt recov 0 :=
      (show SpectralPolynomialCoeffAnalyticAt (fun _ : ℝ ↦ X) 0 from fun _ ↦ analyticAt_const).sub
        (spectralPolynomialC_coeffAnalyticAt ha)
    have hPoly : SpectralPolynomialCoeffAnalyticAt dd 0 :=
      (show SpectralPolynomialCoeffAnalyticAt (fun _ : ℝ ↦ Δ) 0 from fun _ ↦ analyticAt_const).divByMonic
        hrec (d := Δ.natDegree + 1) (Eventually.of_forall fun _ ↦ Nat.lt_succ_self _)
          (Eventually.of_forall fun t ↦ isMonicOfDegree_X_sub_one (a t))
    have hDegree : ∀ᶠ t in 𝓝 (0 : ℝ), (dd t).natDegree < Δ.natDegree+1 :=
      Eventually.of_forall fun t ↦ by
        dsimp only [dd, corePolynomialDividedDifference]
        rw [natDegree_divByMonic _ (monic_X_sub_C (a t))]
        exact (Nat.sub_le _ _).trans_lt (Nat.lt_succ_self _)
    exact (hPoly.eval hDegree analyticAt_const).sub (hPoly.eval hDegree analyticAt_const)
  have hComp : (fun t ↦ (D t).eval (ξ i) * (DPlus t).eval (ξ i) -
      (D t).eval (ξ j) * (DPlus t).eval (ξ j)) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ U t * M t) := by
    filter_upwards [hEvt] with t ht
    rw [ht i, ht j]
    dsimp only [M]
    ring
  have hFromS := ((hProd i).sub (hProd j)).congr_of_eventuallyEq hComp.symm
  have hFromS' : HasDerivAt (fun t ↦ U t * M t) (Ag * M 0) 0 := by
    refine hFromS.congr_deriv ?_
    rw [hS i, hS j]
    dsimp only [M]
    ring
  have hFromU := hU.hasDerivAt.mul hM.differentiableAt.hasDerivAt
  have hFromU' : HasDerivAt (fun t ↦ U t * M t) (deriv U 0 * M 0) 0 := by
    change HasDerivAt (fun t ↦ U t * M t) _ 0 at hFromU
    rwa [hU₀, zero_mul, add_zero] at hFromU
  have hderiv : deriv U 0 = Ag := mul_right_cancel₀ hNe (hFromU'.unique hFromS')
  simpa only [hderiv] using hU.hasDerivAt

end RestartedCG
