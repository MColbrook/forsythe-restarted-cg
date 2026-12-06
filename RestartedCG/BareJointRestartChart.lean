module

public import RestartedCG.BareJointRestartChartStatement
public import RestartedCG.BareCoreInverseChart
public import RestartedCG.BareFullReturnAnalyticAtCore

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareJointRestartChart : BareJointRestartChart := by
  intro E _ _ s hs ξ η e a U c H P Q p Δ target hξ hη he ha hU hc hH hHDeg hP hQ hPQ
    hTarget hInj hcPos hU₀ he₀ hPEval hPos hNeg
  obtain ⟨D, DPlus, hD₀, hDPlus₀, hD, hDPlus, hW, hInv, _⟩ :=
    bareCoreInverseChart E s hs ξ a U c H P Q p hξ ha hU hc hH hHDeg hP hQ hPQ hTarget hInj hcPos hPEval hPos
  let w (x : E) := bareCoreReconstructedWeights s (ξ x) (a x) (D x)
  obtain ⟨_, hMass, _, hGram, hGramPlus, hCanonP, hCanonQ, hChart⟩ := hInv.self_of_nhds
  have hProduct (i : Fin (s+2)) : P.eval (ξ p i) * Q.eval (ξ p i) = c p := by
    have h := congrArg (fun T : ℝ[X] ↦ T.eval (ξ p i)) hTarget.symm
    have hΔZero : (Δ p).eval (ξ p i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    change (P * Q).eval (ξ p i) = (C (c p) + Δ p * H p + C (U p) *
      corePolynomialDividedDifference (Δ p) (a p)).eval (ξ p i) at h
    simpa only [eval_mul, eval_add, eval_C, hΔZero, hU₀, zero_mul, add_zero] using h
  have hCanonP' : canonicalMonicPolynomial s (ξ p) (w p) = P := hCanonP.trans hD₀
  have hCanonQ' : canonicalMonicPolynomial s (ξ p)
      (generalMonicSquaredWeightMap s (ξ p) (w p)) = Q := hCanonQ.trans hDPlus₀
  have hCoreAll (i : Fin (s+2)) :
      (canonicalMonicPolynomial s (ξ p) (w p)).eval (ξ p i) *
        (canonicalMonicPolynomial s (ξ p) (generalMonicSquaredWeightMap s (ξ p) (w p))).eval (ξ p i) = c p := by
    simpa only [hCanonP', hCanonQ'] using hProduct i
  have hExtAll (j : Fin 2) :
      (canonicalMonicPolynomial s (ξ p) (w p)).eval (η p j) *
        (canonicalMonicPolynomial s (ξ p) (generalMonicSquaredWeightMap s (ξ p) (w p))).eval (η p j) = -(c p) := by
    simpa only [hCanonP', hCanonQ'] using hNeg j
  obtain ⟨hF, hF₀, hM⟩ := bareFullReturnAnalyticAtCore E s (by omega) ξ w η e p (c p)
    hξ (analyticAt_pi_iff.mp hW) hη he he₀ hMass hcPos.ne' hGram hGramPlus hCoreAll hExtAll
  refine ⟨w, hW, hF, ?_, hM, ?_, ?_⟩
  · change bareFullFactorReturn s (by omega : 2 ≤ s) (ξ p) (w p) (η p) (e p) = _
    rw [hF₀, hChart]
  · intro x h
    exact bareExternalMassMultiplier_identity s (by omega) (ξ x) (w x) (η x) (e x) h
  · exact hInv.mono fun x hx ↦ ⟨hx.2.1, hx.2.2.1, hx.2.2.2.2.2.2.2⟩

end RestartedCG
