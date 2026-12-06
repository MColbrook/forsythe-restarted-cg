module

public import RestartedCG.BareCoreInverseChartStatement
public import RestartedCG.BareCoreFactorTargetAnalytic
public import Krylov.SignedRecoveryIdentity
public import RestartedCG.BareMonicProductSplit

/-! Adapted from RestartedCG.BareCoreInverseChart by Matthew J. Colbrook, George Stepaniants and Alex Townsend. Here the nodes and polynomial coefficients can move with a parameter, and individual core masses can have either sign. -/
@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

def SignedCoreInverseChart : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (hs : 4 ≤ s) (ξ : E → Fin (s+2) → ℝ)
    (a U c : E → ℝ) (H : E → ℝ[X]) (P Q : ℝ[X]) (p : E),
    let Δ (x : E) := Lagrange.nodal Finset.univ (ξ x)
    let target (x : E) := bareCoreFactorProduct s (ξ x) (a x) (U x) (c x) (H x)
    (∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p) →
    AnalyticAt ℝ a p → AnalyticAt ℝ U p → AnalyticAt ℝ c p →
    SpectralPolynomialCoeffAnalyticAt H p →
    (∀ᶠ x in 𝓝 p, IsMonicOfDegree (H x) (s-2)) →
    IsMonicOfDegree P s → IsMonicOfDegree Q s → IsCoprime P Q →
    target p = P*Q → Function.Injective (ξ p) → 0 < c p →
    (∀ i, P.eval (ξ p i) ≠ 0) →
    (∀ i, ξ p i ≠ 0) →
    0 < ∑ i,genericCoreRawWeight s (ξ p) P (a p) i →
    KrylovAnalysis.Signed.SameSign (ξ p) (bareCoreReconstructedWeights s (ξ p) (a p) P) →
    ∃ D DPlus : E → ℝ[X],
      let weight (x : E) := bareCoreReconstructedWeights s (ξ x) (a x) (D x)
      D p = P ∧ DPlus p = Q ∧
      SpectralPolynomialCoeffAnalyticAt D p ∧ SpectralPolynomialCoeffAnalyticAt DPlus p ∧
      AnalyticAt ℝ weight p ∧
      (∀ᶠ x in 𝓝 p, D x * DPlus x = target x ∧
        (∑ i, weight x i) = 1 ∧ KrylovAnalysis.Signed.SameSign (ξ x) (weight x) ∧
        (finiteMomentGram s (ξ x) (weight x)).det ≠ 0 ∧
        (finiteMomentGram s (ξ x) (generalMonicSquaredWeightMap s (ξ x) (weight x))).det ≠ 0 ∧
        canonicalMonicPolynomial s (ξ x) (weight x) = D x ∧
        canonicalMonicPolynomial s (ξ x) (generalMonicSquaredWeightMap s (ξ x) (weight x)) = DPlus x ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x) (weight x) =
          bareCoreFactorState s (a x) (U x) (c x) (H x)) ∧
      ∀ (L R : E → ℝ[X]), L p = P → R p = Q →
        SpectralPolynomialCoeffAnalyticAt L p → SpectralPolynomialCoeffAnalyticAt R p →
        (∀ᶠ x in 𝓝 p, IsMonicOfDegree (L x) s ∧ IsMonicOfDegree (R x) s ∧ L x * R x = target x) →
        ∀ᶠ x in 𝓝 p, L x = D x ∧ R x = DPlus x

theorem signedCoreInverseChart : SignedCoreInverseChart := by
  intro E _ _ s hs ξ a U c H P Q p Δ target hξ ha hU hc hH hHDeg hP hQ hcoprime
    hBase hξBase hcPos hPEval hxne hTotal hSign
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
  have hSum : AnalyticAt ℝ (fun x ↦ ∑ i, v x i) p :=
    Finset.univ.analyticAt_fun_sum (fun i _ ↦ hv i)
  have hSumPos : 0 < ∑ i, v p i := by simpa only [v,hD₀,genericCoreRawWeight,Δ] using hTotal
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
  have hVLoc := hSum.continuousAt.eventually (Ioi_mem_nhds hSumPos)
  have hξNe := eventually_all.mpr fun i => (hξ i).continuousAt.eventually_ne (hxne i)
  let W x := bareCoreReconstructedWeights s (ξ x) (a x) (D x)
  have hsg₀ : KrylovAnalysis.Signed.SameSign (ξ p) (W p) := by simpa only [W,hD₀] using hSign
  have ratio (i : Fin (s+2)) : ContinuousAt (fun x => W x i / ξ x i) p :=
    ((analyticAt_pi_iff.mp hWeight i).div (hξ i) (hxne i)).continuousAt
  have hsLoc : ∀ᶠ x in 𝓝 p, KrylovAnalysis.Signed.SameSign (ξ x) (W x) := by
    rcases hsg₀ with H|H
    · exact (eventually_all.mpr fun i => (ratio i).eventually (lt_mem_nhds (H i))).mono fun _ h => Or.inl h
    · exact (eventually_all.mpr fun i => (ratio i).eventually (gt_mem_nhds (H i))).mono fun _ h => Or.inr h
  refine ⟨D, DPlus, hD₀, hDPlus₀, hD, hDPlus, hWeight, ?_, hUnique⟩
  filter_upwards [hξLoc, hCLoc, hEvalLoc, hVLoc, hProd,hξNe,hsLoc] with x hξx hcx hex hvx hpx hxx hsg
  obtain ⟨hSumW, hGW, hGWPlus, hP, hPPlus, hCoordinate⟩ :=
    ForsytheKrylov.SignedRecovery.core_inverse hs (ξ x) (D x) (DPlus x) (H x) (a x) (U x) (c x)
      hξx hxx (hDeg x).1 (hDeg x).2 hcx hex hvx hsg hpx
  exact ⟨hpx, hSumW, hsg, hGW, hGWPlus, hP, hPPlus, hCoordinate⟩

end RestartedCG
