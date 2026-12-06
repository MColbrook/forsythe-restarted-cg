module

public import ProofProject.SixNodeUpperFaceCoefficientSignedLocalSource
public import ProofProject.RecoveredIntrinsicLocalBounds

@[expose] public section


/-!
# Uniform upper bounds near every non-self-dual corner

These estimates hold throughout one signed neighbourhood of the fixed
corner. All constants are selected before any orbit or subsequence.
Only the physical inequalities `0 ≤ d ≤ D` and `0 ≤ v ≤ 1` are imposed
on evaluation points; no coefficient-convergence assumption remains.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

theorem exists_sixNodeUpperFaceCoefficient_local_uniform_raw_bounds_of_nonSelfDual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
      ∀ᶠ x : SixNodeUpperFaceCoefficientConcreteChart gamma beta in nhds 0,
        let d := sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x
        let v := x.2 ^ 2
        let a := sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x
        let q := sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x
        let raw := sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x
        0 ≤ d → d ≤ (lam 2 - lam 1) ^ 2 → v ≤ 1 →
          (raw ≤ -c * (d * a ^ 2) + M * (v * d * |a * q|) + F * (v * q ^ 2)) ∧
          |raw| ≤ K * (d * a ^ 2 + v * q ^ 2) := by
  obtain ⟨A, M, F, hA, hAneg, hM, hF, hdecomp⟩ :=
    exists_sixNodeUpperFaceCoefficient_signed_recovered_decomposition_of_nonSelfDual
      hord hgamma hbeta hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained
        hsum hdet henergy hdetNext henergyNext hfixed hself
  obtain ⟨c, Mbound, Fbound, K, hc, hMbound, hFbound, hK, hlocal⟩ :=
    exists_eventually_recovered_rawSource_uniform_bounds
      hA.continuousAt hAneg hM.continuousAt hF.continuousAt
        (sq_nonneg (lam 2 - lam 1)) hdecomp
  refine ⟨c, Mbound, Fbound, K, hc, hMbound, hFbound, hK, ?_⟩
  filter_upwards [hlocal] with x hx
  dsimp only
  intro hd hdD hvOne
  exact hx hd hdD (sq_nonneg _) hvOne

namespace SixNodePseudoOrbitFactorSequenceData

/-- The corner estimate on an open weight neighbourhood.  In particular,
the constants and neighbourhood do not depend on a convergent subsequence.
This theorem makes no assumption that the whole weight orbit converges. -/
theorem exists_upperFaceCoefficient_twoFace_localUniform_neighborhood
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2) (hbeta : beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    {w : ℕ → Fin 6 → ℝ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ base ∈ U ∧
      ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
        ∀ n, w n ∈ U →
          let d := sixNodeUpperExceptionalPivotDissipation lam rho n
          let v := w n 4
          let a := data.upperExceptionalPhysicalA n
          let q := data.upperExceptionalPhysicalQ n
          let raw := -data.upperReturnedNormal n / (sigmaReturn n - rhoReturn n) - q
          (raw ≤ -c * (d * a ^ 2) + M * (v * d * |a * q|) + F * (v * q ^ 2)) ∧
            |raw| ≤ K * (d * a ^ 2 + v * q ^ 2) := by
  obtain ⟨c, M, F, K, hc, hM, hF, hK, hlocal⟩ :=
    exists_sixNodeUpperFaceCoefficient_local_uniform_raw_bounds_of_nonSelfDual
      hord hgamma (Or.inr hbeta) hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained
        hsum hdet henergy hdetNext henergyNext hfixed hself
  let lift : (Fin 6 → ℝ) → SixNodeUpperFaceCoefficientConcreteChart gamma beta :=
    sixNodeSignedEndpointLowerRawAmbientSource base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hsum
  have hlift : Continuous lift :=
    continuous_sixNodeSignedEndpointLowerRawAmbientSource
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hsum
  have hlift0 : lift base = 0 :=
    sixNodeSignedEndpointLowerRawAmbientSource_self
      hbaseGamma hbaseBeta hgb hgp hbp hsum
  have ht : Tendsto lift (nhds base) (nhds 0) := by
    simpa only [hlift0] using hlift.continuousAt.tendsto (x := base)
  obtain ⟨U, hsub, hU, hbaseU⟩ := mem_nhds_iff.mp (ht.eventually hlocal)
  refine ⟨U, hU, hbaseU, c, M, F, K, hc, hM, hF, hK, ?_⟩
  have hwSum : ∀ n, ∑ i : Fin 6, w n i = 1 := by
    intro n
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_sum (0 : Fin 4)
  have hwNonneg : ∀ n i, 0 ≤ w n i := by
    intro n i
    have hp : 0 < w n i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).weight_positive (0 : Fin 4) i
    exact hp.le
  intro n hn
  have hx := hsub hn
  have hsample : lift (w n) = sixNodeUpperFaceCoefficientConcreteSample
      lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hsum
        w hwSum rho sigma n :=
    sixNodeSignedEndpointLowerRawAmbientSource_eq_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hsum (hwSum n)
  have hident := data.sixNodeUpperFaceCoefficientConcreteSample_physicalIdentities
    hord hbeta hbaseGamma hbaseBeta hgb hgp hbp hsum hwSum hwNonneg n
  change (0 ≤ sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot (lift (w n))) → _ at hx
  dsimp only at hx hident ⊢
  rw [hsample] at hx
  rw [hident.1, hident.2.1, hident.2.2.1, hident.2.2.2.1, hident.2.2.2.2] at hx
  have hvOne : w n 4 ≤ 1 := by
    rw [← hwSum n]
    exact Finset.single_le_sum (fun i _ ↦ hwNonneg n i) (Finset.mem_univ 4)
  exact hx (data.upperExceptionalPivotDissipation_nonnegative n)
    (data.upperExceptionalPivotDissipation_le_fixedGap_sq n) hvOne

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
