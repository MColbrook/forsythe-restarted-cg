module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNeutralForwardAssembly
public import ProofProject.SixNodeSignedSourceReturnedNormalTransverseProductCoprime

@[expose] public section


/-!
# Sampling raw forward germs along a pseudo-orbit

The collision-safe construction lives in the raw signed-amplitude
coordinates and does not require a coprime factor chart. This file shows
that direct square-root sources of a convergent positive pseudo-orbit tend
to the raw origin and identify the raw primary and returned normals with the
four corresponding fields of `SixNodePseudoOrbitFactorSequenceData`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

/-- The raw lower primary normal at the direct signed source is exactly the
incoming lower normal of the chosen canonical block. -/
theorem sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (n : ℕ) :
    sixNodeSignedEndpointLowerRawPrimaryNormal lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum (w n) (hwSum n)) =
      data.lowerIncomingNormal n := by
  let p := sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
      hbaseSum (w n) (hwSum n)
  have hweight : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack p) = w n := by
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)
    simpa only [p, sixNodeSignedEndpointLowerRawSourceOfWeight,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hroot := sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
    hweight hfactor hrs
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase0 hphase1
      (data.block n).chain.1
  change (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack p))).eval
          (sixNodeSignedEndpointCurrentLowerRoot
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawColonPack p)) = _
  rw [hweight, hroot, hnormal]
  rfl

/-- Reflected upper analogue of the preceding direct-source identity. -/
theorem sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (n : ℕ) :
    sixNodeSignedEndpointUpperRawPrimaryNormal lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum (w n) (hwSum n)) =
      data.upperIncomingNormal n := by
  let p := sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
      hbaseSum (w n) (hwSum n)
  have hweight : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack p) = w n := by
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)
    simpa only [p, sixNodeSignedEndpointUpperRawSourceOfWeight,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hroot := sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
    hweight hfactor hrs
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hnormal : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase0 hphase1
      (data.block n).chain.1
  change (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack p))).eval
          (sixNodeSignedEndpointCurrentUpperRoot
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawColonPack p)) = _
  rw [hweight, hroot, hnormal]
  rfl

/-- Convergence of weights to a two-face base sends their lower collision
ordering of the direct signed source to the raw origin. -/
theorem tendsto_sixNodeSignedEndpointLowerRawSourceOfWeight_zero
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto w atTop (nhds base)) :
    Tendsto
      (fun n ↦ sixNodeSignedEndpointLowerRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)) atTop (nhds 0) := by
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun p ↦ ((p.2, p.1.1), p.1.2)
  have hreorder : Continuous reorder := by
    dsimp only [reorder]
    fun_prop
  have hsource := tendsto_sixNodeSignedEndpointSourceOfWeight_zero
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have h := hreorder.continuousAt.tendsto.comp hsource
  have hzero :
      (((0 : sixNodeSignedEndpointRetainedTangent gamma beta), (0 : ℝ)),
          (0 : ℝ)) =
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
    rfl
  simpa [Function.comp_def, reorder,
    sixNodeSignedEndpointLowerRawSourceOfWeight, hzero] using h

/-- Upper collision ordering of the same direct sources also tends to the
raw origin. -/
theorem tendsto_sixNodeSignedEndpointUpperRawSourceOfWeight_zero
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hw : Tendsto w atTop (nhds base)) :
    Tendsto
      (fun n ↦ sixNodeSignedEndpointUpperRawSourceOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
          (w n) (hwSum n)) atTop (nhds 0) := by
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun p ↦ ((p.2, p.1.2), p.1.1)
  have hreorder : Continuous reorder := by
    dsimp only [reorder]
    fun_prop
  have hsource := tendsto_sixNodeSignedEndpointSourceOfWeight_zero
    hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have h := hreorder.continuousAt.tendsto.comp hsource
  have hzero :
      (((0 : sixNodeSignedEndpointRetainedTangent gamma beta), (0 : ℝ)),
          (0 : ℝ)) =
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
    rfl
  simpa [Function.comp_def, reorder,
    sixNodeSignedEndpointUpperRawSourceOfWeight, hzero] using h

/-- Local raw returned-normal forward inequalities sample directly to the
two eventual pseudo-orbit forward laws.  No factor-chart inverse and no
coprimality hypothesis is used. -/
theorem eventually_forward_of_rawSignedEndpointGerms
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base))
    (hlower : ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        0 ≤ sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot p)
    (hupper : ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p →
        0 ≤ sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot p) :
    (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n →
        0 ≤ data.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n →
        0 ≤ data.upperReturnedNormal n := by
  have hlowerSource :=
    tendsto_sixNodeSignedEndpointLowerRawSourceOfWeight_zero
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have hupperSource :=
    tendsto_sixNodeSignedEndpointUpperRawSourceOfWeight_zero
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have hlowerTail := hlowerSource.eventually hlower
  have hupperTail := hupperSource.eventually hupper
  constructor
  · filter_upwards [hlowerTail] with n hn
    have hprimary :=
      data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
    have hreturned :
        sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawSourceOfWeight
                base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                  hbaseSum (w n) (hwSum n)) =
          data.lowerReturnedNormal n := by
      rw [sixNodeSignedEndpointLowerRawReturnedNormal_sourceOfWeight_eq
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
          (hwNonneg n gamma) (hwNonneg n beta)]
      exact data.actualWeightMovingLowerRootNormalReturn_eq_returned hord n
    rw [hprimary, hreturned] at hn
    exact hn
  · filter_upwards [hupperTail] with n hn
    have hprimary :=
      data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
    have hreturned :
        sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawSourceOfWeight
                base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                  hbaseSum (w n) (hwSum n)) =
          data.upperReturnedNormal n := by
      rw [sixNodeSignedEndpointUpperRawReturnedNormal_sourceOfWeight_eq
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
          (hwNonneg n gamma) (hwNonneg n beta)]
      exact data.actualWeightMovingUpperRootNormalReturn_eq_returned hord n
    rw [hprimary, hreturned] at hn
    exact hn

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
