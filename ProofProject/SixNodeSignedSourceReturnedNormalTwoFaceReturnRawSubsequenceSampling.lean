module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRawCompletionSampling

@[expose] public section


/-!
# Sampling raw returned-normal germs on an arbitrary subsequence

The completion weight sequence need not converge. A violation subsequence,
however, has a further convergent subsequence in the probability simplex.
This module gives the direct sampling statement on such an index map. It
does not manufacture a pseudo-orbit structure on the subsequence: all exact
normal identifications are applied to the original block at the selected
index.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

/-- Local raw signed-endpoint forward germs sample along every index map on
which the original weights converge to their two-face centre. -/
theorem eventually_forward_along_of_rawSignedEndpointGerms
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
    {phi : ℕ → ℕ}
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds base))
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
    (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal (phi n) →
        0 ≤ data.lowerReturnedNormal (phi n)) ∧
      ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal (phi n) →
        0 ≤ data.upperReturnedNormal (phi n) := by
  have hlowerSource :=
    tendsto_sixNodeSignedEndpointLowerRawSourceOfWeight_zero
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (fun n ↦ hwSum (phi n)) hw
  have hupperSource :=
    tendsto_sixNodeSignedEndpointUpperRawSourceOfWeight_zero
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (fun n ↦ hwSum (phi n)) hw
  have hlowerTail := hlowerSource.eventually hlower
  have hupperTail := hupperSource.eventually hupper
  constructor
  · filter_upwards [hlowerTail] with n hn
    have hprimary :=
      data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg
          (phi n)
    have hreturned :
        sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawSourceOfWeight
                base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                  hbaseSum (w (phi n)) (hwSum (phi n))) =
          data.lowerReturnedNormal (phi n) := by
      rw [sixNodeSignedEndpointLowerRawReturnedNormal_sourceOfWeight_eq
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum (phi n))
          (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)]
      exact data.actualWeightMovingLowerRootNormalReturn_eq_returned
        hord (phi n)
    rw [hprimary, hreturned] at hn
    exact hn
  · filter_upwards [hupperTail] with n hn
    have hprimary :=
      data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg
          (phi n)
    have hreturned :
        sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawSourceOfWeight
                base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                  hbaseSum (w (phi n)) (hwSum (phi n))) =
          data.upperReturnedNormal (phi n) := by
      rw [sixNodeSignedEndpointUpperRawReturnedNormal_sourceOfWeight_eq
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum (phi n))
          (hwNonneg (phi n) gamma) (hwNonneg (phi n) beta)]
      exact data.actualWeightMovingUpperRootNormalReturn_eq_returned
        hord (phi n)
    rw [hprimary, hreturned] at hn
    exact hn

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
