module

public import ProofProject.SpectralElevatableHopfConfiguration
public import ProofProject.RestartFourAlgebraicHopfCertificateCertified

@[expose] public section


/-!
# Assembly for the carrier

This module forgets no analytic data during degree elevation. It packages
the exact final implication: the specified restart-four certificate, generic
one-step persistence, and shadow realization
imply the configured counterexample theorem for every restart length at least
four.
-/

namespace ProofProject

noncomputable section

/-- The specified certificate supplies the restart-four base. -/
theorem RestartFourAlgebraicHopfCertificate.nonempty_spectralConfiguration
    (hcertificate : RestartFourAlgebraicHopfCertificate) :
    Nonempty (SpectralElevatableHopfConfiguration 4) := by
  obtain ⟨data, hdata, halphaInterior⟩ :=
    exists_restartFourAlgebraicHopfCertificate_with_alphaInterior_certified
  exact ⟨restartFourSpectralElevatableHopfConfiguration data hdata
    halphaInterior⟩

/-- Forget only the evidence that the successor is the polynomial
elevation, after that evidence has been checked by the persistence theorem. -/
def spectralElevatableHopfConfiguration_oneStepElevation
    (hpersist : SpectralElevatableHopfOneStepPersistence) :
    ForsytheConfigurationOneStepElevation
      SpectralElevatableHopfConfiguration := by
  intro r hr source
  exact (Classical.choice (hpersist r hr source)).target

/-- Forget only the spectrum-identification proof after exact shadow
realization. -/
def spectralElevatableHopfConfiguration_shadowRealization
    (hrealize : SpectralElevatableHopfShadowRealizationTheorem) :
    ForsytheConfigurationShadowRealization
      SpectralElevatableHopfConfiguration := by
  intro r hr configuration
  exact (hrealize r hr configuration).shadow

/-- The shortest chain to diagonal counterexamples. -/
theorem hasDiagonalForsytheCounterexample_all_ge_four_of_spectralConfiguration
    (hfour : SpectralElevatableHopfConfiguration 4)
    (hpersist : SpectralElevatableHopfOneStepPersistence)
    (hrealize : SpectralElevatableHopfShadowRealizationTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s :=
  hasDiagonalForsytheCounterexample_all_ge_four_of_configuration_chain
    hfour
    (spectralElevatableHopfConfiguration_oneStepElevation hpersist)
    (spectralElevatableHopfConfiguration_shadowRealization hrealize)

/-- Assembly in the exact type of the specified negative target. -/
theorem counterexamples_restartLengthAtLeastFour_of_spectralConfiguration
    (hfour : SpectralElevatableHopfConfiguration 4)
    (hpersist : SpectralElevatableHopfOneStepPersistence)
    (hrealize : SpectralElevatableHopfShadowRealizationTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s :=
  counterexamples_restartLengthAtLeastFour_of_diagonal
    (hasDiagonalForsytheCounterexample_all_ge_four_of_spectralConfiguration
      hfour hpersist hrealize)

/-- Endpoint. Consequently the only two residual laws
after the specified base certificate are generic one-step persistence and exact
shadow realization. -/
theorem counterexamples_restartLengthAtLeastFour_of_spectralCertificate
    (hcertificate : RestartFourAlgebraicHopfCertificate)
    (hpersist : SpectralElevatableHopfOneStepPersistence)
    (hrealize : SpectralElevatableHopfShadowRealizationTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s := by
  rcases hcertificate.nonempty_spectralConfiguration with ⟨hfour⟩
  exact counterexamples_restartLengthAtLeastFour_of_spectralConfiguration
    hfour hpersist hrealize

end

end ProofProject
