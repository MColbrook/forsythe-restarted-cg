module

public import ProofProject.TwoRestartRegularConfiguration
public import ProofProject.SpectralDisplacedShadowRealization
public import ProofProject.RestartFourAlgebraicHopfCertificateCertified

@[expose] public section


/-!
# All-restart assembly on the regular carrier

This is the seam for the proof.
The induction retains coprimality and both normalization-origin
nonvanishing conditions, so every selected displaced Hopf member remains
inside the nonlinear factor chart used by exact shadowing.
-/

namespace ProofProject

noncomputable section

/-- The specified restart-four certificate supplies the regular base
configuration. -/
theorem RestartFourAlgebraicHopfCertificate.nonempty_twoRestartRegularConfiguration
    (hcertificate : RestartFourAlgebraicHopfCertificate) :
    Nonempty (TwoRestartRegularHopfConfiguration 4) := by
  obtain ⟨data, hdata, halphaInterior⟩ :=
    exists_restartFourAlgebraicHopfCertificate_with_alphaInterior_certified
  exact ⟨restartFourTwoRestartRegularHopfConfiguration
    data hdata halphaInterior⟩

/-- Forget only the checked one-step witness while retaining its complete
regular target. -/
def twoRestartRegularConfiguration_oneStepElevation
    (hpersist : TwoRestartRegularHopfOneStepPersistence) :
    ForsytheConfigurationOneStepElevation
      TwoRestartRegularHopfConfiguration := by
  intro r hr configuration
  exact (Classical.choice (hpersist r hr configuration)).target

/-- The selected branch member and its exact displaced shadow, with the source carried on the complete regular locus. -/
abbrev TwoRestartRegularSelectedPostHopfExactWeightShadowTheorem :
    Prop :=
  ∀ r : ℕ, 4 ≤ r →
    (configuration : TwoRestartRegularHopfConfiguration r) →
      ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
          configuration.source,
        0 < periodic.orbitTimeScale ∧
          Nonempty (SpectralPostHopfExactWeightShadow periodic)

/-- Convert the checked displaced-spectrum shadow directly to the abstract
configuration-chain realization. -/
def twoRestartRegularConfiguration_shadowRealization
    (hshadow :
      TwoRestartRegularSelectedPostHopfExactWeightShadowTheorem) :
    ForsytheConfigurationShadowRealization
      TwoRestartRegularHopfConfiguration := by
  intro r hr configuration
  let periodic := Classical.choose (hshadow r hr configuration)
  have hperiodic := Classical.choose_spec (hshadow r hr configuration)
  exact (Classical.choice hperiodic.2).toCenteredCanonicalPeriodicShadow

/-- Once the regular one-step theorem and selected exact-shadow theorem are
discharged, the specified negative target follows for every restart length at
least four. -/
theorem counterexamples_restartLengthAtLeastFour_of_twoRestartRegularChain
    (hcertificate : RestartFourAlgebraicHopfCertificate)
    (hpersist : TwoRestartRegularHopfOneStepPersistence)
    (hshadow :
      TwoRestartRegularSelectedPostHopfExactWeightShadowTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s := by
  rcases hcertificate.nonempty_twoRestartRegularConfiguration with ⟨hfour⟩
  exact counterexamples_restartLengthAtLeastFour_of_diagonal
    (hasDiagonalForsytheCounterexample_all_ge_four_of_configuration_chain
      hfour
      (twoRestartRegularConfiguration_oneStepElevation hpersist)
      (twoRestartRegularConfiguration_shadowRealization hshadow))

end

end ProofProject
