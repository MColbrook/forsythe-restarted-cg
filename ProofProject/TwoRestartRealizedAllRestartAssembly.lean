module

public import ProofProject.TwoRestartConcretePhysicalReturn
public import ProofProject.SpectralDisplacedShadowRealization

@[expose] public section


/-!
# All-restart assembly on the exact-return-realized carrier

The former regular carrier was too broad for a uniform theorem because
it did not tie its quadratic leading coefficients to its exact return. This
assembly carries the repaired source-fixed jet realization through the
entire configuration induction.
-/

namespace ProofProject

noncomputable section

/-- Forget the checked realized one-step witness only after retaining its
complete exact-return-realized target. -/
def twoRestartRealizedRegularConfiguration_oneStepElevation
    (hpersist : TwoRestartRealizedRegularHopfOneStepPersistence) :
    ForsytheConfigurationOneStepElevation
      TwoRestartRealizedRegularHopfConfiguration := by
  intro r hr configuration
  exact (Classical.choice (hpersist r hr configuration)).target

/-- Exact selected post-Hopf shadowing on the repaired carrier. -/
abbrev TwoRestartRealizedRegularSelectedPostHopfExactWeightShadowTheorem :
    Prop :=
  ∀ r : ℕ, 4 ≤ r →
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) →
      ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
          configuration.source,
        0 < periodic.orbitTimeScale ∧
          Nonempty (SpectralPostHopfExactWeightShadow periodic)

/-- Convert a checked displaced-spectrum shadow to the abstract chain
realization while keeping the realized carrier in the induction state. -/
def twoRestartRealizedRegularConfiguration_shadowRealization
    (hshadow :
      TwoRestartRealizedRegularSelectedPostHopfExactWeightShadowTheorem) :
    ForsytheConfigurationShadowRealization
      TwoRestartRealizedRegularHopfConfiguration := by
  intro r hr configuration
  let periodic := Classical.choose (hshadow r hr configuration)
  have hperiodic := Classical.choose_spec (hshadow r hr configuration)
  exact (Classical.choice hperiodic.2).toCenteredCanonicalPeriodicShadow

/-- Kernel-level diagonal assembly on the exact-return carrier. -/
theorem hasDiagonalForsytheCounterexample_all_ge_four_of_twoRestartRealizedChain
    (hfour : TwoRestartRealizedRegularHopfConfiguration 4)
    (hpersist : TwoRestartRealizedRegularHopfOneStepPersistence)
    (hshadow :
      TwoRestartRealizedRegularSelectedPostHopfExactWeightShadowTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s :=
  hasDiagonalForsytheCounterexample_all_ge_four_of_configuration_chain
    hfour
    (twoRestartRealizedRegularConfiguration_oneStepElevation hpersist)
    (twoRestartRealizedRegularConfiguration_shadowRealization hshadow)

/-- Target-typed assembly on the repaired exact-return carrier. -/
theorem counterexamples_restartLengthAtLeastFour_of_twoRestartRealizedChain
    (hfour : TwoRestartRealizedRegularHopfConfiguration 4)
    (hpersist : TwoRestartRealizedRegularHopfOneStepPersistence)
    (hshadow :
      TwoRestartRealizedRegularSelectedPostHopfExactWeightShadowTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s :=
  counterexamples_restartLengthAtLeastFour_of_diagonal
    (hasDiagonalForsytheCounterexample_all_ge_four_of_twoRestartRealizedChain
      hfour hpersist hshadow)

end

end ProofProject
