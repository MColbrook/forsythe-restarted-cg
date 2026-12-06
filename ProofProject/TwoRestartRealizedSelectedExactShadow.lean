module

public import ProofProject.SpectralSelectedRegularExactShadow
public import ProofProject.TwoRestartRealizedAllRestartAssembly

@[expose] public section


/-!
# Selected exact shadows on the realized carrier

This module only transports the checked regular theorem across
the realized carrier. It keeps the uniform local-compatibility
construction as an explicit input.
-/

namespace ProofProject

noncomputable section

namespace TwoRestartRealizedRegularHopfConfiguration

/-- Uniform local compatibility for a realized carrier means exactly
uniform local compatibility of its underlying regular configuration. -/
abbrev HasUniformLocalCompatibility
    {r : ℕ} (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    Prop :=
  configuration.regular.HasUniformLocalCompatibility

/-- The checked regular selected-shadow theorem applies unchanged after
retaining the exact-return quadratic-jet realization in the carrier. -/
theorem exists_postHopfExactWeightShadow
    {r : ℕ} (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (hcompat : configuration.HasUniformLocalCompatibility) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
        configuration.source,
      periodic.orbitParameter ∈ configuration.regular.regularParameterSet ∧
      0 < periodic.orbitTimeScale ∧
      Nonempty (SpectralPostHopfExactWeightShadow periodic) := by
  simpa [TwoRestartRealizedRegularHopfConfiguration.source] using
    configuration.regular.exists_postHopfExactWeightShadow hcompat

end TwoRestartRealizedRegularHopfConfiguration

/-- Universal local compatibility on the realized carrier supplies
the selected exact-shadow interface used by the realized induction. -/
theorem twoRestartRealizedRegularSelectedPostHopfExactWeightShadow
    (hcompat : ∀ r : ℕ, 4 ≤ r →
      (configuration : TwoRestartRealizedRegularHopfConfiguration r) →
        configuration.HasUniformLocalCompatibility) :
    TwoRestartRealizedRegularSelectedPostHopfExactWeightShadowTheorem := by
  intro r hr configuration
  obtain ⟨periodic, _hregular, htime, hshadow⟩ :=
    configuration.exists_postHopfExactWeightShadow
      (hcompat r hr configuration)
  exact ⟨periodic, htime, hshadow⟩

end

end ProofProject
