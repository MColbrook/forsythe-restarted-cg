module

public import ProofProject.TwoRestartConcreteRemainderExtension
public import ProofProject.TwoRestartPhysicalRecoveryWeightedDivision
public import ProofProject.TwoRestartPhysicalCoreWeightedCoefficient
public import ProofProject.TwoRestartPhysicalFullLogCoefficient

@[expose] public section


/-!
# Unconditional realized remainder extension

The recovery, core, and external logarithmic defects now have concrete joint
analytic weighted coefficients. This module makes the three Type-valued
choices once and assembles the inverse-natural remainder extension.
The generic compatibility packager then supplies every local regularity,
uniform C¹, visibility, and orbit-tube field.
-/

namespace ProofProject

noncomputable section

namespace TwoRestartRealizedRegularHopfConfiguration

/-- Every realized regular configuration has the
concrete analytic remainder extension of its physical return. -/
noncomputable def concreteCurrentRemainderExtension
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    configuration.HasConcreteCurrentRemainderExtension := by
  let hA :=
    exists_twoRestartCurrentPhysicalRemainderA_weightedCoefficient
      configuration
  let coefficientA := Classical.choose hA
  have hA_spec := Classical.choose_spec hA
  let hCore :=
    exists_twoRestartCurrentPhysicalRemainderCore_weightedCoefficient_unconditional
      configuration
  let coefficientCore := Classical.choose hCore
  have hCore_spec := Classical.choose_spec hCore
  let hLog :=
    exists_twoRestartCurrentPhysicalFullLogMultiplier_weightedCoefficient_unconditional
      configuration.regular
  let coefficientLog := Classical.choose hLog
  have hLog_spec := Classical.choose_spec hLog
  exact configuration.hasConcreteCurrentRemainderExtension_of_coefficients
    coefficientA coefficientCore coefficientLog
      hA_spec.1 hCore_spec.1 hLog_spec.1
      hA_spec.2 hCore_spec.2 hLog_spec.2

/-- Every realized regular configuration supplies the
uniform local compatibility consumed by the selected chain. -/
theorem hasUniformLocalCompatibility_unconditional
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    configuration.HasUniformLocalCompatibility :=
  configuration.concreteCurrentRemainderExtension.hasUniformLocalCompatibility

end TwoRestartRealizedRegularHopfConfiguration

end

end ProofProject
