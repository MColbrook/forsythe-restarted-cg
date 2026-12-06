module

public import ProofProject.TwoRestartGenericExternalPhysicalColumn
public import ProofProject.TwoRestartPhysicalCoreWeightedDivision

@[expose] public section


/-!
# Unconditional cubic coefficient for the physical core remainder

The generic external-column calculation supplies the sole input left open by
the analytic weighted-division theorem. This module gives their composition
for the concrete remainder extension.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × State r) × ℝ))

/-- Every realized regular source has a joint analytic cubic coefficient for
the packed physical core defect. No persistence or compatibility assumption
is used: the external first columns come from the two-block return. -/
theorem exists_twoRestartCurrentPhysicalRemainderCore_weightedCoefficient_unconditional
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∃ coefficient : ScaledPoint r → CoreDisplacement r,
      AnalyticAt ℝ coefficient
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two configuration.source.parameter), 0) ∧
        ∀ᶠ pt in nhds
            ((configuration.source.parameter,
              configuration.source.germ.equilibrium
                configuration.source.restart_ge_two configuration.source.parameter), 0),
          twoRestartCurrentPhysicalScaledRemainderCore configuration pt =
            pt.2 ^ 3 • coefficient pt := by
  apply
    exists_twoRestartCurrentPhysicalRemainderCore_weightedCoefficient_of_fderiv_zero
      configuration
  apply
    twoRestartCurrentPhysicalRemainderCore_eventually_fderiv_zero_of_externalColumn
      configuration
  exact
    twoRestartCurrentParametricPhysicalReturn_externalColumn_eventually
      configuration.regular

end

end ProofProject
