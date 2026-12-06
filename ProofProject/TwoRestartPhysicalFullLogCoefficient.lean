module

public import ProofProject.TwoRestartCurrentParametricExternalMultiplierJet
public import ProofProject.TwoRestartPhysicalFullLogWeightedOrderCollar
public import ProofProject.TwoRestartPhysicalFullLogDivision

@[expose] public section


/-!
# Unconditional full-log weighted coefficient

The concrete nonlinear coefficient chart supplies the moving fixed-sheet
multiplier jet. The generic collar and Hadamard-division modules then give
the analytic quadratic coefficient required by the final extension.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × State r) × ℝ))

/-- Both external logarithmic defects admit one joint analytic
quadratic coefficient, with no remaining realization premise. -/
theorem exists_twoRestartCurrentPhysicalFullLogMultiplier_weightedCoefficient_unconditional
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∃ coefficient : ScaledPoint r → Fin 2 → ℝ,
      AnalyticAt ℝ coefficient
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two configuration.source.parameter), 0) ∧
        ∀ᶠ pt in nhds
            ((configuration.source.parameter,
              configuration.source.germ.equilibrium
                configuration.source.restart_ge_two configuration.source.parameter), 0),
          ∀ g : Fin 2,
            twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
                configuration g pt =
              pt.2 ^ 2 * coefficient pt g := by
  have hjet :=
    twoRestartCurrentPhysicalExternalMultiplier_fixedSheet_eventually_jet
      configuration
  apply
    exists_twoRestartCurrentPhysicalFullLogMultiplier_weightedCoefficient
      configuration
  · filter_upwards [hjet] with qa hqa
    exact fun g ↦ (hqa g).1
  · exact
      twoRestartCurrentPhysicalFullLogMultiplierRemainder_weightedOrder_eventually_of_fixedSheetJet
        configuration hjet

end

end ProofProject
