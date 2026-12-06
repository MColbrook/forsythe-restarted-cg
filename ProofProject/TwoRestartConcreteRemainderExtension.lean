module

public import ProofProject.TwoRestartPhysicalRemainderExact

@[expose] public section


/-!
# Concrete analytic extension of the remainder

This module turns the three analytic weighted quotient laws into the exact
inverse-natural remainder extension consumed by the uniform compatibility
packager. Positivity of the physical external multiplier is derived, rather
than assumed: a positive incoming external mass and a positive decoded
returned mass, together with the exact coordinate factorization, force the
multiplier to be positive.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ScaledPoint" => (fun r : ℕ ↦ ((ℝ × State r) × ℝ))

/-- Punctured regularity forces positivity of the physical external
multiplier. This is the sign bridge needed to take its real logarithm. -/
theorem twoRestartCurrentPhysicalExternalMultiplier_pos_of_outputRegular
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (x : ScaledPoint r) (ht : x.2 ≠ 0)
    (hamp : ∀ g : Fin 2, 0 < configuration.source.germ.amplitude x.1.1 g)
    (houtput : TwoRestartCurrentOutputRegularData configuration.source
      configuration.phase_coprime x.1.1
        (twoRestartCurrentRealScaledReturnedWeight configuration x)) :
    ∀ g : Fin 2,
      0 < twoRestartCurrentPhysicalExternalMultiplier
        configuration.source configuration.phase_coprime x.1.1
          (twoRestartCurrentRealPhysicalScaleState
            configuration.source x.1.1 x.2 x.1.2) g := by
  intro g
  let input := twoRestartCurrentRealPhysicalScaleState
    configuration.source x.1.1 x.2 x.1.2
  have hinput : 0 < scalarHopfStatePhi input g := by
    simp only [input, twoRestartCurrentRealPhysicalScaleState,
      scalarHopfStatePhi_stateJoin]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero ht) (hamp g)) (Real.exp_pos _)
  have hreturned : 0 < scalarHopfStatePhi
      (twoRestartCurrentIntrinsicPhysicalReturn configuration.source
        configuration.phase_coprime x.1.1 input) g := by
    simpa only [twoRestartCurrentIntrinsicPhysicalReturn,
      twoRestartCurrentRealScaledReturnedWeight,
      twoRestartCurrentRealScaledInputWeight, input] using
        houtput.decoded_external_pos g
  rw [twoRestartCurrentIntrinsicPhysicalReturn_external_factor] at hreturned
  exact pos_of_mul_pos_right hreturned hinput.le

/-- Exact extension constructor. Its premises are precisely
the three analytic weighted coefficients produced by the recovery, core, and
full-log division modules. -/
noncomputable def TwoRestartRealizedRegularHopfConfiguration.hasConcreteCurrentRemainderExtension_of_coefficients
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r)
    (coefficientA : ScaledPoint r → ℝ)
    (coefficientCore : ScaledPoint r → CoreDisplacement r)
    (coefficientLog : ScaledPoint r → Fin 2 → ℝ)
    (hAanalytic : AnalyticAt ℝ coefficientA
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0))
    (hCoreAnalytic : AnalyticAt ℝ coefficientCore
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0))
    (hLogAnalytic : AnalyticAt ℝ coefficientLog
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0))
    (hAeq : ∀ᶠ pt in nhds
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0),
      twoRestartCurrentPhysicalScaledRemainderA configuration pt =
        pt.2 ^ 2 * coefficientA pt)
    (hCoreEq : ∀ᶠ pt in nhds
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0),
      twoRestartCurrentPhysicalScaledRemainderCore configuration pt =
        pt.2 ^ 3 • coefficientCore pt)
    (hLogEq : ∀ᶠ pt in nhds
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two configuration.source.parameter), 0),
      ∀ g : Fin 2,
        twoRestartCurrentPhysicalScaledFullLogMultiplierRemainder
            configuration.regular g pt =
          pt.2 ^ 2 * coefficientLog pt g) :
    configuration.HasConcreteCurrentRemainderExtension := by
  let hexists :=
    exists_twoRestartCurrentPhysicalRemainder_analyticExtension_of_coefficients
      configuration coefficientA coefficientCore coefficientLog
        hAanalytic hCoreAnalytic hLogAnalytic hAeq hCoreEq hLogEq
  let extension : ScaledPoint r → State r := Classical.choose hexists
  have hextensionSpec := Classical.choose_spec hexists
  have hextensionAnalytic := hextensionSpec.1
  have hextension := hextensionSpec.2
  refine
    { extension := extension
      extension_analyticAt := hextensionAnalytic
      eventually_eq_invNat := ?_ }
  have hregular :=
    twoRestartCurrentRegularData_eventually_realScaled
      configuration.regular
  filter_upwards [hextension, hregular] with pt hrelations hregularPt
  intro n hn ht
  rcases pt with ⟨⟨q, z⟩, t⟩
  dsimp only at ht ⊢
  subst t
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := by
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  have hdata := hregularPt hn0
  have hmul :=
    twoRestartCurrentPhysicalExternalMultiplier_pos_of_outputRegular
      configuration.regular ((q, z), (n : ℝ)⁻¹) hn0
        hdata.2.1 hdata.2.2.2
  exact
    twoRestartCurrentExactLogRescaledRemainder_eq_extension_of_relations
      configuration extension q hn z hdata.2.1 hmul
        hrelations.1 hrelations.2.1 hrelations.2.2

end

end ProofProject
