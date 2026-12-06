module

public import ProofProject.TwoRestartRegularConfiguration

@[expose] public section


namespace RestartedCG

open ProofProject
open scoped Topology BigOperators

/-- The exterior masses in physical coordinates. The logarithmic field is centred at their
positive equilibrium amplitudes. -/
noncomputable def hopfPeriodicMass {s : ℕ} (source : SpectralElevatableHopfConfiguration s)
    (q : ℝ) (z : Fin (s + 3) → ℝ) (g : Fin 2) : ℝ :=
  source.germ.amplitude q g * Real.exp (scalarHopfStatePhi z g)

/-- Arbitrarily small nonconstant periodic solutions of the exact
four-block field of the rescaled return at each retained Hopf configuration. -/
def hopfPeriodicOrbitStatement : Prop :=
  ∀ (s : ℕ) (configuration : TwoRestartRegularHopfConfiguration s) (ε : ℝ), 0 < ε →
    let source := configuration.source
    let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
    ∃ (q T : ℝ) (z : ℝ → Fin (s + 3) → ℝ),
      let a := fun t ↦ scalarHopfStateA (z t)
      let u := fun t ↦ scalarHopfStateU (z t)
      let B := fun t ↦ scalarHopfStateB (z t)
      let e := fun g t ↦ hopfPeriodicMass source q (z t) g
      q ∈ configuration.regularParameterSet ∧ dist q source.parameter < ε ∧ 0 < T ∧
      Function.Periodic z T ∧ (∀ g, Function.Periodic (e g) T) ∧
      a 0 ≠ a (T / 2) ∧
      (∀ t, dist (z t) z₀ < ε ∧
        dist (fun g ↦ e g t) (source.germ.amplitude source.parameter) < ε) ∧
      (∀ g t, 0 < e g t) ∧ ∀ t,
        HasDerivAt a (2 * (scalarHopfDelta source.germ.coreRoot q).eval (a t) / source.C0 * u t) t ∧
        HasDerivAt u (u t + source.germ.beta (q, a t) * u t ^ 2 +
          ∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q (a t) g * e g t) t ∧
        (∀ j, HasDerivAt (fun p ↦ B p j) (B t j + source.germ.qTwo (q, a t) j * u t ^ 2 +
          ∑ g : Fin 2, source.germ.tangent q (a t) g j * e g t) t) ∧
        (∀ h, HasDerivAt (e h) (e h t * (2 +
          scalarHopfEll source.germ.coreRoot source.germ.externalRoot source.C0 q (a t) h * u t +
          scalarHopfDApply source.restart_ge_two source.germ.coreRoot source.germ.externalRoot
            source.C0 q h (B t))) t)

end RestartedCG
