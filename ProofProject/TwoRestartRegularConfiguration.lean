module

public import ProofProject.TwoRestartCoprimeNeighborhood
public import ProofProject.SpectralVisibleHopfShootingBranchLocalized

@[expose] public section


/-!
# Regular Hopf configurations for the rescaled return
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

/-- A Hopf configuration on the regular normalized locus at its retained parameter. -/
structure TwoRestartRegularHopfConfiguration (r : ℕ) where
  source : SpectralElevatableHopfConfiguration r
  phase_coprime : IsCoprime (source.P source.parameter)
    (source.Q source.parameter)
  P_eval_zero_ne : (source.P source.parameter).eval 0 ≠ 0
  Q_eval_zero_ne : (source.Q source.parameter).eval 0 ≠ 0

/-- The complete regular parameter collar attached to the configuration. -/
def TwoRestartRegularHopfConfiguration.regularParameterSet
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    Set ℝ :=
  {q | q ∈ configuration.source.parameterDomain ∧
    IsCoprime (configuration.source.P q) (configuration.source.Q q) ∧
    (configuration.source.P q).eval 0 ≠ 0 ∧
      (configuration.source.Q q).eval 0 ≠ 0}

theorem TwoRestartRegularHopfConfiguration.regularParameterSet_mem_nhds
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    configuration.regularParameterSet ∈
      nhds configuration.source.parameter :=
  configuration.source.twoRestartRegularParameterSet_mem_nhds
    configuration.phase_coprime configuration.P_eval_zero_ne
      configuration.Q_eval_zero_ne

/-- Periodic orbit can select a positive-time nonconstant orbit whose displaced
parameter remains on the complete regular locus. -/
theorem TwoRestartRegularHopfConfiguration.exists_regularPeriodicProfile
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
        configuration.source,
      configuration.source.parameter +
          (periodic.branch.unknown periodic.amplitude).1.1 ∈
            configuration.regularParameterSet ∧
        0 < (periodic.branch.unknown periodic.amplitude).1.2 := by
  obtain ⟨periodic, hregular, htime, _horbit⟩ :=
    configuration.source.exists_nonconstantCenteredPeriodicProfile_in_tube
      configuration.regularParameterSet_mem_nhds
      (V := Set.univ) univ_mem
  exact ⟨periodic, hregular, htime⟩

/-- The regular branch can be selected while its entire physical orbit
remains in any prescribed state neighbourhood. This is the form consumed by
the fixed chart tube. -/
theorem TwoRestartRegularHopfConfiguration.exists_regularPeriodicProfile_in_tube
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    {V : Set (Fin (r + 3) → ℝ)}
    (hV : V ∈ nhds
      (configuration.source.germ.equilibrium
        configuration.source.restart_ge_two
        configuration.source.parameter)) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
        configuration.source,
      configuration.source.parameter +
          (periodic.branch.unknown periodic.amplitude).1.1 ∈
            configuration.regularParameterSet ∧
      0 < (periodic.branch.unknown periodic.amplitude).1.2 ∧
      ∀ t : ℝ,
        configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              (configuration.source.parameter +
                (periodic.branch.unknown periodic.amplitude).1.1) +
            periodicUnitCurveExtension
              (periodic.branch.picardProfile periodic.amplitude) t ∈ V :=
  configuration.source.exists_nonconstantCenteredPeriodicProfile_in_tube
    configuration.regularParameterSet_mem_nhds hV

/-- The three phase-data projections of the certified restart-four
source. The explicit proof decomposition is confined here so regularity arguments do not depend on reduction through certificate proofs. -/
theorem restartFourSpectral_phaseData
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourSpectralElevatableHopfConfiguration
      d hd halphaInterior
    source.parameter = d.qStar ∧
      source.P = (fun _ ↦ restartFourP) ∧ source.Q = restartFourQ := by
  -- The shared constructor uses proof elimination to build a Type-valued
  -- carrier.  Its data projections must not depend on those opaque proofs.
  -- Rewrite the eliminators explicitly, without changing the constructor.
  have and_rec_eq {p q : Prop}
      (f : p → q → SpectralElevatableHopfConfiguration 4)
      (h : p ∧ q) : And.rec f h = f h.1 h.2 := by
    cases h
    rfl
  unfold IsRestartFourAlgebraicHopfCertificate at hd
  rcases hd with ⟨hminus, hrest⟩
  simp [restartFourSpectralElevatableHopfConfiguration, and_rec_eq]

/-- The certified restart-four scalar family lies on the complete regular
carrier. -/
def restartFourTwoRestartRegularHopfConfiguration
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    TwoRestartRegularHopfConfiguration 4 := by
  let source := restartFourSpectralElevatableHopfConfiguration
    d hd halphaInterior
  have hphase := restartFourSpectral_phaseData d hd halphaInterior
  refine
    { source := source
      phase_coprime := ?_
      P_eval_zero_ne := ?_
      Q_eval_zero_ne := ?_ }
  · rw [hphase.2.1, hphase.1, hphase.2.2]
    exact restartFourCertifiedPhase_coprime d hd
  · rw [hphase.2.1, hphase.1]
    exact (restartFourCertifiedPhase_eval_zero_ne d hd).1
  · rw [hphase.2.2, hphase.1]
    exact (restartFourCertifiedPhase_eval_zero_ne d hd).2

/-- A one-step elevation together with the retained regularity of its
actual target. -/
structure TwoRestartRegularHopfOneStep {r : ℕ}
    (configuration : TwoRestartRegularHopfConfiguration r) where
  step : SpectralElevatableHopfOneStep configuration.source
  target_phase_coprime : IsCoprime
    (step.target.P step.target.parameter)
    (step.target.Q step.target.parameter)
  target_P_eval_zero_ne : (step.target.P step.target.parameter).eval 0 ≠ 0
  target_Q_eval_zero_ne : (step.target.Q step.target.parameter).eval 0 ≠ 0

/-- The regular target, retaining the full successor. -/
def TwoRestartRegularHopfOneStep.target
    {r : ℕ} {configuration : TwoRestartRegularHopfConfiguration r}
    (elevation : TwoRestartRegularHopfOneStep configuration) :
    TwoRestartRegularHopfConfiguration (r + 1) where
  source := elevation.step.target
  phase_coprime := elevation.target_phase_coprime
  P_eval_zero_ne := elevation.target_P_eval_zero_ne
  Q_eval_zero_ne := elevation.target_Q_eval_zero_ne

/-- The exact strengthened persistence interface consumed by the
regular configuration induction. -/
abbrev TwoRestartRegularHopfOneStepPersistence : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    (configuration : TwoRestartRegularHopfConfiguration r) →
      Nonempty (TwoRestartRegularHopfOneStep configuration)

end

end ProofProject
