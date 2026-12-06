module

public import ProofProject.RestartFourParametricElevationRoots
public import ProofProject.RestartFourAnalyticHopfFamilySeed
public import ProofProject.OneStepScalarPhasePositivity
public import ProofProject.SharpClassificationAssembly

@[expose] public section


/-!
# Transverse Hopf configurations at arbitrary restart length

The fixed-parameter `PositiveScalarPhaseConfiguration` is enough for the
scalar positivity induction, but not for the degree elevation: one must retain the
analytic polynomial family, the two neutral external roots, and the visible
transverse Hopf family. This module gives exactly those data and records
the two remaining generic interfaces:

* one-step persistence, with the elevated polynomial germs identified
 literally; and
* realization by a centred exact two-block periodic shadow whose spectrum is
 the configuration's core spectrum followed by its two external nodes.

The final adapters feed these interfaces directly into the checked
configuration-chain assembly theorem. No completed shadow is assumedto
the scalar configuration itself.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-- Polynomial evaluation with the family parameter and evaluation point
kept jointly visible. -/
def parameterizedPolynomialEval
    (P : ℝ → ℝ[X]) (qt : ℝ × ℝ) : ℝ :=
  (P qt.1).eval qt.2

/-- The carrier for successive degree elevations.

`phase` is the selected positive equality-sheet phase. `P` and `Q` retain
the analytic parameter germ from which the next root-continuation step is
formed. The two external roots lie on the opposite sheet and are simple.
Finally, `hopfFamily` retains the actual analytic leading field and its
visible simple transverse Hopf data in the natural state dimension `r+3`.
-/
structure ElevatableTransverseHopfConfiguration (r : ℕ) where
  restart_ge_four : 4 ≤ r
  parameter : ℝ
  P : ℝ → ℝ[X]
  Q : ℝ → ℝ[X]
  C0 : ℝ
  phase : PositiveScalarPhaseConfiguration r
  phase_P : phase.factor.P = P parameter
  phase_Q : phase.factor.Q = Q parameter
  phase_C0 : phase.factor.C0 = C0
  evalP_analyticAt : ∀ t : ℝ,
    AnalyticAt ℝ (parameterizedPolynomialEval P) (parameter, t)
  evalQ_analyticAt : ∀ t : ℝ,
    AnalyticAt ℝ (parameterizedPolynomialEval Q) (parameter, t)
  recovery : ℝ → ℝ
  recovery_analyticAt : AnalyticAt ℝ recovery parameter
  phase_recovery : phase.recovery = recovery parameter
  externalRoot : Fin 2 → ℝ
  external_sheet : ∀ g,
    (P parameter).eval (externalRoot g) *
        (Q parameter).eval (externalRoot g) = -C0
  external_simple : ∀ g,
    deriv (fun t ↦
      (P parameter).eval t * (Q parameter).eval t) (externalRoot g) ≠ 0
  external_injective : Function.Injective externalRoot
  core_external_ne : ∀ i g,
    phase.factor.coreRoot phase.degree_ge_two i ≠ externalRoot g
  hopfFamily : AnalyticVisibleHopfFamilySeed (r + 3)
  hopf_parameter : hopfFamily.parameter = parameter
  hopf_visible_recovery : hopfFamily.linearData.visibleIndex = 0
  equilibrium_recovery :
    hopfFamily.equilibrium hopfFamily.parameter 0 = phase.recovery

/-- The selected core nodes followed by the two neutral external nodes. -/
def ElevatableTransverseHopfConfiguration.uncastSpectrum
    {r : ℕ} (data : ElevatableTransverseHopfConfiguration r) :
    Fin ((r + 2) + 2) → ℝ :=
  Fin.append
    (data.phase.factor.coreRoot data.phase.degree_ge_two)
    data.externalRoot

/-- The same spectrum with the target counterexample cardinality `r+4`. -/
def ElevatableTransverseHopfConfiguration.spectrum
    {r : ℕ} (data : ElevatableTransverseHopfConfiguration r) :
    Fin (r + 4) → ℝ :=
  data.uncastSpectrum ∘ Fin.cast (by omega)

theorem ScalarEqualityFactorConfiguration.coreRoot_product_eq
    {r : ℕ} (data : ScalarEqualityFactorConfiguration r)
    (hr : 2 ≤ r) (i : Fin (r + 2)) :
    data.P.eval (data.coreRoot hr i) *
        data.Q.eval (data.coreRoot hr i) = data.C0 := by
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  exact data.root_eq (Fin.cast split (Fin.castAdd (r - 2) i))

theorem ElevatableTransverseHopfConfiguration.uncastSpectrum_injective
    {r : ℕ} (data : ElevatableTransverseHopfConfiguration r) :
    Function.Injective data.uncastSpectrum := by
  unfold ElevatableTransverseHopfConfiguration.uncastSpectrum
  rw [Fin.append_injective_iff]
  exact ⟨data.phase.factor.coreRoot_injective data.phase.degree_ge_two,
    data.external_injective, data.core_external_ne⟩

theorem ElevatableTransverseHopfConfiguration.spectrum_injective
    {r : ℕ} (data : ElevatableTransverseHopfConfiguration r) :
    Function.Injective data.spectrum :=
  data.uncastSpectrum_injective.comp (Fin.cast_injective _)

/-! ## The certified restart-four base configuration -/

theorem restartFourExternalIndex_injective :
    Function.Injective restartFourExternalIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [restartFourExternalIndex] at hij ⊢

/-- The specified restart-four certificate supplies the richer configuration,
not merely its fixed scalar phase. -/
def restartFourElevatableTransverseHopfConfiguration
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ElevatableTransverseHopfConfiguration 4 := by
  have hd' := hd
  rcases hd with
    ⟨hminusAnalytic, hplusAnalytic, halphaAnalytic,
      hamplitudeAnalytic, htangentAnalytic, hall, hqStar,
      hleftMargin, hrightMargin, hunique, htrace, hconstant,
      homegaLower, homegaUpper, hcrossing, hvisible⟩
  obtain ⟨hminus, hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _htangent, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hall d.qStar hqStar
  let factor := restartFourScalarEqualityFactorConfigurationAt
    d d.qStar hminus
  let phase : PositiveScalarPhaseConfiguration 4 :=
    { factor := factor
      degree_ge_two := by omega
      recovery := d.alpha d.qStar
      phaseP_pos := by
        intro i
        rw [show factor.phaseWeightP (by omega)
              (d.alpha d.qStar) i =
              restartFourWeightP d d.qStar (d.alpha d.qStar) i by
          exact restartFourScalarEqualityFactorConfigurationAt_phaseWeightP
            d d.qStar (d.alpha d.qStar) hminus i]
        exact (by positivity : 0 < (1 / (2 : ℝ) ^ 19)).trans
          (_hweights i).1
      phaseQ_pos := by
        intro i
        rw [show factor.phaseWeightQ (by omega)
              (d.alpha d.qStar) i =
              restartFourWeightQ d d.qStar (d.alpha d.qStar) i by
          exact restartFourScalarEqualityFactorConfigurationAt_phaseWeightQ
            d d.qStar (d.alpha d.qStar) hminus i]
        exact (by positivity : 0 < (1 / (2 : ℝ) ^ 19)).trans
          (_hweights i).2.1 }
  have hplusFactor : restartFourP * restartFourQ d.qStar + C restartFourC =
      ∏ i : Fin 8, (X - C (d.plusRoots d.qStar i)) := by
    simpa [restartFourFplus] using hplus.2
  have hextSheet (g : Fin 2) :
      restartFourP.eval (restartFourExternalRoot d d.qStar g) *
          (restartFourQ d.qStar).eval
            (restartFourExternalRoot d d.qStar g) = -restartFourC := by
    exact eval_mul_eq_neg_C_of_ordered_add_factorization
      hplusFactor (restartFourExternalIndex g)
  have hextSimple (g : Fin 2) :
      deriv (fun t ↦ restartFourP.eval t *
        (restartFourQ d.qStar).eval t)
          (restartFourExternalRoot d d.qStar g) ≠ 0 := by
    exact deriv_eval_mul_ne_zero_of_ordered_add_factorization
      hplus.1.injective hplusFactor (restartFourExternalIndex g)
  have hextInjective : Function.Injective
      (restartFourExternalRoot d d.qStar) := by
    exact hplus.1.injective.comp restartFourExternalIndex_injective
  have hphaseP : phase.factor.P = restartFourP := by
    rfl
  have hphaseQ : phase.factor.Q = restartFourQ d.qStar := by
    rfl
  have hphaseC0 : phase.factor.C0 = restartFourC := by
    rfl
  have hphaseRecovery : phase.recovery = d.alpha d.qStar := by
    rfl
  have hcross (i : Fin 6) (g : Fin 2) :
      phase.factor.coreRoot phase.degree_ge_two i ≠
        restartFourExternalRoot d d.qStar g := by
    intro heq
    have hcore := phase.factor.coreRoot_product_eq
      phase.degree_ge_two i
    have hext := hextSheet g
    rw [hphaseP, hphaseQ, hphaseC0, heq] at hcore
    have hCpos : 0 < restartFourC := by
      rw [← hphaseC0]
      exact phase.factor.C0_pos
    linarith
  exact
    { restart_ge_four := by omega
      parameter := d.qStar
      P := fun _ ↦ restartFourP
      Q := restartFourQ
      C0 := restartFourC
      phase := phase
      phase_P := hphaseP
      phase_Q := hphaseQ
      phase_C0 := hphaseC0
      evalP_analyticAt := by
        intro t
        have hfun :
            parameterizedPolynomialEval (fun _ : ℝ ↦ restartFourP) =
              restartFourParametricEvalP := by
          funext qt
          exact (restartFourParametricEvalP_eq qt.1 qt.2).symm
        rw [hfun]
        exact restartFourParametricEvalP_analyticAt d.qStar t
      evalQ_analyticAt := by
        intro t
        have hfun : parameterizedPolynomialEval restartFourQ =
            restartFourParametricEvalQ := by
          funext qt
          exact (restartFourParametricEvalQ_eq qt.1 qt.2).symm
        rw [hfun]
        exact restartFourParametricEvalQ_analyticAt d.qStar t
      recovery := d.alpha
      recovery_analyticAt := halphaAnalytic d.qStar hqStar
      phase_recovery := hphaseRecovery
      externalRoot := restartFourExternalRoot d d.qStar
      external_sheet := hextSheet
      external_simple := hextSimple
      external_injective := hextInjective
      core_external_ne := hcross
      hopfFamily := restartFourAnalyticVisibleHopfFamilySeed d hd'
      hopf_parameter := rfl
      hopf_visible_recovery := rfl
      equilibrium_recovery := by
        simp [restartFourAnalyticVisibleHopfFamilySeed,
          restartFourLeadingEquilibrium, hphaseRecovery] }

/-- Existential form convenient when consuming the specified certificate. -/
theorem RestartFourAlgebraicHopfCertificate.nonempty_elevatableConfiguration
    (hcertificate : RestartFourAlgebraicHopfCertificate) :
    Nonempty (ElevatableTransverseHopfConfiguration 4) := by
  rcases hcertificate with ⟨d, hd⟩
  exact ⟨restartFourElevatableTransverseHopfConfiguration d hd⟩

/-! ## Exact one-step persistence boundary -/

/-- A successor is a degree elevation polynomial
germs at one fixed positive distance. Positivity, external-root
continuation, and transverse Hopf persistence are retained in `target`
itself; the two germ equalities prevent an unrelated Hopf family from being
used as the successor. -/
structure ElevatableTransverseHopfOneStep
    {r : ℕ} (source : ElevatableTransverseHopfConfiguration r) where
  target : ElevatableTransverseHopfConfiguration (r + 1)
  distance : ℝ
  distance_pos : 0 < distance
  P_eventuallyEq : target.P =ᶠ[nhds target.parameter]
    fun q ↦ oneStepElevatedP distance (source.P q)
  Q_eventuallyEq : target.Q =ᶠ[nhds target.parameter]
    fun q ↦ oneStepElevatedQ distance (source.Q q)
  C0_eq : target.C0 = oneStepElevatedC distance source.C0

/-- The precise remaining theorem: every retained positive
transverse Hopf configuration has a positive transverse Hopf
successor. -/
abbrev ElevatableTransverseHopfOneStepPersistence : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    (source : ElevatableTransverseHopfConfiguration r) →
      Nonempty (ElevatableTransverseHopfOneStep source)

/-- Forget the proof of polynomial elevation only after it has been
checked, yielding exactly the one-step function consumed by the abstract
configuration-chain assembly. -/
def elevatableTransverseHopfConfiguration_oneStepElevation
    (hpersist : ElevatableTransverseHopfOneStepPersistence) :
    ForsytheConfigurationOneStepElevation
      ElevatableTransverseHopfConfiguration := by
  intro r hr source
  exact (Classical.choice (hpersist r hr source)).target

/-! ## Exact realization boundary -/

/-- Output attached to a retained configuration. The spectrum
identity is the essential compatibility condition: it says the exact shadow
uses this configuration's `r+2` core nodes and its two neutral external
nodes, not an unrelated periodic orbit. -/
structure ElevatableTransverseHopfShadowRealization
    {r : ℕ} (configuration : ElevatableTransverseHopfConfiguration r) where
  shadow : CenteredCanonicalPeriodicShadow r
  spectrum_eq : shadow.lam = configuration.spectrum

abbrev ElevatableTransverseHopfShadowRealizationTheorem : Type :=
  ∀ r : ℕ, 4 ≤ r →
    (configuration : ElevatableTransverseHopfConfiguration r) →
      ElevatableTransverseHopfShadowRealization configuration

/-- Forget only the spectrum-identification proof after realization, yielding
the exact abstract shadow interface. -/
def elevatableTransverseHopfConfiguration_shadowRealization
    (hrealize : ElevatableTransverseHopfShadowRealizationTheorem) :
    ForsytheConfigurationShadowRealization
      ElevatableTransverseHopfConfiguration := by
  intro r hr configuration
  exact (hrealize r hr configuration).shadow

/-- Diagonal counterexample assembly from the configuration boundary. -/
theorem hasDiagonalForsytheCounterexample_all_ge_four_of_elevatableConfiguration
    (hfour : ElevatableTransverseHopfConfiguration 4)
    (hpersist : ElevatableTransverseHopfOneStepPersistence)
    (hrealize : ElevatableTransverseHopfShadowRealizationTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s :=
  hasDiagonalForsytheCounterexample_all_ge_four_of_configuration_chain
    hfour
    (elevatableTransverseHopfConfiguration_oneStepElevation hpersist)
    (elevatableTransverseHopfConfiguration_shadowRealization hrealize)

/-- The same boundary closes the configured non-diagonal statement. -/
theorem counterexamples_restartLengthAtLeastFour_of_elevatableConfiguration
    (hfour : ElevatableTransverseHopfConfiguration 4)
    (hpersist : ElevatableTransverseHopfOneStepPersistence)
    (hrealize : ElevatableTransverseHopfShadowRealizationTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s :=
  counterexamples_restartLengthAtLeastFour_of_diagonal
    (hasDiagonalForsytheCounterexample_all_ge_four_of_elevatableConfiguration
      hfour hpersist hrealize)

/-- The algebraic certificate supplies the restart-four base in the
preceding adapter. The other inputs are one-step persistence and
realization. -/
theorem counterexamples_restartLengthAtLeastFour_of_certificate_persistence_realization
    (hcertificate : RestartFourAlgebraicHopfCertificate)
    (hpersist : ElevatableTransverseHopfOneStepPersistence)
    (hrealize : ElevatableTransverseHopfShadowRealizationTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s := by
  rcases hcertificate.nonempty_elevatableConfiguration with ⟨hfour⟩
  exact counterexamples_restartLengthAtLeastFour_of_elevatableConfiguration
    hfour hpersist hrealize

end

end ProofProject
