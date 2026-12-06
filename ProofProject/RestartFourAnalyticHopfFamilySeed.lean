module

public import ProofProject.RestartFourLeadingFamilyAnalyticity

@[expose] public section


/-!
# The certified restart-four analytic Hopf family

The pointwise nonlinear seed is not quite enough for a shooting argument:
the parameter, equilibrium curve, and vector field must be retained jointly.
This module gives those data for the actual restart-four leading family.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- A parameter-dependent analytic vector field near a visible transverse
Hopf point, together with a local equilibrium curve and the exact state
derivative at the selected parameter. -/
structure AnalyticVisibleHopfFamilySeed (n : ℕ) where
  field : ℝ × (Fin n → ℝ) → (Fin n → ℝ)
  equilibrium : ℝ → (Fin n → ℝ)
  parameter : ℝ
  linearData : VisibleTransverseHopfLinearData n
  field_analyticAt : AnalyticAt ℝ field (parameter, equilibrium parameter)
  equilibrium_analyticAt : AnalyticAt ℝ equilibrium parameter
  equilibrium_zero : ∀ᶠ q in nhds parameter,
    field (q, equilibrium q) = 0
  hasFDerivAt_state : HasFDerivAt (fun z ↦ field (parameter, z))
    ((linearData.linearization).toLin').toContinuousLinearMap
    (equilibrium parameter)

/-- The specified endpoint margins put the selected Hopf parameter in the
interior of the interval on which all algebraic identities are certified. -/
theorem restartFour_eventually_parameter_mem
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ q in nhds d.qStar, q ∈ restartFourQInterval := by
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, _hall, _hqStar,
    hleftMargin, hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  have hleft :
      (-1851888497035 / 1000000000000 : ℝ) < d.qStar := by
    have hpow : 0 < 1 / (2 : ℝ) ^ 41 := by positivity
    linarith
  have hright :
      d.qStar < (-1851888497033 / 1000000000000 : ℝ) := by
    have hpow : 0 < 1 / (2 : ℝ) ^ 41 := by positivity
    linarith
  filter_upwards [Ioo_mem_nhds hleft hright] with q hq
  exact ⟨hq.1.le, hq.2.le⟩

/-- The critical equilibrium is analytic in the selected parameter. -/
theorem restartFourLeadingEquilibrium_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourLeadingEquilibrium d) d.qStar := by
  have hd' := hd
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  obtain ⟨_hminus, _hplus, _hfactor, halphaMem, _hcritical,
    _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
    _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
    _hderivLower, _hderivUpper⟩ := hall d.qStar hqStar
  have hreg := restartFourLeadingFamilyCoefficientAnalyticity_of_certificate
    hd'
  have halpha : AnalyticAt ℝ d.alpha d.qStar :=
    halphaAnalytic d.qStar hqStar
  have hpair : AnalyticAt ℝ
      (fun q : ℝ ↦ (q, d.alpha q)) d.qStar :=
    analyticAt_id.prod halpha
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun q : ℝ ↦ d.amplitude q g) d.qStar := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ d.amplitude qa.1 g) ∘
        fun q : ℝ ↦ (q, d.alpha q)) d.qStar
    exact (hreg.amplitude g).comp
      (f := fun q : ℝ ↦ (q, d.alpha q)) hpair
  have htangent (g : Fin 2) (j : Fin 3) : AnalyticAt ℝ
      (fun q : ℝ ↦ d.tangent q (d.alpha q) g j) d.qStar := by
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2 g j) ∘
        fun q : ℝ ↦ (q, d.alpha q)) d.qStar
    exact (hreg.tangent g j).comp
      (f := fun q : ℝ ↦ (q, d.alpha q)) hpair
  have hcriticalB (j : Fin 3) : AnalyticAt ℝ
      (fun q : ℝ ↦ restartFourCriticalB d q j) d.qStar := by
    simp only [restartFourCriticalB, Fin.sum_univ_two]
    change AnalyticAt ℝ
      (fun q : ℝ ↦
        -(d.amplitude q 0 * d.tangent q (d.alpha q) 0 j +
          d.amplitude q 1 * d.tangent q (d.alpha q) 1 j)) d.qStar
    exact (((hamp 0).mul (htangent 0 j)).add
      ((hamp 1).mul (htangent 1 j))).neg
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourLeadingEquilibrium] using halpha
  · simpa [restartFourLeadingEquilibrium] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) d.qStar)
  · simpa [restartFourLeadingEquilibrium] using hcriticalB 0
  · simpa [restartFourLeadingEquilibrium] using hcriticalB 1
  · simpa [restartFourLeadingEquilibrium] using hcriticalB 2
  · simpa [restartFourLeadingEquilibrium] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) d.qStar)
  · simpa [restartFourLeadingEquilibrium] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) d.qStar)

/-- The exact leading family vanishes along its critical equilibrium curve
throughout a neighbourhood of the selected Hopf parameter. -/
theorem restartFourLeadingFamily_eventually_equilibrium_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ q in nhds d.qStar,
      restartFourLeadingFamily d
        (q, restartFourLeadingEquilibrium d q) = 0 := by
  have hd' := hd
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, _hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  filter_upwards [restartFour_eventually_parameter_mem hd'] with q hq
  obtain ⟨_hminus, _hplus, _hfactor, _halphaMem, hcritical,
    _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
    _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
    _hderivLower, _hderivUpper⟩ := hall q hq
  simpa only [restartFourLeadingFamily] using
    (restartFourLeadingField_equilibrium
      (beta := fun _ ↦ 0) (qTwo := fun _ _ ↦ 0) hcritical)

/-- Every specified restart-four certificate supplies the full analytic family
seed consumed by the finite-dimensional Hopf/shooting construction. -/
def restartFourAnalyticVisibleHopfFamilySeed
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticVisibleHopfFamilySeed 7 where
  field := restartFourLeadingFamily d
  equilibrium := restartFourLeadingEquilibrium d
  parameter := d.qStar
  linearData := restartFourVisibleTransverseHopfLinearData d hd
  field_analyticAt := restartFourLeadingFamily_analyticAt hd
  equilibrium_analyticAt := restartFourLeadingEquilibrium_analyticAt hd
  equilibrium_zero := restartFourLeadingFamily_eventually_equilibrium_zero hd
  hasFDerivAt_state := by
    simpa only [restartFourLeadingFamily,
      restartFourVisibleTransverseHopfLinearData] using
      restartFourLeadingField_zeroQuadratic_hasFDerivAt hd

end

end ProofProject
