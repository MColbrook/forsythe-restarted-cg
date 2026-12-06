module

public import ProofProject.RestartFourLocalRealHopfEigenpairBranch
public import ProofProject.RestartFourCenteredStateFamily
public import ProofProject.RestartFourHopfCrossingBridge
public import ProofProject.ShiftedHopfCrossingDerivative
public import ProofProject.VisibleTransverseHopfLinearData

@[expose] public section


/-!
# The varying real Hopf pair for the actual centered restart-four field

The algebraic bordered branch is specialized here to the state derivative
of the globally centered shooting field.  The specified characteristic
factorization then identifies its real spectral derivative with the
certified crossing speed.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- State-derivative family of the actual globally centered restart-four
field used in the shooting construction. -/
def restartFourGlobalCenteredStateOperatorFamily
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ℝ → (RestartFourState →L[ℝ] RestartFourState) :=
  parameterizedStateFDeriv
    (globalCenteredAnalyticHopfField
      (restartFourAnalyticVisibleHopfFamilySeed d hd))

/-- The shifted certified scalar-Jacobian family has the specified
characteristic factorization throughout a neighbourhood of zero. -/
theorem restartFourScalarJacobian_shifted_eventually_charpoly
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ mu in nhds 0,
      (restartFourScalarJacobian d (d.qStar + mu)).charpoly =
        restartFourExpectedCharpoly d (d.qStar + mu) := by
  have hd' := hd
  rcases hd' with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, _hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  have htend : Tendsto (fun mu : ℝ => d.qStar + mu)
      (nhds 0) (nhds d.qStar) := by
    have hc : Tendsto (fun _ : ℝ => d.qStar)
        (nhds 0) (nhds d.qStar) := tendsto_const_nhds
    have hi : Tendsto (fun mu : ℝ => mu) (nhds 0) (nhds 0) :=
      tendsto_id
    simpa using hc.add hi
  filter_upwards [htend.eventually (restartFour_eventually_parameter_mem hd)]
    with mu hmu
  rcases hall (d.qStar + mu) hmu with
    ⟨_hminus, _hplus, _hfactor, _halpha, _hcritical,
      _hcriticalUnique, _htangent, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, hcharpoly,
      _hderivLower, _hderivUpper⟩
  exact hcharpoly

/-- Complete differentiable real-Hopf branch data for the actual globally
centered restart-four state derivative. -/
structure RestartFourCenteredRealHopfBranchData
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) where
  u₀ : RestartFourState
  v₀ : RestartFourState
  base_nonzero : u₀ ≠ 0 ∨ v₀ ≠ 0
  base_visible : u₀ 0 ≠ 0 ∨ v₀ 0 ≠ 0
  base_u_equation :
    (restartFourScalarJacobian d d.qStar).mulVec u₀ =
      (-d.omegaStar) • v₀
  base_v_equation :
    (restartFourScalarJacobian d d.qStar).mulVec v₀ =
      d.omegaStar • u₀
  sigma : ℝ → ℝ
  omega : ℝ → ℝ
  u : ℝ → RestartFourState
  v : ℝ → RestartFourState
  dsigma : ℝ
  domega : ℝ
  du : RestartFourState
  dv : RestartFourState
  sigma_zero : sigma 0 = 0
  omega_zero : omega 0 = d.omegaStar
  u_zero : u 0 = u₀
  v_zero : v 0 = v₀
  sigma_hasDerivAt : HasDerivAt sigma dsigma 0
  omega_hasDerivAt : HasDerivAt omega domega 0
  u_hasDerivAt : HasDerivAt u du 0
  v_hasDerivAt : HasDerivAt v dv 0
  pair_eventually_nonzero : ∀ᶠ mu in nhds 0, u mu ≠ 0 ∨ v mu ≠ 0
  u_eventually_eigenpair : ∀ᶠ mu in nhds 0,
    restartFourGlobalCenteredStateOperatorFamily d hd mu (u mu) =
      sigma mu • u mu - omega mu • v mu
  v_eventually_eigenpair : ∀ᶠ mu in nhds 0,
    restartFourGlobalCenteredStateOperatorFamily d hd mu (v mu) =
      omega mu • u mu + sigma mu • v mu
  scale_gauge : ∀ᶠ mu in nhds 0,
    restartFourHopfPairScaleGauge u₀ v₀
      ((u mu, v mu) - (u₀, v₀)) = 0
  phase_gauge : ∀ᶠ mu in nhds 0,
    restartFourHopfPairPhaseGauge u₀ v₀
      ((u mu, v mu) - (u₀, v₀)) = 0
  dsigma_eq_crossingSpeed : dsigma = restartFourHopfCrossingSpeed d

/-- The actual globally centered restart-four field admits a visible,
normalized differentiable real-Hopf branch whose real-part derivative is
the certified crossing speed. -/
theorem restartFour_exists_centeredRealHopfBranchData
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Nonempty (RestartFourCenteredRealHopfBranchData d hd) := by
  let G := globalCenteredAnalyticHopfField
    (restartFourAnalyticVisibleHopfFamilySeed d hd)
  let A := restartFourGlobalCenteredStateOperatorFamily d hd
  have hG₂ : ContDiff ℝ 2 G :=
    (globalCenteredAnalyticHopfField_contDiff
      (restartFourAnalyticVisibleHopfFamilySeed d hd)).of_le (by norm_num)
  have hA : ContDiffAt ℝ 1 A 0 := by
    exact (parameterizedStateFDeriv_contDiff_one G hG₂).contDiffAt
  have hAeq : A =ᶠ[nhds 0]
      (fun mu =>
        ((restartFourScalarJacobian d (d.qStar + mu)).toLin').toContinuousLinearMap) := by
    simpa only [A, G, restartFourGlobalCenteredStateOperatorFamily] using
      globalCenteredRestartFourStateFDeriv_eventuallyEq_scalarJacobian hd
  have hA₀ : A 0 =
      ((restartFourScalarJacobian d d.qStar).toLin').toContinuousLinearMap := by
    have h := hAeq.self_of_nhds
    simpa using h
  obtain ⟨u₀, v₀, hbaseNonzero, hbaseVisible, hu₀, hv₀,
      sigma, omega, u, v, hsigma₀, homega₀, hu₀fun, hv₀fun,
      hsigmaDiff, homegaDiff, huDiff, hvDiff, hbranch⟩ :=
    restartFour_exists_contDiff_visible_realHopfEigenpair_branch
      hd A hA hA₀
  let dsigma := deriv sigma 0
  let domega := deriv omega 0
  let du := deriv u 0
  let dv := deriv v 0
  have hsigma : HasDerivAt sigma dsigma 0 := by
    exact hsigmaDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have homega : HasDerivAt omega domega 0 := by
    exact homegaDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have huDeriv : HasDerivAt u du 0 := by
    exact huDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have hvDeriv : HasDerivAt v dv 0 := by
    exact hvDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have hnonzero : ∀ᶠ mu in nhds 0, u mu ≠ 0 ∨ v mu ≠ 0 :=
    hbranch.mono (fun _ h => h.1)
  have huA : ∀ᶠ mu in nhds 0,
      A mu (u mu) = sigma mu • u mu - omega mu • v mu :=
    hbranch.mono (fun _ h => h.2.1)
  have hvA : ∀ᶠ mu in nhds 0,
      A mu (v mu) = omega mu • u mu + sigma mu • v mu :=
    hbranch.mono (fun _ h => h.2.2.1)
  have hscale : ∀ᶠ mu in nhds 0,
      restartFourHopfPairScaleGauge u₀ v₀
        ((u mu, v mu) - (u₀, v₀)) = 0 :=
    hbranch.mono (fun _ h => h.2.2.2.1)
  have hphase : ∀ᶠ mu in nhds 0,
      restartFourHopfPairPhaseGauge u₀ v₀
        ((u mu, v mu) - (u₀, v₀)) = 0 :=
    hbranch.mono (fun _ h => h.2.2.2.2)
  have huMatrix : ∀ᶠ mu in nhds 0,
      (restartFourScalarJacobian d (d.qStar + mu)).mulVec (u mu) =
        sigma mu • u mu - omega mu • v mu := by
    filter_upwards [hAeq, huA] with mu hAmu humu
    rw [hAmu] at humu
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      using humu
  have hvMatrix : ∀ᶠ mu in nhds 0,
      (restartFourScalarJacobian d (d.qStar + mu)).mulVec (v mu) =
        omega mu • u mu + sigma mu • v mu := by
    filter_upwards [hAeq, hvA] with mu hAmu hvmu
    rw [hAmu] at hvmu
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      using hvmu
  have hfactorNonzero : ∀ᶠ mu in nhds 0,
      omega mu * (2 * sigma mu - 1) ≠ 0 := by
    have hcont : ContinuousAt
        (fun mu => omega mu * (2 * sigma mu - 1)) 0 :=
      homega.continuousAt.mul
        ((hsigma.continuousAt.const_mul 2).sub continuousAt_const)
    apply hcont.eventually_ne
    rw [hsigma₀, homega₀]
    have homegaStar : d.omegaStar ≠ 0 :=
      ne_of_gt (restartFourOmegaStar_pos hd)
    simpa using homegaStar
  have hformula :=
    restartFourHopfFunctional_comp_eventuallyEq_crossingExpression
      sigma omega u v
      (restartFourScalarJacobian_shifted_eventually_charpoly hd)
      hfactorNonzero hnonzero huMatrix hvMatrix
  have hdsigma : dsigma = restartFourHopfCrossingSpeed d := by
    simpa only [dsigma, restartFourHopfCrossingSpeed] using
      realHopfSpectral_realPartDeriv_eq_shiftedCrossingQuotient
        (restartFourHopfFunctional d) sigma omega d.qStar d.omegaStar
        dsigma domega hsigma homega hsigma₀ homega₀ hformula
  refine ⟨⟨u₀, v₀, hbaseNonzero, hbaseVisible, hu₀, hv₀,
    sigma, omega, u, v, dsigma, domega, du, dv,
    hsigma₀, homega₀, hu₀fun, hv₀fun,
    hsigma, homega, huDeriv, hvDeriv, hnonzero, ?_, ?_, hscale, hphase,
    hdsigma⟩⟩
  · simpa only [A] using huA
  · simpa only [A] using hvA

/-- A canonical choice of the preceding branch data. -/
def restartFourCenteredRealHopfBranchData
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourCenteredRealHopfBranchData d hd :=
  Classical.choice (restartFour_exists_centeredRealHopfBranchData hd)

end

end ProofProject
