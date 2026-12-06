module

public import ProofProject.SpectralRealHopfEigenpairGeometry
public import ProofProject.HopfReturnParameterCrossing
public import ProofProject.ParameterizedStateDerivative
public import ProofProject.HopfQuadraticRootAlgebra
public import ProofProject.HopfSpectralRootBranch
public import ProofProject.RealHopfPairCharpoly

@[expose] public section


/-!
# Varying real Hopf pair for the centered field

The simple source characteristic root supplies a normalized local real
eigenpair branch. Its real-part derivative is identified with the source Hopf-functional derivative and is therefore nonzero.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

/-- State-derivative family of the actual centered source shooting field. -/
def spectralCenteredStateOperatorFamily
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ℝ → ((Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ)) :=
  parameterizedStateFDeriv (spectralCenteredShootingField source)

/-- A nonreal real-Hopf pair must lie in the quadratic theta factor of the
source characteristic polynomial. -/
theorem scalarHopfFunctional_eq_crossingExpression_of_realHopfPair
    {r : ℕ} {M : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ}
    {thetaTrace thetaConstant sigma omega : ℝ}
    {u v : Fin (r + 3) → ℝ}
    (hchar : M.charpoly =
      scalarHopfExpectedCharpoly r thetaTrace thetaConstant)
    (hb : omega * (2 * sigma - 1) ≠ 0)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : M.mulVec u = sigma • u - omega • v)
    (hv : M.mulVec v = omega • u + sigma • v) :
    scalarHopfFunctionalFromTheta thetaTrace thetaConstant =
      sigma ^ 2 - sigma - omega ^ 2 +
        (omega * (2 * sigma - 1)) ^ 2 := by
  let lambda : ℂ := (sigma : ℂ) + (omega : ℂ) * Complex.I
  let theta : ℂ := lambda * (lambda - 1)
  have homega : omega ≠ 0 := by
    intro h
    apply hb
    simp [h]
  have hroot := complex_charpoly_isRoot_of_realHopfPair
    M sigma omega u v hnonzero hu hv
  rw [Matrix.charpoly_map, hchar] at hroot
  have hlambda_ne_real (a : ℝ) : lambda ≠ (a : ℂ) := by
    intro h
    have hi := congrArg Complex.im h
    simp [lambda] at hi
    exact homega hi
  have hproduct :
      (lambda - 1) ^ (r - 3) * (lambda + 1) * (lambda - 2) *
        (theta ^ 2 - (thetaTrace : ℂ) * theta +
          (thetaConstant : ℂ)) = 0 := by
    simpa [Polynomial.IsRoot, scalarHopfExpectedCharpoly,
      theta, lambda, mul_assoc] using hroot
  have hone : lambda - 1 ≠ 0 := sub_ne_zero.mpr (hlambda_ne_real 1)
  have hminus : lambda + 1 ≠ 0 := by
    intro h
    apply hlambda_ne_real (-1)
    calc
      lambda = (lambda + 1) - 1 := by ring
      _ = ((-1 : ℝ) : ℂ) := by rw [h]; norm_num
  have htwo : lambda - 2 ≠ 0 := sub_ne_zero.mpr (hlambda_ne_real 2)
  have hprefix :
      (lambda - 1) ^ (r - 3) * (lambda + 1) * (lambda - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hone) hminus) htwo
  have hquadratic :
      theta ^ 2 - (thetaTrace : ℂ) * theta +
        (thetaConstant : ℂ) = 0 :=
    (mul_eq_zero.mp hproduct).resolve_left hprefix
  have halgebra :=
    hopfFunctional_eq_crossingExpression_of_complexQuadraticRoot
      thetaTrace thetaConstant sigma omega
      (by simpa only [theta, lambda] using hquadratic) hb
  simpa [scalarHopfFunctionalFromTheta, scalarHopfThetaDiscriminant]
    using halgebra

/-- Germ version of the preceding factor-selection theorem. -/
theorem scalarHopfFunctional_comp_eventuallyEq_crossingExpression
    {r : ℕ}
    (M : ℝ → Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ)
    (thetaTrace thetaConstant sigma omega : ℝ → ℝ)
    (u v : ℝ → Fin (r + 3) → ℝ)
    (hchar : ∀ᶠ mu in nhds 0,
      (M mu).charpoly =
        scalarHopfExpectedCharpoly r (thetaTrace mu) (thetaConstant mu))
    (hb : ∀ᶠ mu in nhds 0,
      omega mu * (2 * sigma mu - 1) ≠ 0)
    (hnonzero : ∀ᶠ mu in nhds 0, u mu ≠ 0 ∨ v mu ≠ 0)
    (hu : ∀ᶠ mu in nhds 0,
      (M mu).mulVec (u mu) =
        sigma mu • u mu - omega mu • v mu)
    (hv : ∀ᶠ mu in nhds 0,
      (M mu).mulVec (v mu) =
        omega mu • u mu + sigma mu • v mu) :
    (fun mu ↦ scalarHopfFunctionalFromTheta
      (thetaTrace mu) (thetaConstant mu)) =ᶠ[nhds 0]
        hopfSpectralCrossingExpression sigma omega := by
  filter_upwards [hchar, hb, hnonzero, hu, hv]
    with mu hcharMu hbMu hnonzeroMu huMu hvMu
  exact scalarHopfFunctional_eq_crossingExpression_of_realHopfPair
    hcharMu hbMu hnonzeroMu huMu hvMu

/-- Complete differentiable real-Hopf branch for the actual centered source
field, with its nonzero real crossing derivative. -/
structure SpectralCenteredRealHopfBranchData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) where
  u₀ : Fin (r + 3) → ℝ
  v₀ : Fin (r + 3) → ℝ
  base_nonzero : u₀ ≠ 0 ∨ v₀ ≠ 0
  base_visible : u₀ 0 ≠ 0 ∨ v₀ 0 ≠ 0
  base_v_visible : v₀ 0 ≠ 0
  base_u_equation : source.hopfFamily.linearData.linearization.mulVec u₀ =
    (-source.hopfFamily.linearData.frequency) • v₀
  base_v_equation : source.hopfFamily.linearData.linearization.mulVec v₀ =
    source.hopfFamily.linearData.frequency • u₀
  sigma : ℝ → ℝ
  omega : ℝ → ℝ
  u : ℝ → Fin (r + 3) → ℝ
  v : ℝ → Fin (r + 3) → ℝ
  dsigma : ℝ
  domega : ℝ
  du : Fin (r + 3) → ℝ
  dv : Fin (r + 3) → ℝ
  sigma_zero : sigma 0 = 0
  omega_zero : omega 0 = source.hopfFamily.linearData.frequency
  u_zero : u 0 = u₀
  v_zero : v 0 = v₀
  sigma_hasDerivAt : HasDerivAt sigma dsigma 0
  omega_hasDerivAt : HasDerivAt omega domega 0
  u_hasDerivAt : HasDerivAt u du 0
  v_hasDerivAt : HasDerivAt v dv 0
  pair_eventually_nonzero : ∀ᶠ mu in nhds 0, u mu ≠ 0 ∨ v mu ≠ 0
  u_eventually_eigenpair : ∀ᶠ mu in nhds 0,
    spectralCenteredStateOperatorFamily source mu (u mu) =
      sigma mu • u mu - omega mu • v mu
  v_eventually_eigenpair : ∀ᶠ mu in nhds 0,
    spectralCenteredStateOperatorFamily source mu (v mu) =
      omega mu • u mu + sigma mu • v mu
  dsigma_ne_zero : dsigma ≠ 0

/-- The visible real Hopf pair may be quarter-turned so that the sine/shooting
direction itself is visible in the recovery coordinate.  This avoids losing
the phase-separation hypothesis when the local branch is later packaged. -/
theorem SpectralElevatableHopfConfiguration.exists_orientedVisibleRealHopfPair
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∃ u v : Fin (r + 3) → ℝ,
      (u ≠ 0 ∨ v ≠ 0) ∧
      v 0 ≠ 0 ∧
      source.hopfFamily.linearData.linearization.mulVec u =
        (-source.hopfFamily.linearData.frequency) • v ∧
      source.hopfFamily.linearData.linearization.mulVec v =
        source.hopfFamily.linearData.frequency • u := by
  obtain ⟨u, v, hnonzero, hu, hv, hvisible⟩ :=
    source.hopfFamily.linearData.realPairVisible
  have hvisible' : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    simpa [source.hopf_visible_recovery] using hvisible
  by_cases hvVisible : v 0 ≠ 0
  · exact ⟨u, v, hnonzero, hvVisible, hu, hv⟩
  · have huVisible : u 0 ≠ 0 := hvisible'.resolve_right hvVisible
    refine ⟨-v, u, Or.inr (fun h ↦ huVisible (congrFun h 0)),
      huVisible, ?_, ?_⟩
    · simpa only [Matrix.mulVec_neg, hv, neg_smul] using
        congrArg Neg.neg hv
    · simpa only [hu, neg_smul, smul_neg]

/-- The source centered field admits the complete real-Hopf branch data. -/
theorem SpectralElevatableHopfConfiguration.exists_centeredRealHopfBranchData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralCenteredRealHopfBranchData source) := by
  let G := spectralCenteredShootingField source
  let A := spectralCenteredStateOperatorFamily source
  have hG : ContDiff ℝ 2 G :=
    spectralCenteredShootingField_contDiff_two source
  have hA : ContDiffAt ℝ 1 A 0 := by
    exact (parameterizedStateFDeriv_contDiff_one G hG).contDiffAt
  have hA₀ : A 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap := by
    simpa only [A, G, spectralCenteredStateOperatorFamily,
      parameterizedStateFDeriv] using
      spectralCenteredShootingField_state_fderiv source
  obtain ⟨u₀, v₀, hnonzero, hvVisible, hu₀, hv₀⟩ :=
    source.exists_orientedVisibleRealHopfPair
  have hvisible' : u₀ 0 ≠ 0 ∨ v₀ 0 ≠ 0 := Or.inr hvVisible
  let B := realHopfPairOperator
    source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap
    0 source.hopfFamily.linearData.frequency
  let ψ₁ := spectralHopfPairScaleGauge u₀ v₀
  let ψ₂ := spectralHopfPairPhaseGauge u₀ v₀
  have huBase : A 0 u₀ = (0 : ℝ) • u₀ -
      source.hopfFamily.linearData.frequency • v₀ := by
    rw [hA₀]
    change source.hopfFamily.linearData.linearization.mulVec u₀ = _
    simpa only [zero_smul, zero_sub, neg_smul] using hu₀
  have hvBase : A 0 v₀ = source.hopfFamily.linearData.frequency • u₀ +
      (0 : ℝ) • v₀ := by
    rw [hA₀]
    change source.hopfFamily.linearData.linearization.mulVec v₀ = _
    simpa only [zero_smul, add_zero] using hv₀
  have hker : LinearMap.ker B.toLinearMap =
      Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} :
          Set ((Fin (r + 3) → ℝ) × (Fin (r + 3) → ℝ))) := by
    simpa only [B] using source.realHopfPairOperator_ker_eq_span
      u₀ v₀ hnonzero hu₀ hv₀
  have hrangeKer : Disjoint (LinearMap.range B.toLinearMap)
      (LinearMap.ker B.toLinearMap) := by
    simpa only [B] using source.realHopfPairOperator_range_disjoint_ker
  have hrangeSpan : Disjoint (LinearMap.range B.toLinearMap)
      (Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} :
          Set ((Fin (r + 3) → ℝ) × (Fin (r + 3) → ℝ)))) := by
    rw [← hker]
    exact hrangeKer
  have hlin := spectral_realHopfPair_linearIndependent
    (A := source.hopfFamily.linearData.linearization.toLin')
    source.hopfFamily.linearData.frequency_pos.ne' u₀ v₀ hnonzero
      (by simpa only [Matrix.toLin'_apply] using hu₀)
      (by simpa only [Matrix.toLin'_apply] using hv₀)
  have hseparate := LinearIndependent.pair_iff.mp hlin
  have hcoeff : ∀ a b : ℝ,
      a • realHopfScaleDirection u₀ v₀ +
          b • realHopfPhaseDirection u₀ v₀ = 0 →
        a = 0 ∧ b = 0 := by
    intro a b hab
    have hab₁ := congrArg Prod.fst hab
    change a • u₀ + b • (-v₀) = 0 at hab₁
    have hfirst : a • u₀ + (-b) • v₀ = 0 := by
      calc
        _ = a • u₀ + b • (-v₀) := by module
        _ = 0 := hab₁
    obtain ⟨ha, hb⟩ := hseparate a (-b) hfirst
    exact ⟨ha, neg_eq_zero.mp hb⟩
  have hgauge := spectralHopfPairDotGauges_separate_span u₀ v₀
  obtain ⟨sigma, omega, u, v, hsigma₀, homega₀, hu₀fun, hv₀fun,
      hsigmaDiff, homegaDiff, huDiff, hvDiff, hbranch⟩ :=
    exists_contDiff_local_bordered_realHopfEigenpair
      A 0 source.hopfFamily.linearData.frequency u₀ v₀ ψ₁ ψ₂ hA
      huBase hvBase
      (by simpa only [B, hA₀] using hker)
      (by simpa only [B, hA₀] using hrangeSpan)
      hcoeff
      (by simpa only [ψ₁, ψ₂] using hgauge)
  let dsigma := deriv sigma 0
  let domega := deriv omega 0
  let du := deriv u 0
  let dv := deriv v 0
  have hsigma : HasDerivAt sigma dsigma 0 :=
    hsigmaDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have homega : HasDerivAt omega domega 0 :=
    homegaDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have huDeriv : HasDerivAt u du 0 :=
    huDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have hvDeriv : HasDerivAt v dv 0 :=
    hvDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have hnonzeroNear : ∀ᶠ mu in nhds 0, u mu ≠ 0 ∨ v mu ≠ 0 :=
    hbranch.mono (fun _ h ↦ h.1)
  have huA : ∀ᶠ mu in nhds 0,
      A mu (u mu) = sigma mu • u mu - omega mu • v mu :=
    hbranch.mono (fun _ h ↦ h.2.1)
  have hvA : ∀ᶠ mu in nhds 0,
      A mu (v mu) = omega mu • u mu + sigma mu • v mu :=
    hbranch.mono (fun _ h ↦ h.2.2.1)
  have hAeq : A =ᶠ[nhds 0] fun mu ↦
      (source.hopfCharacteristic.linearization mu).toLin'.toContinuousLinearMap := by
    have hglobal : parameterizedStateFDeriv
        (globalCenteredAnalyticHopfField source.hopfFamily) =ᶠ[nhds 0]
        parameterizedStateFDeriv
          (centeredAnalyticHopfField source.hopfFamily) :=
      eventuallyEq_parameterizedStateFDeriv_of_eventuallyEq
        (globalCenteredAnalyticHopfField source.hopfFamily)
        (centeredAnalyticHopfField source.hopfFamily)
        (globalCenteredAnalyticHopfField_eventuallyEq source.hopfFamily)
    exact hglobal.trans (by
      simpa only using
        source.hopfCharacteristic.stateDerivative_eventuallyEq)
  have huMatrix : ∀ᶠ mu in nhds 0,
      (source.hopfCharacteristic.linearization mu).mulVec (u mu) =
        sigma mu • u mu - omega mu • v mu := by
    filter_upwards [hAeq, huA] with mu hAmu humu
    rw [hAmu] at humu
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      using humu
  have hvMatrix : ∀ᶠ mu in nhds 0,
      (source.hopfCharacteristic.linearization mu).mulVec (v mu) =
        omega mu • u mu + sigma mu • v mu := by
    filter_upwards [hAeq, hvA] with mu hAmu hvmu
    rw [hAmu] at hvmu
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      using hvmu
  have hb : ∀ᶠ mu in nhds 0,
      omega mu * (2 * sigma mu - 1) ≠ 0 := by
    have hcont : ContinuousAt
        (fun mu ↦ omega mu * (2 * sigma mu - 1)) 0 :=
      homega.continuousAt.mul
        ((hsigma.continuousAt.const_mul 2).sub continuousAt_const)
    apply hcont.eventually_ne
    rw [hsigma₀, homega₀]
    simpa using source.hopfFamily.linearData.frequency_pos.ne'
  have hformula := scalarHopfFunctional_comp_eventuallyEq_crossingExpression
    source.hopfCharacteristic.linearization
    source.hopfCharacteristic.thetaTrace
    source.hopfCharacteristic.thetaConstant sigma omega u v
    source.hopfCharacteristic.characteristic_eventuallyEq hb hnonzeroNear
      huMatrix hvMatrix
  let H : ℝ → ℝ := fun mu ↦ scalarHopfFunctionalFromTheta
    (source.hopfCharacteristic.thetaTrace mu)
    (source.hopfCharacteristic.thetaConstant mu)
  have hdsigmaEq : dsigma =
      -deriv H 0 /
        (1 + 4 * source.hopfFamily.linearData.frequency ^ 2) := by
    exact realHopfSpectral_realPartDeriv_eq_crossingQuotient
      H sigma omega source.hopfFamily.linearData.frequency
      (deriv H 0) dsigma domega
      (source.hopfCharacteristic.functional_analyticAt.differentiableAt.hasDerivAt)
      hsigma homega hsigma₀ homega₀
      (by simpa only [H] using hformula)
  have hHderiv : deriv H 0 ≠ 0 := by
    simpa only [H] using source.hopfCharacteristic.functional_deriv_ne_zero
  have hdsigmaNe : dsigma ≠ 0 := by
    rw [hdsigmaEq]
    exact div_ne_zero (neg_ne_zero.mpr hHderiv) (by positivity)
  exact ⟨⟨u₀, v₀, hnonzero, hvisible', hvVisible, hu₀, hv₀,
    sigma, omega, u, v, dsigma, domega, du, dv,
    hsigma₀, homega₀, hu₀fun, hv₀fun,
    hsigma, homega, huDeriv, hvDeriv,
    hnonzeroNear, (by simpa only [A] using huA),
    (by simpa only [A] using hvA), hdsigmaNe⟩⟩

end

end ProofProject
