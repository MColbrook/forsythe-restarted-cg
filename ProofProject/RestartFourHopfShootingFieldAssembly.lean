module

public import ProofProject.RestartFourHopfShootingAssembly
public import ProofProject.LinearFlowExponential

@[expose] public section


/-!
# Restart-four shooting assembly for any field with the certified Jacobian

The spectral and return-space arguments depend only on the state derivative
at the Hopf base and on a local real-eigenpair branch. This version of the
restart-four assembly therefore applies to every global `C²` equilibrium-face
field with the same certified Jacobian, including the field with
arbitrary analytic quadratic coefficients.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- Field-generic certified inverse for the restart-four amplitude-divided
shooting equation. -/
theorem restartFour_amplitudeDividedHopfShooting_isInvertible_of_field_branch
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (G : ℝ × RestartFourState → RestartFourState)
    (hG : ContDiff ℝ 2 G)
    (hface : ∀ mu : ℝ, G (mu, 0) = 0)
    (hstate : fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap RestartFourState)
        (restartFourScalarJacobian d d.qStar).toLin')
    (u₀ v₀ du dv : RestartFourState)
    (sigma omega : ℝ → ℝ) (u v : ℝ → RestartFourState)
    (dsigma domega : ℝ)
    (hnonzero : u₀ ≠ 0 ∨ v₀ ≠ 0)
    (hu₀ : (restartFourScalarJacobian d d.qStar).mulVec u₀ =
      (-d.omegaStar) • v₀)
    (hv₀ : (restartFourScalarJacobian d d.qStar).mulVec v₀ =
      d.omegaStar • u₀)
    (hsigma : HasDerivAt sigma dsigma 0)
    (homega : HasDerivAt omega domega 0)
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0)
    (hsigma₀ : sigma 0 = 0) (homega₀ : omega 0 = d.omegaStar)
    (huAt₀ : u 0 = u₀) (hvAt₀ : v 0 = v₀)
    (hdsigma : dsigma = restartFourHopfCrossingSpeed d)
    (hpairs : ∀ᶠ q in nhds 0,
      parameterizedStateFDeriv G q (u q) =
          sigma q • u q - omega q • v q ∧
      parameterizedStateFDeriv G q (v q) =
          omega q • u q + sigma q • v q) :
    let hzero : G (0, 0) = 0 := by simpa only using hface 0
    let T := hopfBasePeriod d.omegaStar
    (fderiv ℝ
        (amplitudeDividedEquation
          (hopfShootingRaw G hG hzero T v₀
            (finitePiDotSL u₀) (finitePiDotSL v₀)))
        (0, (((0, T), 0) : HopfShootingUnknown RestartFourState)) ∘L
      ContinuousLinearMap.inr ℝ ℝ
        (HopfShootingUnknown RestartFourState)).IsInvertible := by
  dsimp only
  let hzero : G (0, 0) = 0 := by simpa only using hface 0
  let T := hopfBasePeriod d.omegaStar
  let R := fullStepReturnLinearization G hG hzero T
  let K := fullStepReturnParameterLinearization G hG hzero T v₀
  have homegaPos : 0 < d.omegaStar := restartFourOmegaStar_pos hd
  have homegaNe : d.omegaStar ≠ 0 := ne_of_gt homegaPos
  have hangle : d.omegaStar * T = 2 * Real.pi := by
    dsimp [T, hopfBasePeriod]
    field_simp
  have hcos : Real.cos (d.omegaStar * T) = 1 := by
    rw [hangle]
    simp
  have hsin : Real.sin (d.omegaStar * T) = 0 := by
    rw [hangle]
    simp
  have hT : T ≠ 0 := by
    dsimp [T, hopfBasePeriod]
    exact div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) homegaNe
  have huField₀ :
      fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 u₀ =
        -(d.omegaStar • v₀) := by
    rw [hstate]
    change (restartFourScalarJacobian d d.qStar).mulVec u₀ =
      -(d.omegaStar • v₀)
    simpa only [neg_smul] using hu₀
  have hvField₀ :
      fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0 v₀ =
        d.omegaStar • u₀ := by
    rw [hstate]
    change (restartFourScalarJacobian d d.qStar).mulVec v₀ =
      d.omegaStar • u₀
    exact hv₀
  have hpairs' : ∀ᶠ q in nhds 0,
      fderiv ℝ (fun x : RestartFourState ↦ G (q, x)) 0 (u q) =
          sigma q • u q - omega q • v q ∧
      fderiv ℝ (fun x : RestartFourState ↦ G (q, x)) 0 (v q) =
          omega q • u q + sigma q • v q := by
    simpa only [parameterizedStateFDeriv] using hpairs
  have hKparameter :
      K (1, 0) =
        (T * dsigma) • v₀ + (T * domega) • u₀ - (R - 1) dv := by
    exact fullStepReturnParameterLinearization_parameter_eq_hopfDrift_sub_range
      G hG hzero T hface sigma omega u v u₀ v₀ du dv
        dsigma domega d.omegaStar hsigma homega hu hv hsigma₀ homega₀
        huAt₀ hvAt₀ hcos hsin (hpairs'.mono fun _ h ↦ h.1)
          (hpairs'.mono fun _ h ↦ h.2)
  have hKperiod : K (0, 1) = d.omegaStar • u₀ := by
    exact fullStepReturnParameterLinearization_period_eq_hopfFirst
      G hG hzero T d.omegaStar hface u₀ v₀ huField₀ hvField₀ hcos hsin
  have hRcert : R = restartFourCertifiedFullReturn d hd := by
    have hGflow := fullStepReturnLinearization_eq_linearFlowExponential
      G hG hzero T
    let Gcert := restartFourCertifiedCenteredField d hd
    let hGcert : ContDiff ℝ 2 Gcert :=
      (globalCenteredAnalyticHopfField_contDiff
        (restartFourAnalyticVisibleHopfFamilySeed d hd)).of_le (by norm_num)
    let hzeroCert : Gcert (0, 0) = 0 := by simp [Gcert]
    have hcertFlow := fullStepReturnLinearization_eq_linearFlowExponential
      Gcert hGcert hzeroCert T
    have hcertFlow' : restartFourCertifiedFullReturn d hd =
        linearFlowExponential
          ((Module.End.toContinuousLinearMap RestartFourState)
            (restartFourScalarJacobian d d.qStar).toLin') T := by
      calc
        restartFourCertifiedFullReturn d hd =
            fullStepReturnLinearization Gcert hGcert hzeroCert T := by
              rfl
        _ = linearFlowExponential
              (fderiv ℝ (fun x : RestartFourState ↦ Gcert (0, x)) 0) T :=
            hcertFlow
        _ = linearFlowExponential
              ((Module.End.toContinuousLinearMap RestartFourState)
                (restartFourScalarJacobian d d.qStar).toLin') T := by
            rw [show fderiv ℝ
                (fun x : RestartFourState ↦ Gcert (0, x)) 0 =
              (Module.End.toContinuousLinearMap RestartFourState)
                (restartFourScalarJacobian d d.qStar).toLin' by
              simpa only [Gcert] using
                restartFourCertifiedCenteredField_state_fderiv hd]
    calc
      R = linearFlowExponential
          (fderiv ℝ (fun x : RestartFourState ↦ G (0, x)) 0) T := by
        simpa only [R] using hGflow
      _ = linearFlowExponential
          ((Module.End.toContinuousLinearMap RestartFourState)
            (restartFourScalarJacobian d d.qStar).toLin') T := by
        rw [hstate]
      _ = restartFourCertifiedFullReturn d hd := hcertFlow'.symm
  have hplane : HopfPlaneCoefficientsSeparateRange R u₀ v₀ := by
    rw [hRcert]
    exact restartFourCertifiedFullReturn_hopfPlaneCoefficientsSeparateRange
      hd u₀ v₀ hnonzero hu₀ hv₀
  have hdsigmaNe : dsigma ≠ 0 := by
    rw [hdsigma]
    have habs := restartFourHopfCrossingSpeed_abs_gt hd
    intro hz
    rw [hz, abs_zero] at habs
    norm_num at habs
  have hKtransverse : HopfParameterColumnsTransverse R K :=
    hopfParameterColumnsTransverse_of_realCrossing
      R K u₀ v₀ dv T dsigma domega d.omegaStar
        hKparameter hKperiod hplane hT hdsigmaNe homegaNe
  have hgauges : HopfGaugesSeparateFixedSpace R
      (finitePiDotSL u₀) (finitePiDotSL v₀) := by
    rw [hRcert]
    exact restartFourCertifiedFullReturn_hopfGaugesSeparate_of_realHopfPair
      hd u₀ v₀ hnonzero hu₀ hv₀
  exact amplitudeDividedEquation_hopfShooting_isInvertible
    G hG hzero T v₀ (finitePiDotSL u₀) (finitePiDotSL v₀)
      (by simpa only [R, K] using hKtransverse)
      (by simpa only [R] using hgauges)

end

end ProofProject
