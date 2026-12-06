module

public import ProofProject.RestartFourCurrentFixedSheetNormalJet
public import ProofProject.RestartFourCurrentExternalScalarJetCertified
public import ProofProject.RestartFourCurrentExternalMultiplierJet

@[expose] public section


/-!
# The complete first weighted jet of the current restart-four return

This module combines the zero-external core jet with the two
certified physical external columns. The recovery-root entries of the
external columns are retained as unspecified coefficients:
external variables have weight two, so those linear terms belong to
the allowed `R_a = O_w(2)` remainder. Every other displayed coefficient is
the one occurring in the specified leading field.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)

set_option maxHeartbeats 6000000

/-- The fixed-parameter current return is analytic at the certified
critical fixed-sheet point. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_analyticAt_fixedParameter
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar)
      (restartFourLeadingEquilibrium d d.qStar) := by
  let base := restartFourLeadingEquilibrium d d.qStar
  let insert : RestartFourState → ℝ × RestartFourState :=
    fun z ↦ (d.qStar, z)
  have hinsert : AnalyticAt ℝ insert base :=
    analyticAt_const.prod analyticAt_id
  have hjoint :=
    restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
  change AnalyticAt ℝ
    ((fun qz : ℝ × RestartFourState ↦
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2) ∘
      insert) base
  exact hjoint.comp hinsert

/-- The four weight-one core columns for the fixed-parameter return.
This removes the auxiliary zero-external projection from the joint
statement. -/
theorem fderiv_restartFourCurrentCertifiedIntrinsicScalarReturn_core_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (da u db₀ db₁ db₂ : ℝ) :
    (fderiv ℝ
      (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar)
      (restartFourLeadingEquilibrium d d.qStar))
        ![da, u, db₀, db₁, db₂, 0, 0] =
      ![da + restartFourKappa d d.qStar (d.alpha d.qStar) * u,
        u, db₀, db₁, db₂, 0, 0] := by
  let base := restartFourLeadingEquilibrium d d.qStar
  let direction : RestartFourState :=
    ![da, u, db₀, db₁, db₂, 0, 0]
  let returned : RestartFourState :=
    ![da + restartFourKappa d d.qStar (d.alpha d.qStar) * u,
      u, db₀, db₁, db₂, 0, 0]
  let line : ℝ → RestartFourState := fun s ↦ base + s • direction
  let parameterLine : ℝ → ℝ × RestartFourState :=
    fun s ↦ (d.qStar, line s)
  have hline : HasDerivAt line direction 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const direction).const_add base
  have hlineZero : line 0 = base := by simp [line]
  have hparameter : HasDerivAt parameterLine (0, direction) 0 := by
    exact (hasDerivAt_const (x := (0 : ℝ)) d.qStar).prodMk hline
  have hparameterZero : parameterLine 0 = (d.qStar, base) := by
    simp [parameterLine, hlineZero]
  have hrestricted : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterLine s)) returned 0 := by
    change HasDerivAt
      (restartFourCurrentZeroExternalReturnRestriction hd ∘ parameterLine)
      returned 0
    have ht :=
      (restartFourCurrentZeroExternalReturnRestriction_differentiableAt hd
        ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hparameter
          hparameterZero.symm
    rw [restartFourCurrentZeroExternalReturnRestriction_fderiv_apply
      hd 0 da u db₀ db₁ db₂] at ht
    simpa only [returned] using ht
  have heq :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterLine s)) =
      fun s ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar
        (line s) := by
    funext s
    unfold restartFourCurrentZeroExternalReturnRestriction
    have hp : restartFourCurrentZeroExternalProjection (parameterLine s) =
        (d.qStar, line s) := by
      apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;>
          simp [restartFourCurrentZeroExternalProjection, parameterLine, line,
            base, direction, restartFourLeadingEquilibrium]
    rw [hp]
  have hreturned : HasDerivAt
      (fun s ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar
        (line s)) returned 0 := by
    rw [← heq]
    exact hrestricted
  have hfull : HasDerivAt
      (fun s ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar
        (line s))
      ((fderiv ℝ
        (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar) base)
          direction) 0 :=
    (restartFourCurrentCertifiedIntrinsicScalarReturn_analyticAt_fixedParameter
      hd).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hlineZero.symm
  have hu := hfull.unique hreturned
  simpa only [base, direction, returned] using hu

/-- Each physical external basis vector has the certified return
column. Only its recovery-root coefficient is existential. -/
theorem exists_fderiv_restartFourCurrentCertifiedIntrinsicScalarReturn_external_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (g : Fin 2) :
    ∃ rho : ℝ,
      (fderiv ℝ
        (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar)
        (restartFourLeadingEquilibrium d d.qStar))
          ![0, 0, 0, 0, 0,
            if (0 : Fin 2) = g then 1 else 0,
            if (1 : Fin 2) = g then 1 else 0] =
        ![rho,
          restartFourNormalCoeff d d.qStar (d.alpha d.qStar) g,
          d.tangent d.qStar (d.alpha d.qStar) g 0,
          d.tangent d.qStar (d.alpha d.qStar) g 1,
          d.tangent d.qStar (d.alpha d.qStar) g 2,
          if (0 : Fin 2) = g then 1 else 0,
          if (1 : Fin 2) = g then 1 else 0] := by
  obtain ⟨rho, hreturned⟩ :=
    hasDerivAt_restartFourCurrentCertifiedIntrinsicScalarReturn_external hd g
  let base := restartFourLeadingEquilibrium d d.qStar
  let direction : RestartFourState :=
    ![0, 0, 0, 0, 0,
      if (0 : Fin 2) = g then 1 else 0,
      if (1 : Fin 2) = g then 1 else 0]
  let curve : ℝ → RestartFourState :=
    restartFourCurrentExternalScalarStateCurve
      d d.qStar (d.alpha d.qStar) g
  have hcurveEq : curve = fun t ↦ base + t • direction := by
    funext t i
    fin_cases g <;> fin_cases i <;>
      simp [curve, base, direction,
        restartFourCurrentExternalScalarStateCurve,
        restartFourScaledCoreExternalStateCurve,
        restartFourLeadingEquilibrium]
  have hcurve : HasDerivAt curve direction 0 := by
    rw [hcurveEq]
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const direction).const_add base
  have hcurveZero : curve 0 = base := by
    rw [hcurveEq]
    simp
  have hfull : HasDerivAt
      (fun t ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar
        (curve t))
      ((fderiv ℝ
        (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar) base)
          direction) 0 :=
    (restartFourCurrentCertifiedIntrinsicScalarReturn_analyticAt_fixedParameter
      hd).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hcurve hcurveZero.symm
  refine ⟨rho, ?_⟩
  have hu := hfull.unique (by simpa only [curve] using hreturned)
  simpa only [base, direction] using hu

/-- Complete first derivative of the actual seven-coordinate return. The
two coefficients `rho h` are precisely the allowed weight-two external
terms in the recovery-root remainder; the normal, tangent, and external
entries are all identified with the specified coefficients. -/
theorem exists_restartFourCurrentCertifiedIntrinsicScalarReturn_fullFirstJet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∃ rho : Fin 2 → ℝ, ∀ da u db₀ db₁ db₂ e₀ e₁ : ℝ,
      (fderiv ℝ
        (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar)
        (restartFourLeadingEquilibrium d d.qStar))
          ![da, u, db₀, db₁, db₂, e₀, e₁] =
        ![da + restartFourKappa d d.qStar (d.alpha d.qStar) * u +
              rho 0 * e₀ + rho 1 * e₁,
          u + restartFourNormalCoeff d d.qStar (d.alpha d.qStar) 0 * e₀ +
              restartFourNormalCoeff d d.qStar (d.alpha d.qStar) 1 * e₁,
          db₀ + d.tangent d.qStar (d.alpha d.qStar) 0 0 * e₀ +
              d.tangent d.qStar (d.alpha d.qStar) 1 0 * e₁,
          db₁ + d.tangent d.qStar (d.alpha d.qStar) 0 1 * e₀ +
              d.tangent d.qStar (d.alpha d.qStar) 1 1 * e₁,
          db₂ + d.tangent d.qStar (d.alpha d.qStar) 0 2 * e₀ +
              d.tangent d.qStar (d.alpha d.qStar) 1 2 * e₁,
          e₀, e₁] := by
  obtain ⟨rho₀, hzero⟩ :=
    exists_fderiv_restartFourCurrentCertifiedIntrinsicScalarReturn_external_apply
      hd 0
  obtain ⟨rho₁, hone⟩ :=
    exists_fderiv_restartFourCurrentCertifiedIntrinsicScalarReturn_external_apply
      hd 1
  let rho : Fin 2 → ℝ := ![rho₀, rho₁]
  let L := fderiv ℝ
    (restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar)
    (restartFourLeadingEquilibrium d d.qStar)
  let core (da u db₀ db₁ db₂ : ℝ) : RestartFourState :=
    ![da, u, db₀, db₁, db₂, 0, 0]
  let ext₀ : RestartFourState := ![0, 0, 0, 0, 0, 1, 0]
  let ext₁ : RestartFourState := ![0, 0, 0, 0, 0, 0, 1]
  have hext₀ : L ext₀ =
      ![rho₀,
        restartFourNormalCoeff d d.qStar (d.alpha d.qStar) 0,
        d.tangent d.qStar (d.alpha d.qStar) 0 0,
        d.tangent d.qStar (d.alpha d.qStar) 0 1,
        d.tangent d.qStar (d.alpha d.qStar) 0 2, 1, 0] := by
    simpa [L, ext₀] using hzero
  have hext₁ : L ext₁ =
      ![rho₁,
        restartFourNormalCoeff d d.qStar (d.alpha d.qStar) 1,
        d.tangent d.qStar (d.alpha d.qStar) 1 0,
        d.tangent d.qStar (d.alpha d.qStar) 1 1,
        d.tangent d.qStar (d.alpha d.qStar) 1 2, 0, 1] := by
    simpa [L, ext₁] using hone
  refine ⟨rho, ?_⟩
  intro da u db₀ db₁ db₂ e₀ e₁
  have hcore : L (core da u db₀ db₁ db₂) =
      ![da + restartFourKappa d d.qStar (d.alpha d.qStar) * u,
        u, db₀, db₁, db₂, 0, 0] := by
    simpa only [L, core] using
      fderiv_restartFourCurrentCertifiedIntrinsicScalarReturn_core_apply
        hd da u db₀ db₁ db₂
  have hdecomp :
      ![da, u, db₀, db₁, db₂, e₀, e₁] =
        core da u db₀ db₁ db₂ + e₀ • ext₀ + e₁ • ext₁ := by
    funext i
    fin_cases i <;> simp [core, ext₀, ext₁]
  rw [hdecomp, map_add, map_add, map_smul, map_smul,
    hcore, hext₀, hext₁]
  funext i
  fin_cases i <;> simp [rho] <;> ring

end

end ProofProject
