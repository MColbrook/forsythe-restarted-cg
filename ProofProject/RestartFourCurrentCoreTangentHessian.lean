module

public import ProofProject.RestartFourCurrentCoreTaylorRemainders
public import ProofProject.SixNodeActualCurvatureResponseBridge

@[expose] public section


/-!
# Vanishing of the pure tangent Hessian in the current restart-four chart

The exact return is the identity on the whole local fixed sheet. Therefore
the normal/tangent increment vanishes on every line with `U=0`, and its
quadratic form vanishes on every pure `B` direction. This eliminates all
`B²` monomials from the Hessian; only mixed `U B` terms remain to be
excluded.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)

set_option maxHeartbeats 6000000

theorem restartFourCurrentCoreIncrement_tangentLine_eventuallyEq_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) (hx : x 0 = 0) :
    (fun s : ℝ ↦ restartFourCurrentCoreIncrement d hd (s • x)) =ᶠ[nhds 0]
      fun _ ↦ 0 := by
  let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • x
  let stateLine := fun s ↦ restartFourCurrentMultiplierCoreState d (line s)
  let parameterLine := fun s ↦ (d.qStar, stateLine s)
  have hline : HasDerivAt line x 0 := by
    simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have hstate : Tendsto stateLine (nhds 0)
      (nhds (restartFourLeadingEquilibrium d d.qStar)) := by
    have ht : ContinuousAt stateLine 0 := by
      change ContinuousAt
        (restartFourCurrentMultiplierCoreState d ∘ line) 0
      exact (restartFourCurrentMultiplierCoreState_analyticAt d).continuousAt
        |>.comp_of_eq hline.continuousAt (by simp [line])
    have ht' := ht.tendsto
    rw [show stateLine 0 = restartFourLeadingEquilibrium d d.qStar by
      simp [stateLine, line]] at ht'
    exact ht'
  have hparameter : Tendsto parameterLine (nhds 0)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    exact tendsto_const_nhds.prodMk_nhds hstate
  have hfixed := hparameter.eventually
    (restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_fixedSheet hd)
  filter_upwards [hfixed] with s hs
  have hu : stateLine s 1 = 0 := by
    simp [stateLine, line, restartFourCurrentMultiplierCoreState, hx]
  have he₀ : stateLine s 5 = 0 := by
    simp [stateLine, restartFourCurrentMultiplierCoreState]
  have he₁ : stateLine s 6 = 0 := by
    simp [stateLine, restartFourCurrentMultiplierCoreState]
  have hreturn := hs hu he₀ he₁
  have hreturn' :
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd d.qStar
        (stateLine s) = stateLine s := by
    simpa only [parameterLine] using hreturn
  have hcoreReturn : restartFourCurrentCoreReturn d hd (line s) =
      stateLine s := by
    simpa only [restartFourCurrentCoreReturn, stateLine] using hreturn'
  change restartFourCurrentCoreIncrement d hd (line s) = 0
  unfold restartFourCurrentCoreIncrement
  rw [hcoreReturn]
  funext i
  fin_cases i <;>
    simp [stateLine, line, restartFourCurrentMultiplierCoreState, hx]

/-- Every pure fixed-sheet tangent has zero actual half-Hessian quadratic
term. -/
theorem restartFourCurrentCoreIncrementQuadratic_tangent_eq_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : RestartFourCoreDisplacement) (hx : x 0 = 0) :
    restartFourCurrentCoreIncrementQuadratic d hd x = 0 := by
  have hsmooth : ContDiffAt ℝ 2 (restartFourCurrentCoreIncrement d hd) 0 :=
    (restartFourCurrentCoreIncrement_analyticAt hd).contDiffAt
  have hhess :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine hsmooth (v := x)
  have heq :
      (fun s : ℝ ↦ restartFourCurrentCoreIncrement d hd
        (sixNodeCoordinateLine 0 x s)) =ᶠ[nhds 0]
      fun _ ↦ 0 := by
    simpa [sixNodeCoordinateLine] using
      restartFourCurrentCoreIncrement_tangentLine_eventuallyEq_zero hd x hx
  rw [heq.iteratedDeriv_eq 2] at hhess
  have hhessZero :
      fderiv ℝ (fderiv ℝ (restartFourCurrentCoreIncrement d hd)) 0 x x = 0 := by
    simpa using hhess
  simp [restartFourCurrentCoreIncrementQuadratic, hhessZero]

end

end ProofProject
