module

public import ProofProject.RestartFourActualCenteredStateFamily
public import ProofProject.RestartFourHopfShootingFieldBranch
public import ProofProject.ShortStepPicardSolution

@[expose] public section


/-!
# The restart-four Hopf shooting branch

This module specializes the field-generic shooting theorem to the complete
leading germ with arbitrary jointly analytic `beta` and `qTwo`
coefficients. The local spectral branch is reused because the quadratic
terms leave the entire nearby equilibrium Jacobian family unchanged.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- The type of periodic shooting branches for the globally extended centered leading germ. -/
abbrev RestartFourActualCenteredHopfShootingBranch
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :=
  RestartFourFieldHopfShootingBranch d hd
    (restartFourCertifiedCenteredFieldWithQuadratic
      d hd beta qTwo hbeta hqTwo)
    (restartFourCertifiedCenteredFieldWithQuadratic_contDiff_two
      hd beta qTwo hbeta hqTwo)
    (fun mu ↦ restartFourCertifiedCenteredFieldWithQuadratic_zero
      hd beta qTwo hbeta hqTwo mu)
    (restartFourCertifiedCenteredFieldWithQuadratic_state_fderiv
      hd beta qTwo hbeta hqTwo)

/-- The oriented certified real-Hopf branch satisfies its eigenpair equations
for the global centered field. -/
theorem restartFourActualCenteredField_orientedBranch_eventually_eigenpair
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar))
    (b : RestartFourOrientedCenteredHopfBranchData d hd) :
    ∀ᶠ mu in nhds 0,
      parameterizedStateFDeriv
          (restartFourCertifiedCenteredFieldWithQuadratic
            d hd beta qTwo hbeta hqTwo) mu (b.u mu) =
          b.sigma mu • b.u mu - b.omega mu • b.v mu ∧
      parameterizedStateFDeriv
          (restartFourCertifiedCenteredFieldWithQuadratic
            d hd beta qTwo hbeta hqTwo) mu (b.v mu) =
          b.omega mu • b.u mu + b.sigma mu • b.v mu := by
  have hactual :=
    globalCenteredRestartFourStateFDerivWithQuadratic_eventuallyEq_scalarJacobian
      hd beta qTwo hbeta hqTwo
  have haux := globalCenteredRestartFourStateFDeriv_eventuallyEq_scalarJacobian hd
  filter_upwards [hactual, haux, b.u_eventually_eigenpair,
    b.v_eventually_eigenpair] with mu hactualMu hauxMu hu hv
  constructor
  · rw [hactualMu, ← hauxMu]
    exact hu
  · rw [hactualMu, ← hauxMu]
    exact hv

/-- Every choice of analytic quadratic coefficients admits a local exact
amplitude-parametrized periodic Picard branch for its globally extended
centered leading germ. -/
theorem restartFour_exists_actualCenteredHopfShootingBranch
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    Nonempty (RestartFourActualCenteredHopfShootingBranch
      d hd beta qTwo hbeta hqTwo) := by
  let b := restartFourOrientedCenteredHopfBranchData d hd
  exact restartFour_exists_fieldHopfShootingBranch hd
    (restartFourCertifiedCenteredFieldWithQuadratic
      d hd beta qTwo hbeta hqTwo)
    (restartFourCertifiedCenteredFieldWithQuadratic_contDiff_two
      hd beta qTwo hbeta hqTwo)
    (fun mu ↦ restartFourCertifiedCenteredFieldWithQuadratic_zero
      hd beta qTwo hbeta hqTwo mu)
    (restartFourCertifiedCenteredFieldWithQuadratic_state_fderiv
      hd beta qTwo hbeta hqTwo)
    b
    (restartFourActualCenteredField_orientedBranch_eventually_eigenpair
      hd beta qTwo hbeta hqTwo b)

/-- Canonical choice of the periodic branch. -/
def restartFourActualCenteredHopfShootingBranch
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    RestartFourActualCenteredHopfShootingBranch
      d hd beta qTwo hbeta hqTwo :=
  Classical.choice <|
    restartFour_exists_actualCenteredHopfShootingBranch
      hd beta qTwo hbeta hqTwo

/-- Uniformly along every sufficiently small selected profile, the chosen
global representative agrees pointwise with the centered leading formula. The statement is made for the constantly extended curve,
which is exactly what occurs under the Picard integral. -/
theorem restartFourActualCenteredHopfShootingBranch_eventually_field_eq_leading
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    {beta : ℝ × ℝ → ℝ}
    {qTwo : ℝ × ℝ → Fin 3 → ℝ}
    {hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar)}
    {hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)}
    (b : RestartFourActualCenteredHopfShootingBranch
      d hd beta qTwo hbeta hqTwo) :
    ∀ᶠ r in nhds 0, ∀ s : ℝ,
      restartFourCertifiedCenteredFieldWithQuadratic
          d hd beta qTwo hbeta hqTwo
          ((b.unknown r).1.1, extendUnitCurve (b.picardProfile r) s) =
        centeredAnalyticHopfField
          (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
            d hd beta qTwo hbeta hqTwo)
          ((b.unknown r).1.1, extendUnitCurve (b.picardProfile r) s) := by
  let seed := restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
    d hd beta qTwo hbeta hqTwo
  have heq := globalCenteredAnalyticHopfField_eventuallyEq seed
  change {p : ℝ × RestartFourState |
      globalCenteredAnalyticHopfField seed p =
        centeredAnalyticHopfField seed p} ∈
    nhds ((0 : ℝ), (0 : RestartFourState)) at heq
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp heq
  have hmuTend : Tendsto (fun r : ℝ ↦ (b.unknown r).1.1)
      (nhds 0) (nhds 0) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown RestartFourState ↦ w.1.1) :=
      continuous_fst.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown RestartFourState ↦ w.1.1) ∘ b.unknown)
      (nhds 0) (nhds 0)
    exact h
  have hprofileZero : b.picardProfile 0 = 0 := by
    simp [RestartFourFieldHopfShootingBranch.picardProfile,
      b.unknown_zero, hopfShootingPicardParameters, hopfShootingInitial]
  have hprofileTend : Tendsto b.picardProfile (nhds 0)
      (nhds (0 : C(UnitTime, RestartFourState))) := by
    have h := b.picardProfile_hasDerivAt_harmonic.continuousAt.tendsto
    simpa only [hprofileZero] using h
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hprofileBall : ∀ᶠ r in nhds 0,
      b.picardProfile r ∈
        Metric.ball (0 : C(UnitTime, RestartFourState)) eps :=
    hprofileTend.eventually (Metric.ball_mem_nhds _ heps)
  filter_upwards [hmuTend.eventually hU, hprofileBall]
    with r hmu hz s
  have hcurveNorm : ‖b.picardProfile r‖ < eps := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hpointNorm :
      ‖extendUnitCurve (b.picardProfile r) s‖ < eps := by
    change ‖b.picardProfile r (unitTimeProj s)‖ < eps
    exact lt_of_le_of_lt
      (ContinuousMap.norm_coe_le_norm (b.picardProfile r) (unitTimeProj s))
      hcurveNorm
  have hstateMem : extendUnitCurve (b.picardProfile r) s ∈ V := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm] using hpointNorm
  exact hUV ⟨hmu, hstateMem⟩

/-- The branch satisfies the centered Picard integral equation,
not merely the equation for an abstract germ extension. -/
theorem restartFourActualCenteredHopfShootingBranch_eventually_leading_picard
    {d : RestartFourAlgebraicData}
    {hd : IsRestartFourAlgebraicHopfCertificate d}
    {beta : ℝ × ℝ → ℝ}
    {qTwo : ℝ × ℝ → Fin 3 → ℝ}
    {hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar)}
    {hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)}
    (b : RestartFourActualCenteredHopfShootingBranch
      d hd beta qTwo hbeta hqTwo) :
    ∀ᶠ r in nhds 0, ∀ t : UnitTime,
      b.picardProfile r t =
        (hopfShootingPicardParameters b.spectral.v₀
          (b.unknown r, r)).2 +
        (hopfShootingPicardParameters b.spectral.v₀
          (b.unknown r, r)).1.2 •
          ∫ s in (0 : ℝ)..t.1,
            centeredAnalyticHopfField
              (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
                d hd beta qTwo hbeta hqTwo)
              ((b.unknown r).1.1,
                extendUnitCurve (b.picardProfile r) s) := by
  let G := restartFourCertifiedCenteredFieldWithQuadratic
    d hd beta qTwo hbeta hqTwo
  let hG := restartFourCertifiedCenteredFieldWithQuadratic_contDiff_two
    hd beta qTwo hbeta hqTwo
  have hagree :=
    restartFourActualCenteredHopfShootingBranch_eventually_field_eq_leading b
  filter_upwards [b.exact_periodic, hagree] with r hperiodic heq t
  let p := hopfShootingPicardParameters b.spectral.v₀ (b.unknown r, r)
  have hglobal :=
    (parameterizedShortStepPicardResidual_eq_zero_iff
      G hG.continuous p.1.1 p.1.2 p.2 (b.picardProfile r)).1
      (by simpa only [G, hG, p,
        RestartFourFieldHopfShootingBranch.picardProfile] using hperiodic.1) t
  calc
    b.picardProfile r t = p.2 + p.1.2 •
        ∫ s in (0 : ℝ)..t.1,
          G (p.1.1, extendUnitCurve (b.picardProfile r) s) := hglobal
    _ = p.2 + p.1.2 •
        ∫ s in (0 : ℝ)..t.1,
          centeredAnalyticHopfField
            (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
              d hd beta qTwo hbeta hqTwo)
            ((b.unknown r).1.1,
              extendUnitCurve (b.picardProfile r) s) := by
      have hmu : p.1.1 = (b.unknown r).1.1 := by
        rfl
      congr 2
      apply intervalIntegral.integral_congr
      intro s _hs
      rw [hmu]
      exact heq s
    _ = _ := by rfl

/-- The canonical genuine-branch consists, for all sufficiently small
nonzero amplitudes, of profiles whose recovery-root coordinate zero takes
different values at phases zero and one half. In particular these periodic
profiles are nonconstant. -/
theorem restartFourActualCenteredHopfShootingBranch_eventually_nonconstant
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    let branch := restartFourActualCenteredHopfShootingBranch
      d hd beta qTwo hbeta hqTwo
    ∀ᶠ r in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      branch.picardProfile r restartFourHopfPhaseZero 0 ≠
        branch.picardProfile r restartFourHopfPhaseHalf 0 := by
  dsimp only
  exact
    (restartFourActualCenteredHopfShootingBranch
      d hd beta qTwo hbeta hqTwo).eventually_picardProfile_phases_distinct

end

end ProofProject
