module

public import ProofProject.SpectralDisplacedTangentGerm
public import ProofProject.SpectralParametricActualTangentCompatibility

@[expose] public section


/-!
# Exact normalized-to-tangent rates at the displaced Hopf point

The normalized critical map is constructed on the inverse-distance
chart. At a positive chart parameter its polynomial, normal, and tangent
entries differ from the successor entries by explicit nonzero
projective factors. This file cancels those factors and identifies the
normalized rate matrix with the actual tangent contraction of the
successor.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- The normalized core-factor value is the successor core factor
times the same projective scale as the normalized `Q` polynomial. -/
theorem spectralParametricNormalizedDeltaValue_eq_literalFullDelta
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon t : ℝ) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    spectralParametricNormalizedDeltaValue source
        ((q, a), epsilon) t =
      -(epsilon / (1 + epsilon)) *
        (scalarHopfDelta
          (fun _ : ℝ ↦ spectralParametricLiteralFullCoreRoot
            source q epsilon) 0).eval t := by
  let bounded : Fin (r + 2) → ℝ :=
    spectralParametricCoreRoot source (q, epsilon)
  let right : ℝ := spectralParametricRightNewRoot source (q, epsilon)
  have hfactor :
      (scalarHopfDelta
        (fun _ : ℝ ↦ spectralParametricLiteralFullCoreRoot
          source q epsilon) 0).eval t =
        (∏ i : Fin (r + 2), (t - bounded i)) * (t - right) := by
    unfold scalarHopfDelta spectralParametricLiteralFullCoreRoot
      adaptedSnocRoot
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    have hmap :
        (fun i : Fin ((r + 2) + 1) ↦
          t - (@Fin.snoc (r + 2) (fun _ ↦ ℝ) bounded right i)) =
        (@Fin.snoc (r + 2) (fun _ ↦ ℝ)
          (fun i : Fin (r + 2) ↦ t - bounded i) (t - right)) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp
    rw [hmap, Fin.prod_snoc]
  rw [hfactor]
  unfold spectralParametricNormalizedDeltaValue
    spectralParametricBoundedDeltaValue
  change ((1 + epsilon + epsilon ^ (2 * r - 1) *
          spectralParametricRightNewRootDisplacement source
            (q, epsilon) - epsilon * t) /
        (1 + epsilon)) *
      (∏ i : Fin (r + 2), (t - bounded i)) = _
  dsimp [right, spectralParametricRightNewRoot]
  have hexponent : 2 * r - 1 = (2 * r - 2) + 1 := by
    have hr := source.restart_ge_four
    omega
  rw [hexponent, pow_succ]
  field_simp [hepsilon, hone]
  ring

/-- The normalized scalar constant is the elevated constant under
the inverse projective scale used in the rate equation. -/
theorem spectralParametric_rateScale_mul_elevatedC
    (C0 epsilon : ℝ) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    epsilon ^ 2 / (1 + epsilon) *
        oneStepElevatedC epsilon⁻¹ C0 = C0 := by
  unfold oneStepElevatedC
  field_simp [hepsilon, hone]

/-- The normalized normal column is `-epsilon` times the successor
normal column. -/
theorem spectralParametricNormalizedNormalCoeff_eq_elevated
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (g : Fin 2) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    spectralParametricNormalizedNormalCoeff source
        ((q, a), epsilon) g =
      -epsilon * scalarHopfNormalCoeff
        (fun q' ↦ oneStepElevatedP epsilon⁻¹ (source.P q'))
        (fun q' ↦ oneStepElevatedQ epsilon⁻¹ (source.Q q'))
        (fun q' g' ↦ spectralParametricExternalRoot source
          (q', epsilon) g') q a g := by
  let x := spectralParametricExternalRoot source (q, epsilon) g
  have hp (u : ℝ) :=
    spectralParametricNormalizedPValue_eq_neg_epsilon_mul_elevated
      source q a epsilon u hepsilon
  have hqv (u : ℝ) :=
    spectralParametricNormalizedQValue_eq_neg_epsilon_div_mul_elevated
      source q a epsilon u hepsilon hone
  have hpscale : -epsilon ≠ 0 := neg_ne_zero.mpr hepsilon
  have hqscale : -(epsilon / (1 + epsilon)) ≠ 0 := by
    exact neg_ne_zero.mpr (div_ne_zero hepsilon hone)
  unfold spectralParametricNormalizedNormalCoeff
    scalarHopfNormalCoeff
  dsimp only
  change 4 * spectralParametricNormalizedPValue source
          ((q, a), epsilon) x / (x - a) *
        (spectralParametricNormalizedPValue source
            ((q, a), epsilon) x /
            spectralParametricNormalizedPValue source
              ((q, a), epsilon) a -
          spectralParametricNormalizedQValue source
            ((q, a), epsilon) x /
            spectralParametricNormalizedQValue source
              ((q, a), epsilon) a) = _
  rw [hp x, hp a, hqv x, hqv a]
  rw [mul_div_mul_left _ _ hpscale, mul_div_mul_left _ _ hqscale]
  ring

/-- The normalized `delta C` tangent entry has the common rate scale of the
successor entry. -/
theorem spectralParametricNormalizedVC_eq_elevated
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ) (g : Fin 2) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    spectralParametricNormalizedVC source ((q, a), epsilon) g =
      epsilon ^ 2 / (1 + epsilon) *
        (4 *
          ((oneStepElevatedP epsilon⁻¹ (source.P q)).eval
              (spectralParametricExternalRoot source
                (q, epsilon) g) ^ 2 +
            oneStepElevatedC epsilon⁻¹ source.C0)) := by
  let x := spectralParametricExternalRoot source (q, epsilon) g
  have hp :=
    spectralParametricNormalizedPValue_eq_neg_epsilon_mul_elevated
      source q a epsilon x hepsilon
  unfold spectralParametricNormalizedVC
  dsimp only
  change 4 *
      (spectralParametricNormalizedPValue source
          ((q, a), epsilon) x ^ 2 / (1 + epsilon) + source.C0) = _
  rw [hp]
  have hC := spectralParametric_rateScale_mul_elevatedC
    source.C0 epsilon hepsilon hone
  calc
    4 * ((-epsilon *
          (oneStepElevatedP epsilon⁻¹ (source.P q)).eval x) ^ 2 /
          (1 + epsilon) + source.C0) =
        4 * (epsilon ^ 2 / (1 + epsilon) *
          (oneStepElevatedP epsilon⁻¹ (source.P q)).eval x ^ 2 +
          source.C0) := by ring
    _ = 4 * (epsilon ^ 2 / (1 + epsilon) *
          (oneStepElevatedP epsilon⁻¹ (source.P q)).eval x ^ 2 +
          epsilon ^ 2 / (1 + epsilon) *
            oneStepElevatedC epsilon⁻¹ source.C0) := by rw [hC]
    _ = epsilon ^ 2 / (1 + epsilon) *
          (4 * ((oneStepElevatedP epsilon⁻¹ (source.P q)).eval x ^ 2 +
            oneStepElevatedC epsilon⁻¹ source.C0)) := by ring

private theorem SpectralPositiveHopfElevationPoint.parametricCore_injective
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    Function.Injective (spectralParametricCoreRoot source
      (point.parameter, point.epsilon)) := by
  intro i j hij
  have hfull : i.castSucc = j.castSucc :=
    point.elevatedCoreRoot_injective (by
      simpa [SpectralPositiveHopfElevationPoint.elevatedCoreRoot]
        using hij)
  exact Fin.castSucc_inj.mp hfull

private theorem SpectralPositiveHopfElevationPoint.right_ne_parametricCore
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (point : SpectralPositiveHopfElevationPoint source) :
    ∀ j,
      spectralParametricRightNewRoot source
          (point.parameter, point.epsilon) ≠
        spectralParametricCoreRoot source
          (point.parameter, point.epsilon) j := by
  intro j hright
  have hvalues : point.elevatedCoreRoot j.castSucc =
      point.elevatedCoreRoot (Fin.last (r + 2)) := by
    simpa [SpectralPositiveHopfElevationPoint.elevatedCoreRoot]
      using hright.symm
  have hindices := point.elevatedCoreRoot_injective hvalues
  exact (Fin.castSucc_ne_last j) hindices

/-- At the Hopf-selected positive scale, the analytic normalized kernel
column is the reproducing-kernel column of the actual successor
tangent construction. -/
theorem SpectralDisplacedAnalyticFullRootGerm.exists_actualTangentRateWitness
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (g : Fin 2) :
    let a := germ.recovery point.parameter
    let x := spectralParametricExternalRoot source
      (point.parameter, point.epsilon) g
    let normal := scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
      germ.externalRoot point.parameter a g
    ∃ w : ScalarHopfTangentRateWitness source.restart_succ_ge_two
        point.positiveScalarPhase.factor.P
        point.positiveScalarPhase.factor.Q
        point.positiveScalarPhase.factor.C0
        (point.positiveScalarPhase.factor.delta
          source.restart_succ_ge_two)
        a x normal (germ.tangent point.parameter a g),
      ∀ t : ℝ,
        spectralParametricNormalizedTangentPValue source
            ((point.parameter, a), point.epsilon) g t =
          -point.epsilon * w.pPolynomial.eval t ∧
        spectralParametricNormalizedTangentQValue source
            ((point.parameter, a), point.epsilon) g t =
          -(point.epsilon / (1 + point.epsilon)) *
            w.qPolynomial.eval t := by
  dsimp only
  let a := germ.recovery point.parameter
  let x := spectralParametricExternalRoot source
    (point.parameter, point.epsilon) g
  let normal := scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
    germ.externalRoot point.parameter a g
  have hext : germ.externalRoot point.parameter g = x := by
    simpa [x] using congrFun germ.externalRoot_at_parameter g
  have hdelta : germ.delta point.parameter =
      point.positiveScalarPhase.factor.delta
        source.restart_succ_ge_two := by
    rw [show point.positiveScalarPhase.factor.delta
        source.restart_succ_ge_two = point.elevatedDelta by
      exact point.scalarFactor_delta]
    unfold SpectralDisplacedAnalyticRootGerm.delta scalarHopfDelta
      SpectralPositiveHopfElevationPoint.elevatedDelta
    rw [germ.coreRoot_at_parameter]
  have hconstruction :=
    germ.tangentConstruction_eventually_joint.self_of_nhds g
  have hconstruction' : IsScalarHopfTangentConstruction
      source.restart_succ_ge_two
      point.positiveScalarPhase.factor.P
      point.positiveScalarPhase.factor.Q
      point.positiveScalarPhase.factor.C0
      (point.positiveScalarPhase.factor.delta
        source.restart_succ_ge_two)
      a x normal (germ.tangent point.parameter a g) := by
    rw [← hdelta, ← hext]
    simpa [a, normal,
      SpectralPositiveHopfElevationPoint.positiveScalarPhase,
      SpectralPositiveHopfElevationPoint.scalarFactor,
      SpectralDisplacedAnalyticFullRootGerm.elevatedP,
      SpectralDisplacedAnalyticFullRootGerm.elevatedQ,
      SpectralDisplacedAnalyticFullRootGerm.elevatedC0] using
      hconstruction
  have hcoreA : ∀ i,
      point.positiveScalarPhase.factor.coreRoot
          source.restart_succ_ge_two i ≠ a := by
    intro i
    rw [show point.positiveScalarPhase.factor.coreRoot
        source.restart_succ_ge_two i = point.elevatedCoreRoot i by
      exact point.scalarFactor_coreRoot i,
      ← congrFun germ.coreRoot_at_parameter i]
    exact germ.core_eval_ne_eventually.self_of_nhds i
  have hproduct :
      point.positiveScalarPhase.factor.P.eval x *
          point.positiveScalarPhase.factor.Q.eval x =
        -point.positiveScalarPhase.factor.C0 := by
    simpa [x,
      SpectralPositiveHopfElevationPoint.positiveScalarPhase,
      SpectralPositiveHopfElevationPoint.scalarFactor] using
      point.literal_external_sheet g
  have hrightZero : spectralParametricRightNewRoot source
      (point.parameter, point.epsilon) ≠ 0 := point.right_new_root_pos.ne'
  obtain ⟨w, hw⟩ :=
    exists_spectralParametricActualTangentColumnCompatibility
      source point.parameter a point.epsilon g point.positiveScalarPhase
      normal (germ.tangent point.parameter a g) point.parameter_mem
      point.epsilon_pos.ne' rfl rfl rfl rfl
      point.scalarFactor_coreRoot_eq_literal hconstruction'
      point.elevated_P_recovery_ne point.elevated_Q_recovery_ne hcoreA
      hproduct point.parametricCore_injective
      point.right_ne_parametricCore hrightZero
      point.gramP_ne point.schurP_ne point.gramQ_ne point.schurQ_ne
  exact ⟨w, fun t ↦ ⟨(hw t).2.2.1, (hw t).2.2.2⟩⟩

/-- Exact positive-scale cancellation: the rate used by the normalized Hopf
critical map is the actual tangent contraction of the successor
germ. -/
theorem SpectralDisplacedAnalyticFullRootGerm.normalizedRate_eq_actual
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (h g : Fin 2) :
    (spectralParametricNormalizedTangentJetCarrier source).rate
        ((point.parameter, germ.recovery point.parameter), point.epsilon)
        h g =
      scalarHopfDApply source.restart_succ_ge_two
        germ.coreRoot germ.externalRoot germ.elevatedC0 point.parameter h
        (germ.tangent point.parameter (germ.recovery point.parameter) g) := by
  let epsilon := point.epsilon
  let q := point.parameter
  let a := germ.recovery q
  let qae : (ℝ × ℝ) × ℝ := ((q, a), epsilon)
  let target := point.positiveScalarPhase
  let xh := spectralParametricExternalRoot source (q, epsilon) h
  let xg := spectralParametricExternalRoot source (q, epsilon) g
  let normal := scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
    germ.externalRoot q a g
  let tangent := germ.tangent q a g
  let targetCore : ℝ → Fin ((r + 1) + 2) → ℝ :=
    fun _ ↦ target.factor.coreRoot source.restart_succ_ge_two
  let targetExternal : ℝ → Fin 2 → ℝ :=
    fun _ k ↦ spectralParametricExternalRoot source (q, epsilon) k
  have hepsilon : epsilon ≠ 0 := point.epsilon_pos.ne'
  have hone : 1 + epsilon ≠ 0 := by
    dsimp only [epsilon]
    linarith [point.epsilon_pos]
  have hxh : germ.externalRoot q h = xh := by
    simpa [q, xh] using congrFun germ.externalRoot_at_parameter h
  have hxg : germ.externalRoot q g = xg := by
    simpa [q, xg] using congrFun germ.externalRoot_at_parameter g
  rcases germ.exists_actualTangentRateWitness g with ⟨w, hw⟩
  have hw' : ∀ t : ℝ,
      spectralParametricNormalizedTangentPValue source qae g t =
          -epsilon * w.pPolynomial.eval t ∧
        spectralParametricNormalizedTangentQValue source qae g t =
          -(epsilon / (1 + epsilon)) * w.qPolynomial.eval t := by
    simpa [qae, q, a, epsilon] using hw
  have hP (t : ℝ) :
      spectralParametricNormalizedPValue source qae t =
        -epsilon * target.factor.P.eval t := by
    simpa [qae, q, a, epsilon, target,
      SpectralPositiveHopfElevationPoint.positiveScalarPhase,
      SpectralPositiveHopfElevationPoint.scalarFactor] using
      spectralParametricNormalizedPValue_eq_neg_epsilon_mul_elevated
        source q a epsilon t hepsilon
  have hQ (t : ℝ) :
      spectralParametricNormalizedQValue source qae t =
        -(epsilon / (1 + epsilon)) * target.factor.Q.eval t := by
    simpa [qae, q, a, epsilon, target,
      SpectralPositiveHopfElevationPoint.positiveScalarPhase,
      SpectralPositiveHopfElevationPoint.scalarFactor] using
      spectralParametricNormalizedQValue_eq_neg_epsilon_div_mul_elevated
        source q a epsilon t hepsilon hone
  have htargetDelta :
      scalarHopfDelta
          (fun _ : ℝ ↦ spectralParametricLiteralFullCoreRoot
            source q epsilon) 0 =
        target.factor.delta source.restart_succ_ge_two := by
    rw [← point.scalarFactor_coreRoot_eq_literal]
    rfl
  have hDelta (t : ℝ) :
      spectralParametricNormalizedDeltaValue source qae t =
        -(epsilon / (1 + epsilon)) *
          (target.factor.delta source.restart_succ_ge_two).eval t := by
    rw [show spectralParametricNormalizedDeltaValue source qae t =
        spectralParametricNormalizedDeltaValue source
          ((q, a), epsilon) t by rfl,
      spectralParametricNormalizedDeltaValue_eq_literalFullDelta
        source q a epsilon t hepsilon hone,
      htargetDelta]
  have hnormalRaw :=
    spectralParametricNormalizedNormalCoeff_eq_elevated
      source q a epsilon g hepsilon hone
  have hnormalAt : scalarHopfNormalCoeff
      (fun q' ↦ oneStepElevatedP epsilon⁻¹ (source.P q'))
      (fun q' ↦ oneStepElevatedQ epsilon⁻¹ (source.Q q'))
      (fun q' g' ↦ spectralParametricExternalRoot source
        (q', epsilon) g') q a g = normal := by
    dsimp only [normal]
    unfold scalarHopfNormalCoeff
    dsimp [
      SpectralDisplacedAnalyticFullRootGerm.elevatedP,
      SpectralDisplacedAnalyticFullRootGerm.elevatedQ]
    rw [hxg]
  have hnormal :
      spectralParametricNormalizedNormalCoeff source qae g =
        -epsilon * normal := by
    simpa [qae, q, a, hnormalAt] using hnormalRaw
  have hVC : spectralParametricNormalizedVC source qae g =
      epsilon ^ 2 / (1 + epsilon) *
        (4 * (target.factor.P.eval xg ^ 2 + target.factor.C0)) := by
    simpa [qae, q, a, epsilon, xg, target,
      SpectralPositiveHopfElevationPoint.positiveScalarPhase,
      SpectralPositiveHopfElevationPoint.scalarFactor] using
      spectralParametricNormalizedVC_eq_elevated
        source q a epsilon g hepsilon hone
  have hCscale : epsilon ^ 2 / (1 + epsilon) * target.factor.C0 =
      source.C0 := by
    simpa [target, epsilon,
      SpectralPositiveHopfElevationPoint.positiveScalarPhase,
      SpectralPositiveHopfElevationPoint.scalarFactor] using
      spectralParametric_rateScale_mul_elevatedC
        source.C0 epsilon hepsilon hone
  have hsep : targetExternal 0 h ≠ a := by
    dsimp only [targetExternal, a, q, epsilon]
    simpa [SpectralDisplacedAnalyticFullRootGerm.recovery] using
      point.external_recovery_ne h
  have hformula := scalarHopfDApply_eq_rateFormula_of_witness
    source.restart_succ_ge_two targetCore targetExternal
    target.factor.P target.factor.Q target.factor.C0 0 a h g normal tangent
    w hsep
  have htangentC : tangent (scalarHopfCIndex
      source.restart_succ_ge_two) =
      4 * (target.factor.P.eval xg ^ 2 + target.factor.C0) := by
    simpa [tangent, q, a, xg] using w.tangent_C
  have htargetCoreDelta : scalarHopfDelta targetCore 0 =
      target.factor.delta source.restart_succ_ge_two := by
    rfl
  rw [htangentC] at hformula
  have hDeltaCore (t : ℝ) :
      spectralParametricNormalizedDeltaValue source qae t =
        -(epsilon / (1 + epsilon)) *
          (scalarHopfDelta targetCore 0).eval t := by
    rw [hDelta, htargetCoreDelta]
  have hbracket :
      spectralParametricNormalizedTangentPValue source qae g xh *
            spectralParametricNormalizedQValue source qae xh +
          spectralParametricNormalizedPValue source qae xh *
            spectralParametricNormalizedTangentQValue source qae g xh +
          spectralParametricNormalizedVC source qae g -
          spectralParametricNormalizedNormalCoeff source qae g *
            ((spectralParametricNormalizedDeltaValue source qae xh -
                spectralParametricNormalizedDeltaValue source qae a) /
              (xh - a)) =
        epsilon ^ 2 / (1 + epsilon) *
          (w.pPolynomial.eval xh * target.factor.Q.eval xh +
            target.factor.P.eval xh * w.qPolynomial.eval xh +
            4 * (target.factor.P.eval xg ^ 2 + target.factor.C0) -
            normal *
              (((scalarHopfDelta targetCore 0).eval xh -
                  (scalarHopfDelta targetCore 0).eval a) /
                (xh - a))) := by
    rw [(hw' xh).1, (hw' xh).2, hQ xh, hP xh, hVC, hnormal,
      hDeltaCore xh, hDeltaCore a]
    ring
  have hscale : epsilon ^ 2 / (1 + epsilon) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hepsilon) hone
  have hcoefficient :
      (-2 / source.C0) * (epsilon ^ 2 / (1 + epsilon)) =
        -2 / target.factor.C0 := by
    rw [← hCscale]
    field_simp [hscale, target.factor.C0_pos.ne']
  have hnormalized :
      (spectralParametricNormalizedTangentJetCarrier source).rate
          qae h g =
        scalarHopfDApply source.restart_succ_ge_two targetCore targetExternal
          target.factor.C0 0 h tangent := by
    unfold SpectralNormalizedTangentJetCarrier.rate
    dsimp only [spectralParametricNormalizedTangentJetCarrier]
    change (-2 / source.C0) *
        (spectralParametricNormalizedTangentPValue source qae g xh *
              spectralParametricNormalizedQValue source qae xh +
            spectralParametricNormalizedPValue source qae xh *
              spectralParametricNormalizedTangentQValue source qae g xh +
            spectralParametricNormalizedVC source qae g -
            spectralParametricNormalizedNormalCoeff source qae g *
              ((spectralParametricNormalizedDeltaValue source qae xh -
                  spectralParametricNormalizedDeltaValue source qae a) /
                (xh - a))) = _
    rw [hbracket, ← mul_assoc, hcoefficient]
    dsimp only [targetExternal] at hformula
    dsimp only [xh]
    exact hformula.symm
  rw [show ((point.parameter, germ.recovery point.parameter), point.epsilon) =
      qae by rfl, hnormalized]
  unfold scalarHopfDApply
  dsimp only [targetCore, targetExternal]
  have hcore : target.factor.coreRoot source.restart_succ_ge_two =
      germ.coreRoot q := by
    calc
      target.factor.coreRoot source.restart_succ_ge_two =
          point.elevatedCoreRoot := by
        funext i
        exact point.scalarFactor_coreRoot i
      _ = germ.coreRoot q := by
        simpa [q] using germ.coreRoot_at_parameter.symm
  have hdeltaAt : scalarHopfDelta targetCore 0 = germ.delta q := by
    unfold targetCore SpectralDisplacedAnalyticRootGerm.delta
    rw [hcore]
    unfold scalarHopfDelta
    rfl
  rw [hdeltaAt, hxh]
  rfl

end

end ProofProject
