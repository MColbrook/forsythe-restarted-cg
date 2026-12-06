module

public import ProofProject.SpectralAnalyticQRootGerm
public import ProofProject.OneStepDegreeElevationRootPersistence

@[expose] public section


/-!
# Opposite-sheet analytic root germs at the retained elevation distance

This file chooses the positive scalar successor and the two bounded
opposite-sheet continuations at one common inverse distance.  It then applies
the one-parameter root IFT in `q`, producing the two external root germs used
by the elevated state and tangent construction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 1000000

private theorem analyticAt_deriv_snd_external
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun et ↦ deriv (fun t ↦ f (et.1, t)) et.2) p := by
  let ev : ((ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
  have hraw : AnalyticAt ℝ
      (fun et ↦ fderiv ℝ f et (0, 1)) p := by
    change AnalyticAt ℝ (ev ∘ fderiv ℝ f) p
    exact (ev.analyticAt (fderiv ℝ f p)).comp hf.fderiv
  have heq :
      (fun et ↦ fderiv ℝ f et (0, 1)) =ᶠ[nhds p]
        (fun et ↦ deriv (fun t ↦ f (et.1, t)) et.2) := by
    filter_upwards [hf.eventually_analyticAt] with et het
    simpa [Function.comp_def] using
      AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice het
  exact hraw.congr heq

/-- A continued bounded old root remains simple for all sufficiently small
inverse distances. -/
theorem oneStepNormalizedElevationRootBranch_eventually_simple
    {P Q : ℝ[X]} {C0 sheet x : ℝ}
    (hsimple : deriv (fun t ↦ P.eval t * Q.eval t) x ≠ 0) :
    ∀ᶠ epsilon in nhds 0,
      deriv (fun t ↦
        oneStepNormalizedElevationSheetResidual P Q C0 sheet (epsilon, t))
        (oneStepNormalizedElevationRootBranch
          P Q C0 sheet x hsimple epsilon) ≠ 0 := by
  let residual := oneStepNormalizedElevationSheetResidual P Q C0 sheet
  let branch := oneStepNormalizedElevationRootBranch
    P Q C0 sheet x hsimple
  have hresidual : AnalyticAt ℝ residual (0, x) :=
    oneStepNormalizedElevationSheetResidual_analyticAt P Q C0 sheet x
  have hpartial : AnalyticAt ℝ
      (fun et ↦ deriv (fun t ↦ residual (et.1, t)) et.2) (0, x) :=
    analyticAt_deriv_snd_external hresidual
  have hbranch : AnalyticAt ℝ branch 0 :=
    oneStepNormalizedElevationRootBranch_analyticAt
      P Q C0 sheet x hsimple
  have hgraph : AnalyticAt ℝ (fun epsilon ↦ (epsilon, branch epsilon)) 0 :=
    analyticAt_id.prod hbranch
  have hgraphBase : ((0, branch 0) : ℝ × ℝ) = (0, x) := by
    congr 1
    exact oneStepNormalizedElevationRootBranch_zero
      P Q C0 sheet x hsimple
  have hcomp : AnalyticAt ℝ
      (fun epsilon ↦
        deriv (fun t ↦ residual (epsilon, t)) (branch epsilon)) 0 :=
    hpartial.comp_of_eq hgraph hgraphBase
  have hbase :
      deriv (fun t ↦ residual (0, t)) (branch 0) =
        deriv (fun t ↦ P.eval t * Q.eval t) x := by
    simp [branch, residual, oneStepNormalizedElevationSheetResidual]
  apply hcomp.continuousAt.eventually_ne
  rw [hbase]
  exact hsimple

/-! ## A common fixed scale -/

theorem sourceExternalRoot_simple {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) (g : Fin 2) :
    deriv (fun t ↦
      (source.P source.parameter).eval t *
        (source.Q source.parameter).eval t)
      (source.germ.externalRoot source.parameter g) ≠ 0 :=
  source.externalRoot_simple_on source.parameter source.parameter_mem g

/-- The two bounded external roots continued at inverse distance `epsilon`.
-/
def spectralFixedExternalElevationRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (epsilon : ℝ) : Fin 2 → ℝ :=
  oneStepNormalizedElevationOldRootFamily
    (source.P source.parameter) (source.Q source.parameter) source.C0 (-1)
    (source.germ.externalRoot source.parameter)
    (sourceExternalRoot_simple source) epsilon

/-- A fixed common scale carrying both the exact positive equality-sheet
successor and the two simple opposite-sheet roots. -/
structure SpectralExternalRootElevationSeed {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) where
  inverseDistance : ℝ
  inverseDistance_pos : 0 < inverseDistance
  scalar : PositiveScalarPhaseElevationWitness
    source.positiveScalarPhaseAtParameter
  distance_eq : scalar.distance = inverseDistance⁻¹
  recovery_lt_distance :
    source.germ.recovery source.parameter < scalar.distance
  externalRoot : Fin 2 → ℝ
  externalRoot_eq : externalRoot =
    spectralFixedExternalElevationRoot source inverseDistance
  external_recovery_ne : ∀ g,
    externalRoot g ≠ source.germ.recovery source.parameter
  normalized_sheet : ∀ g,
    (oneStepNormalizedElevatedP scalar.distance
        (source.P source.parameter) *
      oneStepNormalizedElevatedQ scalar.distance
        (source.Q source.parameter) - C ((-1) * source.C0)).eval
        (externalRoot g) = 0
  normalized_simple : ∀ g,
    deriv (fun t ↦
      (oneStepNormalizedElevatedP scalar.distance
          (source.P source.parameter)).eval t *
        (oneStepNormalizedElevatedQ scalar.distance
          (source.Q source.parameter)).eval t) (externalRoot g) ≠ 0
  externalRoot_injective : Function.Injective externalRoot

private theorem normalizedBranchDerivative_eq_normalizedPolynomialDerivative
    {P Q : ℝ[X]} {C0 sheet epsilon x : ℝ}
    (hepsilon : epsilon ≠ 0)
    (hRone : epsilon⁻¹ + 1 ≠ 0) :
    deriv (fun t ↦
      oneStepNormalizedElevationSheetResidual P Q C0 sheet (epsilon, t)) x =
      deriv (fun t ↦
        (oneStepNormalizedElevatedP epsilon⁻¹ P).eval t *
          (oneStepNormalizedElevatedQ epsilon⁻¹ Q).eval t) x := by
  have hR : epsilon⁻¹ ≠ 0 := inv_ne_zero hepsilon
  have hfun :
      (fun t ↦ oneStepNormalizedElevationSheetResidual
        P Q C0 sheet (epsilon, t)) =
      fun t ↦
        (oneStepNormalizedElevatedP epsilon⁻¹ P).eval t *
          (oneStepNormalizedElevatedQ epsilon⁻¹ Q).eval t -
            sheet * C0 := by
    funext t
    rw [show epsilon = (epsilon⁻¹)⁻¹ by simp [hepsilon],
      oneStepNormalizedElevationSheetResidual_inv_eq_elevated_eval
        hR hRone P Q]
    simp
  rw [hfun]
  simpa using
    (HasDerivAt.sub_const
      ((oneStepNormalizedElevatedP epsilon⁻¹ P *
        oneStepNormalizedElevatedQ epsilon⁻¹ Q).hasDerivAt x)
      (sheet * C0)).deriv

/-- The positive-scalar and opposite-sheet collars can be met at one common
scale. -/
theorem SpectralElevatableHopfConfiguration.externalElevationSeed_eventually
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      ∃ seed : SpectralExternalRootElevationSeed source,
        seed.inverseDistance = epsilon := by
  let P0 := source.P source.parameter
  let Q0 := source.Q source.parameter
  let oldRoot := source.germ.externalRoot source.parameter
  let hsimple := sourceExternalRoot_simple source
  have hroot : ∀ g, P0.eval (oldRoot g) * Q0.eval (oldRoot g) =
      (-1 : ℝ) * source.C0 := by
    intro g
    simpa [P0, Q0, oldRoot] using
      source.external_sheet_on source.parameter source.parameter_mem g
  have hscalar := source.positiveScalarPhaseAtParameter.elevationWitness_eventually
  have hsheet := oneStepNormalizedElevationOldRootFamily_eventually_elevated_eval_eq_zero
    hroot hsimple
  have hsimpleEventually : ∀ᶠ epsilon in nhds 0, ∀ g,
      deriv (fun t ↦
        oneStepNormalizedElevationSheetResidual P0 Q0 source.C0 (-1)
          (epsilon, t))
        (oneStepNormalizedElevationOldRootFamily
          P0 Q0 source.C0 (-1) oldRoot hsimple epsilon g) ≠ 0 := by
    rw [Filter.eventually_all]
    intro g
    exact oneStepNormalizedElevationRootBranch_eventually_simple (hsimple g)
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hsimpleWithin := hsimpleEventually.filter_mono hwithin
  have hinjective :=
    (oneStepNormalizedElevationOldRootFamily_eventually_injective
      (C0 := source.C0) (sheet := (-1 : ℝ))
      hsimple (source.externalRoot_injective_on
        source.parameter source.parameter_mem)).filter_mono hwithin
  have hseparation : ∀ᶠ epsilon in nhds 0, ∀ g,
      oneStepNormalizedElevationOldRootFamily
          P0 Q0 source.C0 (-1) oldRoot hsimple epsilon g ≠
        source.germ.recovery source.parameter := by
    rw [Filter.eventually_all]
    intro g
    have htend := oneStepNormalizedElevationRootBranch_tendsto
      P0 Q0 source.C0 (-1) (oldRoot g) (hsimple g)
    exact htend.eventually (eventually_ne_nhds
      (source.recovery_external_ne g))
  have hseparationWithin := hseparation.filter_mono hwithin
  have hrecovery := tendsto_inv_nhdsGT_zero.eventually_gt_atTop
    (source.germ.recovery source.parameter)
  filter_upwards [hscalar, hsheet, hsimpleWithin, hinjective,
    hseparationWithin,
    hrecovery, self_mem_nhdsWithin] with epsilon hscalar hsheet hsimpleAt
      hinjective hseparation hrecovery hepsilon
  rcases hscalar with ⟨scalar, hdistance⟩
  have hepsilonPos : 0 < epsilon := by simpa only [Set.mem_Ioi] using hepsilon
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilonPos
  have hRone : epsilon⁻¹ + 1 ≠ 0 := by
    have : 0 < epsilon⁻¹ := inv_pos.mpr hepsilonPos
    linarith
  let externalRoot := spectralFixedExternalElevationRoot source epsilon
  refine ⟨⟨epsilon, hepsilonPos, scalar, hdistance, ?_, externalRoot, rfl,
    ?_,
    ?_, ?_, ?_⟩, rfl⟩
  · simpa [hdistance] using hrecovery
  · simpa [externalRoot, spectralFixedExternalElevationRoot,
      P0, Q0, oldRoot, hsimple] using hseparation
  · intro g
    simpa [externalRoot, spectralFixedExternalElevationRoot,
      P0, Q0, oldRoot, hsimple, hdistance] using hsheet g
  · intro g
    rw [hdistance]
    rw [← normalizedBranchDerivative_eq_normalizedPolynomialDerivative
      (C0 := source.C0) (sheet := (-1 : ℝ)) hepsilon0 hRone]
    simpa [externalRoot, spectralFixedExternalElevationRoot,
      P0, Q0, oldRoot, hsimple] using hsimpleAt g
  · simpa [externalRoot, spectralFixedExternalElevationRoot,
      P0, Q0, oldRoot, hsimple] using hinjective

/-! ## The external analytic `q`-germ -/

/-- Joint evaluation of the normalized elevated incoming polynomial. -/
def spectralNormalizedElevatedEvalP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance : ℝ) (qt : ℝ × ℝ) : ℝ :=
  (oneStepNormalizedElevatedP distance (source.P qt.1)).eval qt.2

/-- Joint evaluation of the normalized elevated partner polynomial. -/
def spectralNormalizedElevatedEvalQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance : ℝ) (qt : ℝ × ℝ) : ℝ :=
  (oneStepNormalizedElevatedQ distance (source.Q qt.1)).eval qt.2

theorem spectralNormalizedElevatedEvalP_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance t : ℝ) :
    AnalyticAt ℝ (spectralNormalizedElevatedEvalP source distance)
      (source.parameter, t) := by
  unfold spectralNormalizedElevatedEvalP
    oneStepNormalizedElevatedP
  simp only [eval_mul, eval_C]
  exact analyticAt_const.mul
    (spectralElevatedEvalP_analyticAt source distance t)

theorem spectralNormalizedElevatedEvalQ_analyticAt {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (distance t : ℝ) :
    AnalyticAt ℝ (spectralNormalizedElevatedEvalQ source distance)
      (source.parameter, t) := by
  unfold spectralNormalizedElevatedEvalQ
    oneStepNormalizedElevatedQ
  simp only [eval_mul, eval_C]
  exact analyticAt_const.mul
    (spectralElevatedEvalQ_analyticAt source distance t)

/-- The two external roots as analytic functions of `q`, centered at a
common-scale seed. -/
def spectralElevatedExternalRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (seed : SpectralExternalRootElevationSeed source) :
    ℝ → Fin 2 → ℝ :=
  analyticParameterizedSheetRootFamily
    (spectralNormalizedElevatedEvalP source seed.scalar.distance)
    (spectralNormalizedElevatedEvalQ source seed.scalar.distance)
    source.C0 (-1) source.parameter seed.externalRoot
    (fun g ↦ spectralNormalizedElevatedEvalP_analyticAt
      source seed.scalar.distance (seed.externalRoot g))
    (fun g ↦ spectralNormalizedElevatedEvalQ_analyticAt
      source seed.scalar.distance (seed.externalRoot g))
    seed.normalized_simple

/-- Equality- and opposite-sheet analytic root germs at one common retained
distance. -/
structure SpectralAnalyticQFullRootGerm {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    extends SpectralAnalyticQRootGerm source where
  inverseDistance : ℝ
  inverseDistance_pos : 0 < inverseDistance
  distance_eq : toSpectralAnalyticQRootGerm.scalar.distance =
    inverseDistance⁻¹
  recovery_lt_distance : source.germ.recovery source.parameter <
    toSpectralAnalyticQRootGerm.scalar.distance
  externalRoot : ℝ → Fin 2 → ℝ
  externalRoot_analyticAt : AnalyticAt ℝ externalRoot source.parameter
  external_recovery_ne_at_parameter : ∀ g,
    externalRoot source.parameter g ≠
      source.germ.recovery source.parameter
  external_sheet_eventually : ∀ᶠ q in nhds source.parameter, ∀ g,
    (oneStepElevatedP toSpectralAnalyticQRootGerm.scalar.distance
        (source.P q)).eval (externalRoot q g) *
      (oneStepElevatedQ toSpectralAnalyticQRootGerm.scalar.distance
        (source.Q q)).eval (externalRoot q g) =
      -oneStepElevatedC
        toSpectralAnalyticQRootGerm.scalar.distance source.C0
  externalRoot_injective_eventually : ∀ᶠ q in nhds source.parameter,
    Function.Injective (externalRoot q)
  equality_external_ne_eventually : ∀ᶠ q in nhds source.parameter,
    ∀ i g, toSpectralAnalyticQRootGerm.root q i ≠ externalRoot q g

theorem SpectralExternalRootElevationSeed.external_sheet
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (seed : SpectralExternalRootElevationSeed source) (g : Fin 2) :
    (oneStepElevatedP seed.scalar.distance
        (source.P source.parameter)).eval (seed.externalRoot g) *
      (oneStepElevatedQ seed.scalar.distance
        (source.Q source.parameter)).eval (seed.externalRoot g) =
      -oneStepElevatedC seed.scalar.distance source.C0 := by
  have hR : seed.scalar.distance ≠ 0 := ne_of_gt seed.scalar.distance_pos
  have hRone : seed.scalar.distance + 1 ≠ 0 := by
    linarith [seed.scalar.distance_pos]
  have hzero :=
    (oneStepNormalizedElevated_sheet_eval_eq_zero_iff
      (C0 := source.C0) (sheet := (-1 : ℝ)) (t := seed.externalRoot g)
      hR hRone (source.P source.parameter) (source.Q source.parameter)).mp
      (seed.normalized_sheet g)
  apply sub_eq_zero.mp
  simpa only [eval_sub, eval_mul, eval_C, neg_mul, one_mul] using hzero

theorem SpectralExternalRootElevationSeed.normalized_root_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (seed : SpectralExternalRootElevationSeed source) (g : Fin 2) :
    (oneStepNormalizedElevatedP seed.scalar.distance
        (source.P source.parameter)).eval (seed.externalRoot g) *
      (oneStepNormalizedElevatedQ seed.scalar.distance
        (source.Q source.parameter)).eval (seed.externalRoot g) =
      (-1 : ℝ) * source.C0 := by
  apply sub_eq_zero.mp
  simpa only [eval_sub, eval_mul, eval_C] using seed.normalized_sheet g

theorem SpectralExternalRootElevationSeed.equality_external_ne
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (seed : SpectralExternalRootElevationSeed source)
    (i : Fin (2 * (r + 1))) (g : Fin 2) :
    seed.scalar.target.factor.root i ≠ seed.externalRoot g := by
  intro heq
  have hequality := seed.scalar.target.factor.root_eq i
  rw [seed.scalar.target_P_eq, seed.scalar.target_Q_eq,
    seed.scalar.target_C0_eq, heq] at hequality
  have hequality' :
      (oneStepElevatedP seed.scalar.distance
          (source.P source.parameter)).eval (seed.externalRoot g) *
        (oneStepElevatedQ seed.scalar.distance
          (source.Q source.parameter)).eval (seed.externalRoot g) =
        oneStepElevatedC seed.scalar.distance source.C0 := by
    simpa [SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using hequality
  have hexternal := seed.external_sheet g
  have hC : 0 < oneStepElevatedC seed.scalar.distance source.C0 := by
    unfold oneStepElevatedC
    exact mul_pos (mul_pos seed.scalar.distance_pos
      (by linarith [seed.scalar.distance_pos])) source.C0_pos
  linarith

/-- Construction of the complete equality/opposite-sheet analytic root germ
from a common-scale seed. -/
def spectralAnalyticQFullRootGermOfSeed {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (seed : SpectralExternalRootElevationSeed source) :
    SpectralAnalyticQFullRootGerm source := by
  let equality := spectralAnalyticQRootGermOfScalarWitness
    source seed.scalar
  let hP : ∀ g : Fin 2, AnalyticAt ℝ
      (spectralNormalizedElevatedEvalP source seed.scalar.distance)
      (source.parameter, seed.externalRoot g) :=
    fun g ↦ spectralNormalizedElevatedEvalP_analyticAt
      source seed.scalar.distance (seed.externalRoot g)
  let hQ : ∀ g : Fin 2, AnalyticAt ℝ
      (spectralNormalizedElevatedEvalQ source seed.scalar.distance)
      (source.parameter, seed.externalRoot g) :=
    fun g ↦ spectralNormalizedElevatedEvalQ_analyticAt
      source seed.scalar.distance (seed.externalRoot g)
  let externalRoot := spectralElevatedExternalRoot source seed
  have hexternalAnalytic : AnalyticAt ℝ externalRoot source.parameter :=
    analyticParameterizedSheetRootFamily_analyticAt
      _ _ _ _ _ _ hP hQ seed.normalized_simple
  have hexternalBase : externalRoot source.parameter = seed.externalRoot :=
    analyticParameterizedSheetRootFamily_base
      _ _ _ _ _ _ hP hQ seed.normalized_simple
  have hexternalRecovery : ∀ g,
      externalRoot source.parameter g ≠
        source.germ.recovery source.parameter := by
    intro g
    rw [hexternalBase]
    exact seed.external_recovery_ne g
  have hnormalized := analyticParameterizedSheetRootFamily_eventually_eq_zero
    (C0 := source.C0) (sheet := (-1 : ℝ)) hP hQ
    seed.normalized_root_eq seed.normalized_simple
  have hR : seed.scalar.distance ≠ 0 := ne_of_gt seed.scalar.distance_pos
  have hRone : seed.scalar.distance + 1 ≠ 0 := by
    linarith [seed.scalar.distance_pos]
  have hexternalSheet : ∀ᶠ q in nhds source.parameter, ∀ g,
      (oneStepElevatedP seed.scalar.distance (source.P q)).eval
          (externalRoot q g) *
        (oneStepElevatedQ seed.scalar.distance (source.Q q)).eval
          (externalRoot q g) =
        -oneStepElevatedC seed.scalar.distance source.C0 := by
    filter_upwards [hnormalized] with q hq
    intro g
    have hnormalizedZero :
        (oneStepNormalizedElevatedP seed.scalar.distance (source.P q) *
          oneStepNormalizedElevatedQ seed.scalar.distance (source.Q q) -
          C ((-1 : ℝ) * source.C0)).eval (externalRoot q g) = 0 := by
      simpa [analyticParameterizedSheetResidual,
        spectralNormalizedElevatedEvalP,
        spectralNormalizedElevatedEvalQ,
        externalRoot, spectralElevatedExternalRoot] using hq g
    have hactualZero :=
      (oneStepNormalizedElevated_sheet_eval_eq_zero_iff
        (C0 := source.C0) (sheet := (-1 : ℝ))
        (t := externalRoot q g) hR hRone (source.P q) (source.Q q)).mp
        hnormalizedZero
    apply sub_eq_zero.mp
    simpa only [eval_sub, eval_mul, eval_C, neg_mul, one_mul] using hactualZero
  have hexternalInjective : ∀ᶠ q in nhds source.parameter,
      Function.Injective (externalRoot q) := by
    simpa [externalRoot, spectralElevatedExternalRoot] using
      (analyticParameterizedSheetRootFamily_eventually_injective
        (C0 := source.C0) (sheet := (-1 : ℝ)) hP hQ
        seed.normalized_simple seed.externalRoot_injective)
  have hcross : ∀ᶠ q in nhds source.parameter, ∀ i g,
      equality.root q i ≠ externalRoot q g := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro g
    let eqProj : (Fin (2 * (r + 1)) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    let extProj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    have heqAnalytic : AnalyticAt ℝ (fun q ↦ equality.root q i)
        source.parameter := by
      change AnalyticAt ℝ (eqProj ∘ equality.root) source.parameter
      exact (eqProj.analyticAt (equality.root source.parameter)).comp
        equality.root_analyticAt
    have hextAnalytic : AnalyticAt ℝ (fun q ↦ externalRoot q g)
        source.parameter := by
      change AnalyticAt ℝ (extProj ∘ externalRoot) source.parameter
      exact (extProj.analyticAt (externalRoot source.parameter)).comp
        hexternalAnalytic
    have hbaseNe : equality.root source.parameter i ≠
        externalRoot source.parameter g := by
      rw [equality.root_at_parameter, hexternalBase]
      exact seed.equality_external_ne i g
    have hdiffBase : equality.root source.parameter i -
        externalRoot source.parameter g ≠ 0 := sub_ne_zero.mpr hbaseNe
    filter_upwards [(heqAnalytic.sub hextAnalytic).continuousAt.eventually_ne
      hdiffBase] with q hq
    exact sub_ne_zero.mp hq
  exact
    { toSpectralAnalyticQRootGerm := equality
      inverseDistance := seed.inverseDistance
      inverseDistance_pos := seed.inverseDistance_pos
      distance_eq := seed.distance_eq
      recovery_lt_distance := seed.recovery_lt_distance
      externalRoot := externalRoot
      externalRoot_analyticAt := hexternalAnalytic
      external_recovery_ne_at_parameter := hexternalRecovery
      external_sheet_eventually := hexternalSheet
      externalRoot_injective_eventually := hexternalInjective
      equality_external_ne_eventually := hcross }

/-- A complete equality/opposite-sheet analytic root germ exists for every
carrier, at one explicit positive elevation distance. -/
theorem SpectralElevatableHopfConfiguration.exists_analyticQFullRootGerm
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (SpectralAnalyticQFullRootGerm source) := by
  rcases source.externalElevationSeed_eventually.exists with
    ⟨_epsilon, seed, _hseed⟩
  exact ⟨spectralAnalyticQFullRootGermOfSeed source seed⟩

end

end ProofProject
