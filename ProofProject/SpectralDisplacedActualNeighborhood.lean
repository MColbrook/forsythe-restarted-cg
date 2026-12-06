module

public import ProofProject.SpectralDisplacedCoreIdentification

@[expose] public section


/-!
# Successor data on the displaced critical neighborhood

The positive-elevation selector retains open phase and kernel conditions.
Combined with local branch identification, these conditions construct a
positive scalar factor configuration at every nearby parameter.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- Phase-list identification only depends on the scalar factor, not on an
already-packaged positivity proof. -/
theorem spectralParametricFactorPhaseWeightP_eq_literalFull
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ)
    (factor : ScalarEqualityFactorConfiguration (r + 1))
    (hQ : factor.Q = oneStepElevatedQ epsilon⁻¹ (source.Q q))
    (hcore : factor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source q epsilon) :
    factor.phaseWeightP source.restart_succ_ge_two a =
      spectralParametricLiteralFullPhaseWeightP source q a epsilon := by
  funext i
  rw [factor.phaseWeightP_eq_nodalWeight]
  rw [hcore, hQ]
  induction i using Fin.lastCases with
  | cast i =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightP, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_castSucc, Fin.lastCases_castSucc]
      unfold spectralParametricLiteralBoundedPhaseWeightP
        oneStepElevatedQ
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring
  | last =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightP, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_last, Fin.lastCases_last]
      rw [lagrange_nodalWeight_fin_snoc_last_eq_prod]
      unfold spectralParametricFarPhaseWeightP oneStepElevatedQ
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring

theorem spectralParametricFactorPhaseWeightQ_eq_literalFull
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a epsilon : ℝ)
    (factor : ScalarEqualityFactorConfiguration (r + 1))
    (hP : factor.P = oneStepElevatedP epsilon⁻¹ (source.P q))
    (hcore : factor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source q epsilon) :
    factor.phaseWeightQ source.restart_succ_ge_two a =
      spectralParametricLiteralFullPhaseWeightQ source q a epsilon := by
  funext i
  rw [factor.phaseWeightQ_eq_nodalWeight]
  rw [hcore, hP]
  induction i using Fin.lastCases with
  | cast i =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightQ, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_castSucc, Fin.lastCases_castSucc]
      unfold spectralParametricLiteralBoundedPhaseWeightQ
        oneStepElevatedP
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring
  | last =>
      simp only [spectralParametricLiteralFullCoreRoot,
        spectralParametricLiteralFullPhaseWeightQ, adaptedSnocRoot,
        adaptedSnocWeight, Fin.snoc_last, Fin.lastCases_last]
      rw [lagrange_nodalWeight_fin_snoc_last_eq_prod]
      unfold spectralParametricFarPhaseWeightQ oneStepElevatedP
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring

/-- A nearby scalar successor together with the exact normalized labels
needed by the tangent compatibility theorem. -/
structure SpectralDisplacedPositivePhaseSlice
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) where
  target : PositiveScalarPhaseConfiguration (r + 1)
  P_eq : target.factor.P = germ.elevatedP q
  Q_eq : target.factor.Q = germ.elevatedQ q
  C0_eq : target.factor.C0 = germ.elevatedC0
  recovery_eq : target.recovery = germ.recovery q
  core_eq : target.factor.coreRoot source.restart_succ_ge_two =
    spectralParametricLiteralFullCoreRoot source q point.epsilon

theorem SpectralDisplacedAnalyticFullRootGerm.exists_positivePhaseSlice_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter,
      Nonempty (SpectralDisplacedPositivePhaseSlice germ q) := by
  let qae : ℝ → (ℝ × ℝ) × ℝ := fun q ↦
    ((q, germ.recovery q), point.epsilon)
  have hqae : Tendsto qae (nhds point.parameter)
      (nhds ((point.parameter, germ.recovery point.parameter),
        point.epsilon)) := by
    exact (continuousAt_id.tendsto.prodMk_nhds
      germ.recovery_analyticAt.continuousAt).prodMk_nhds
        continuousAt_const
  have hphase := hqae.eventually point.normalized_phase_positive_eventually
  have hdomain : ∀ᶠ q in nhds point.parameter,
      q ∈ source.parameterDomain := by
    filter_upwards [isOpen_interior.mem_nhds point.parameter_interior] with q hq
    exact interior_subset hq
  filter_upwards [hdomain, germ.elevatedP_monic_eventually,
    germ.elevatedQ_monic_eventually, germ.full_factorization_eventually,
    germ.root_injective_eventually, germ.coreRoot_injective_eventually,
    germ.coreRoot_eventuallyEq_literalFull, hphase] with q hqDomain hPMonic
      hQMonic hfactorization hrootInjective hcoreInjective hcoreEq hphase
  have hliteralInjective : Function.Injective
      (spectralParametricLiteralFullCoreRoot source q point.epsilon) := by
    rw [← hcoreEq]
    exact hcoreInjective
  have holdInjective : Function.Injective
      (spectralParametricCoreRoot source (q, point.epsilon)) := by
    intro i j hij
    have hfull : spectralParametricLiteralFullCoreRoot source q
        point.epsilon i.castSucc =
      spectralParametricLiteralFullCoreRoot source q
        point.epsilon j.castSucc := by
      simpa [spectralParametricLiteralFullCoreRoot,
        adaptedSnocRoot] using hij
    exact Fin.castSucc_inj.mp (hliteralInjective hfull)
  have hrightGap : ∀ j,
      spectralParametricRightNewRoot source (q, point.epsilon) ≠
        spectralParametricCoreRoot source (q, point.epsilon) j := by
    intro j heq
    have hfull : spectralParametricLiteralFullCoreRoot source q
          point.epsilon (Fin.last (r + 2)) =
        spectralParametricLiteralFullCoreRoot source q
          point.epsilon j.castSucc := by
      simpa [spectralParametricLiteralFullCoreRoot,
        adaptedSnocRoot] using heq
    have hind := hliteralInjective hfull
    exact (Fin.castSucc_ne_last j) hind.symm
  let factor : ScalarEqualityFactorConfiguration (r + 1) :=
    { P := germ.elevatedP q
      Q := germ.elevatedQ q
      C0 := germ.elevatedC0
      root := germ.root q
      P_monic := hPMonic
      Q_monic := hQMonic
      C0_pos := germ.elevatedC0_pos
      root_injective := hrootInjective
      factorization := hfactorization }
  have hfactorCore : factor.coreRoot source.restart_succ_ge_two =
      germ.coreRoot q := by
    funext i
    simp [factor, ScalarEqualityFactorConfiguration.coreRoot,
      SpectralDisplacedAnalyticRootGerm.coreRoot]
  have hfactorCoreLiteral : factor.coreRoot source.restart_succ_ge_two =
      spectralParametricLiteralFullCoreRoot source q point.epsilon :=
    hfactorCore.trans hcoreEq
  have hliteralP : ∀ i : Fin (r + 3),
      0 < spectralParametricLiteralFullPhaseWeightP source q
        (germ.recovery q) point.epsilon i := by
    intro i
    induction i using Fin.lastCases with
    | cast i =>
        simp only [spectralParametricLiteralFullPhaseWeightP,
          adaptedSnocWeight, Fin.lastCases_castSucc]
        rw [← spectralParametricBoundedPhaseWeightP_eq_literal
          source q (germ.recovery q) point.epsilon i
          point.epsilon_pos.ne' holdInjective hrightGap]
        exact hphase.1 i
    | last =>
        simp only [spectralParametricLiteralFullPhaseWeightP,
          adaptedSnocWeight, Fin.lastCases_last]
        rw [spectralParametricFarPhaseWeightP_eq_pow_mul_scaled
          source q (germ.recovery q) point.epsilon point.epsilon_pos.ne'
          (source.Q_monic_on q hqDomain).natDegree_eq.le]
        exact mul_pos (pow_pos point.epsilon_pos _) hphase.2.2.1
  have hliteralQ : ∀ i : Fin (r + 3),
      0 < spectralParametricLiteralFullPhaseWeightQ source q
        (germ.recovery q) point.epsilon i := by
    intro i
    induction i using Fin.lastCases with
    | cast i =>
        simp only [spectralParametricLiteralFullPhaseWeightQ,
          adaptedSnocWeight, Fin.lastCases_castSucc]
        rw [← spectralParametricBoundedPhaseWeightQ_eq_literal
          source q (germ.recovery q) point.epsilon i
          point.epsilon_pos.ne' holdInjective hrightGap]
        exact hphase.2.1 i
    | last =>
        simp only [spectralParametricLiteralFullPhaseWeightQ,
          adaptedSnocWeight, Fin.lastCases_last]
        rw [spectralParametricFarPhaseWeightQ_eq_mul_scaled
          source q (germ.recovery q) point.epsilon point.epsilon_pos.ne'
          (source.P_monic_on q hqDomain).natDegree_eq.le]
        exact mul_pos point.epsilon_pos hphase.2.2.2
  have hphaseP := spectralParametricFactorPhaseWeightP_eq_literalFull
    source q (germ.recovery q) point.epsilon factor rfl hfactorCoreLiteral
  have hphaseQ := spectralParametricFactorPhaseWeightQ_eq_literalFull
    source q (germ.recovery q) point.epsilon factor rfl hfactorCoreLiteral
  let target : PositiveScalarPhaseConfiguration (r + 1) :=
    { factor := factor
      degree_ge_two := source.restart_succ_ge_two
      recovery := germ.recovery q
      phaseP_pos := by
        intro i
        rw [hphaseP]
        exact hliteralP i
      phaseQ_pos := by
        intro i
        rw [hphaseQ]
        exact hliteralQ i }
  exact ⟨{
    target := target
    P_eq := rfl
    Q_eq := rfl
    C0_eq := rfl
    recovery_eq := rfl
    core_eq := hfactorCoreLiteral }⟩

/-- The selected-point tangent witness construction is parameter-uniform
once a nearby positive phase slice and the retained kernel regularity data
are supplied. -/
theorem SpectralDisplacedAnalyticFullRootGerm.exists_actualTangentRateWitness_of_slice
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) (slice : SpectralDisplacedPositivePhaseSlice germ q)
    (g : Fin 2)
    (hq : q ∈ source.parameterDomain)
    (hcoreGerm : germ.coreRoot q =
      spectralParametricLiteralFullCoreRoot source q point.epsilon)
    (hext : germ.externalRoot q g =
      spectralParametricExternalRoot source (q, point.epsilon) g)
    (hconstruction : IsScalarHopfTangentConstruction
      source.restart_succ_ge_two (germ.elevatedP q) (germ.elevatedQ q)
      germ.elevatedC0 (germ.delta q) (germ.recovery q)
      (germ.externalRoot q g)
      (scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot q (germ.recovery q) g)
      (germ.tangent q (germ.recovery q) g))
    (hPa : (germ.elevatedP q).eval (germ.recovery q) ≠ 0)
    (hQa : (germ.elevatedQ q).eval (germ.recovery q) ≠ 0)
    (hcoreA : ∀ i, germ.coreRoot q i ≠ germ.recovery q)
    (hproduct : ∀ k,
      (germ.elevatedP q).eval (germ.externalRoot q k) *
        (germ.elevatedQ q).eval (germ.externalRoot q k) =
          -germ.elevatedC0)
    (hrightZero : spectralParametricRightNewRoot source
      (q, point.epsilon) ≠ 0)
    (hGP : (spectralParametricBoundedKernelGramP source
      ((q, germ.recovery q), point.epsilon)).det ≠ 0)
    (hDP : spectralParametricScaledKernelSchurDenominatorP source
      ((q, germ.recovery q), point.epsilon) ≠ 0)
    (hGQ : (spectralParametricBoundedKernelGramQ source
      ((q, germ.recovery q), point.epsilon)).det ≠ 0)
    (hDQ : spectralParametricScaledKernelSchurDenominatorQ source
      ((q, germ.recovery q), point.epsilon) ≠ 0) :
    let target := slice.target
    let a := germ.recovery q
    let x := spectralParametricExternalRoot source
      (q, point.epsilon) g
    let normal := scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
      germ.externalRoot q a g
    ∃ w : ScalarHopfTangentRateWitness source.restart_succ_ge_two
        target.factor.P target.factor.Q target.factor.C0
        (target.factor.delta source.restart_succ_ge_two)
        a x normal (germ.tangent q a g),
      ∀ t : ℝ,
        spectralParametricNormalizedTangentPValue source
            ((q, a), point.epsilon) g t =
          -point.epsilon * w.pPolynomial.eval t ∧
        spectralParametricNormalizedTangentQValue source
            ((q, a), point.epsilon) g t =
          -(point.epsilon / (1 + point.epsilon)) *
            w.qPolynomial.eval t := by
  dsimp only
  let target := slice.target
  let a := germ.recovery q
  let x := spectralParametricExternalRoot source
    (q, point.epsilon) g
  let normal := scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
    germ.externalRoot q a g
  have htargetCoreGerm : target.factor.coreRoot
      source.restart_succ_ge_two = germ.coreRoot q := by
    exact slice.core_eq.trans hcoreGerm.symm
  have hdelta : target.factor.delta source.restart_succ_ge_two =
      germ.delta q := by
    rw [target.factor.delta_eq_nodal]
    simp only [Lagrange.nodal,
      SpectralDisplacedAnalyticRootGerm.delta, scalarHopfDelta]
    rw [htargetCoreGerm]
  have hconstruction' : IsScalarHopfTangentConstruction
      source.restart_succ_ge_two target.factor.P target.factor.Q
      target.factor.C0 (target.factor.delta source.restart_succ_ge_two)
      a x normal (germ.tangent q a g) := by
    rw [slice.P_eq, slice.Q_eq, slice.C0_eq, hdelta]
    simpa [a, x, normal, hext] using hconstruction
  have htargetCoreA : ∀ i,
      target.factor.coreRoot source.restart_succ_ge_two i ≠ a := by
    intro i
    rw [htargetCoreGerm]
    exact hcoreA i
  have htargetProduct : target.factor.P.eval x * target.factor.Q.eval x =
      -target.factor.C0 := by
    rw [slice.P_eq, slice.Q_eq, slice.C0_eq]
    simpa [x, hext] using hproduct g
  have hliteralInjective : Function.Injective
      (spectralParametricLiteralFullCoreRoot source q point.epsilon) := by
    rw [← slice.core_eq]
    exact target.factor.coreRoot_injective source.restart_succ_ge_two
  have holdInjective : Function.Injective
      (spectralParametricCoreRoot source (q, point.epsilon)) := by
    intro i j hij
    have hfull : spectralParametricLiteralFullCoreRoot source q
          point.epsilon i.castSucc =
        spectralParametricLiteralFullCoreRoot source q
          point.epsilon j.castSucc := by
      simpa [spectralParametricLiteralFullCoreRoot,
        adaptedSnocRoot] using hij
    exact Fin.castSucc_inj.mp (hliteralInjective hfull)
  have hrightGap : ∀ j,
      spectralParametricRightNewRoot source (q, point.epsilon) ≠
        spectralParametricCoreRoot source (q, point.epsilon) j := by
    intro j heq
    have hfull : spectralParametricLiteralFullCoreRoot source q
          point.epsilon (Fin.last (r + 2)) =
        spectralParametricLiteralFullCoreRoot source q
          point.epsilon j.castSucc := by
      simpa [spectralParametricLiteralFullCoreRoot,
        adaptedSnocRoot] using heq
    have hind := hliteralInjective hfull
    exact (Fin.castSucc_ne_last j) hind.symm
  obtain ⟨w, hw⟩ :=
    exists_spectralParametricActualTangentColumnCompatibility
      source q a point.epsilon g target normal
      (germ.tangent q a g) hq point.epsilon_pos.ne'
      slice.recovery_eq
      (by simpa [SpectralDisplacedAnalyticFullRootGerm.elevatedP]
        using slice.P_eq)
      (by simpa [SpectralDisplacedAnalyticFullRootGerm.elevatedQ]
        using slice.Q_eq)
      (by simpa [SpectralDisplacedAnalyticFullRootGerm.elevatedC0]
        using slice.C0_eq)
      slice.core_eq hconstruction'
      (by simpa [target, a, slice.P_eq] using hPa)
      (by simpa [target, a, slice.Q_eq] using hQa)
      htargetCoreA htargetProduct holdInjective hrightGap hrightZero
      hGP hDP hGQ hDQ
  exact ⟨w, fun t ↦ ⟨(hw t).2.2.1, (hw t).2.2.2⟩⟩

/-- Exact rate cancellation at an arbitrary nearby parameter satisfying the
open hypotheses retained by the displaced germ. -/
theorem SpectralDisplacedAnalyticFullRootGerm.normalizedRate_eq_actual_of_slice
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (q : ℝ) (slice : SpectralDisplacedPositivePhaseSlice germ q)
    (h g : Fin 2)
    (hq : q ∈ source.parameterDomain)
    (hcoreGerm : germ.coreRoot q =
      spectralParametricLiteralFullCoreRoot source q point.epsilon)
    (hext : ∀ k, germ.externalRoot q k =
      spectralParametricExternalRoot source (q, point.epsilon) k)
    (hconstruction : ∀ k, IsScalarHopfTangentConstruction
      source.restart_succ_ge_two (germ.elevatedP q) (germ.elevatedQ q)
      germ.elevatedC0 (germ.delta q) (germ.recovery q)
      (germ.externalRoot q k)
      (scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot q (germ.recovery q) k)
      (germ.tangent q (germ.recovery q) k))
    (hPa : (germ.elevatedP q).eval (germ.recovery q) ≠ 0)
    (hQa : (germ.elevatedQ q).eval (germ.recovery q) ≠ 0)
    (hcoreA : ∀ i, germ.coreRoot q i ≠ germ.recovery q)
    (hextA : ∀ k, germ.externalRoot q k ≠ germ.recovery q)
    (hproduct : ∀ k,
      (germ.elevatedP q).eval (germ.externalRoot q k) *
        (germ.elevatedQ q).eval (germ.externalRoot q k) =
          -germ.elevatedC0)
    (hrightZero : spectralParametricRightNewRoot source
      (q, point.epsilon) ≠ 0)
    (hGP : (spectralParametricBoundedKernelGramP source
      ((q, germ.recovery q), point.epsilon)).det ≠ 0)
    (hDP : spectralParametricScaledKernelSchurDenominatorP source
      ((q, germ.recovery q), point.epsilon) ≠ 0)
    (hGQ : (spectralParametricBoundedKernelGramQ source
      ((q, germ.recovery q), point.epsilon)).det ≠ 0)
    (hDQ : spectralParametricScaledKernelSchurDenominatorQ source
      ((q, germ.recovery q), point.epsilon) ≠ 0) :
    (spectralParametricNormalizedTangentJetCarrier source).rate
        ((q, germ.recovery q), point.epsilon) h g =
      scalarHopfDApply source.restart_succ_ge_two
        germ.coreRoot germ.externalRoot germ.elevatedC0 q h
        (germ.tangent q (germ.recovery q) g) := by
  let epsilon := point.epsilon
  let a := germ.recovery q
  let qae : (ℝ × ℝ) × ℝ := ((q, a), epsilon)
  let target := slice.target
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
    simpa [epsilon, xh] using hext h
  have hxg : germ.externalRoot q g = xg := by
    simpa [epsilon, xg] using hext g
  rcases germ.exists_actualTangentRateWitness_of_slice q slice g hq
      hcoreGerm (hext g) (hconstruction g) hPa hQa hcoreA hproduct
      hrightZero hGP hDP hGQ hDQ with ⟨w, hw⟩
  have hw' : ∀ t : ℝ,
      spectralParametricNormalizedTangentPValue source qae g t =
          -epsilon * w.pPolynomial.eval t ∧
        spectralParametricNormalizedTangentQValue source qae g t =
          -(epsilon / (1 + epsilon)) * w.qPolynomial.eval t := by
    simpa [qae, a, epsilon, target, normal, xg] using hw
  have hP (t : ℝ) :
      spectralParametricNormalizedPValue source qae t =
        -epsilon * target.factor.P.eval t := by
    rw [show spectralParametricNormalizedPValue source qae t =
      spectralParametricNormalizedPValue source ((q, a), epsilon) t
      by rfl]
    rw [spectralParametricNormalizedPValue_eq_neg_epsilon_mul_elevated
      source q a epsilon t hepsilon]
    simp only [target]
    rw [slice.P_eq]
    rfl
  have hQ (t : ℝ) :
      spectralParametricNormalizedQValue source qae t =
        -(epsilon / (1 + epsilon)) * target.factor.Q.eval t := by
    rw [show spectralParametricNormalizedQValue source qae t =
      spectralParametricNormalizedQValue source ((q, a), epsilon) t
      by rfl]
    rw [spectralParametricNormalizedQValue_eq_neg_epsilon_div_mul_elevated
      source q a epsilon t hepsilon hone]
    simp only [target]
    rw [slice.Q_eq]
    rfl
  have htargetDelta :
      scalarHopfDelta
          (fun _ : ℝ ↦ spectralParametricLiteralFullCoreRoot
            source q epsilon) 0 =
        target.factor.delta source.restart_succ_ge_two := by
    rw [← slice.core_eq]
    exact (target.factor.delta_eq_nodal
      source.restart_succ_ge_two).symm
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
    dsimp [SpectralDisplacedAnalyticFullRootGerm.elevatedP,
      SpectralDisplacedAnalyticFullRootGerm.elevatedQ]
    rw [hxg]
  have hnormal :
      spectralParametricNormalizedNormalCoeff source qae g =
        -epsilon * normal := by
    simpa [qae, hnormalAt] using hnormalRaw
  have hVC : spectralParametricNormalizedVC source qae g =
      epsilon ^ 2 / (1 + epsilon) *
        (4 * (target.factor.P.eval xg ^ 2 + target.factor.C0)) := by
    rw [show spectralParametricNormalizedVC source qae g =
      spectralParametricNormalizedVC source ((q, a), epsilon) g by rfl]
    rw [spectralParametricNormalizedVC_eq_elevated
      source q a epsilon g hepsilon hone]
    simp only [target]
    rw [slice.P_eq, slice.C0_eq]
    rfl
  have hCscale : epsilon ^ 2 / (1 + epsilon) * target.factor.C0 =
      source.C0 := by
    simp only [target]
    rw [slice.C0_eq]
    exact spectralParametric_rateScale_mul_elevatedC
      source.C0 epsilon hepsilon hone
  have hsep : targetExternal 0 h ≠ a := by
    change spectralParametricExternalRoot source
      (q, point.epsilon) h ≠ germ.recovery q
    rw [← hext h]
    exact hextA h
  have hformula := scalarHopfDApply_eq_rateFormula_of_witness
    source.restart_succ_ge_two targetCore targetExternal
    target.factor.P target.factor.Q target.factor.C0 0 a h g normal tangent
    w hsep
  have htangentC : tangent (scalarHopfCIndex
      source.restart_succ_ge_two) =
      4 * (target.factor.P.eval xg ^ 2 + target.factor.C0) := by
    simpa [tangent, xg] using w.tangent_C
  have htargetCoreDelta : scalarHopfDelta targetCore 0 =
      target.factor.delta source.restart_succ_ge_two := by
    rw [target.factor.delta_eq_nodal]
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
  rw [show ((q, germ.recovery q), point.epsilon) = qae by rfl, hnormalized]
  unfold scalarHopfDApply
  dsimp only [targetCore, targetExternal]
  have htargetCoreGerm : target.factor.coreRoot
      source.restart_succ_ge_two = germ.coreRoot q := by
    exact slice.core_eq.trans hcoreGerm.symm
  have hdeltaAt : scalarHopfDelta targetCore 0 = germ.delta q := by
    unfold targetCore SpectralDisplacedAnalyticRootGerm.delta
    rw [htargetCoreGerm]
    unfold scalarHopfDelta
    rfl
  rw [hdeltaAt, hxh]
  rw [show target.factor.C0 = germ.elevatedC0 by
    simpa [target] using slice.C0_eq]
  rfl

/-- The normalized tangent-rate carrier is the actual successor rate
on a full neighborhood of the displaced Hopf parameter. -/
theorem SpectralDisplacedAnalyticFullRootGerm.normalizedRate_eq_actual_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter, ∀ h g : Fin 2,
      (spectralParametricNormalizedTangentJetCarrier source).rate
          ((q, germ.recovery q), point.epsilon) h g =
        scalarHopfDApply source.restart_succ_ge_two
          germ.coreRoot germ.externalRoot germ.elevatedC0 q h
          (germ.tangent q (germ.recovery q) g) := by
  let qae : ℝ → (ℝ × ℝ) × ℝ := fun q ↦
    ((q, germ.recovery q), point.epsilon)
  let qa : ℝ → ℝ × ℝ := fun q ↦ (q, germ.recovery q)
  have hqa : Tendsto qa (nhds point.parameter)
      (nhds (point.parameter, germ.recovery point.parameter)) := by
    exact continuousAt_id.tendsto.prodMk_nhds
      germ.recovery_analyticAt.continuousAt
  have hqae : Tendsto qae (nhds point.parameter)
      (nhds ((point.parameter, germ.recovery point.parameter),
        point.epsilon)) := by
    exact (continuousAt_id.tendsto.prodMk_nhds
      germ.recovery_analyticAt.continuousAt).prodMk_nhds
        continuousAt_const
  have hdomain : ∀ᶠ q in nhds point.parameter,
      q ∈ source.parameterDomain := by
    filter_upwards [isOpen_interior.mem_nhds point.parameter_interior] with q hq
    exact interior_subset hq
  have hext : ∀ᶠ q in nhds point.parameter, ∀ k,
      germ.externalRoot q k =
        spectralParametricExternalRoot source
          (q, point.epsilon) k := by
    rw [Filter.eventually_all]
    intro k
    exact germ.externalRoot_eventuallyEq_parametric k
  have hrightZero : ∀ᶠ q in nhds point.parameter,
      spectralParametricRightNewRoot source
        (q, point.epsilon) ≠ 0 :=
    point.rightNewRoot_analyticAt.continuousAt.eventually_ne
      point.right_new_root_pos.ne'
  have hconstruction := hqa.eventually
    germ.tangentConstruction_eventually_joint
  have hPa := hqa.eventually germ.elevatedP_eval_ne_eventually
  have hQa := hqa.eventually germ.elevatedQ_eval_ne_eventually
  have hcoreA := hqa.eventually germ.core_eval_ne_eventually
  have hextA := hqa.eventually germ.external_eval_ne_eventually
  have hregular := hqae.eventually point.kernel_regular_eventually
  filter_upwards [germ.exists_positivePhaseSlice_eventually, hdomain,
    germ.coreRoot_eventuallyEq_literalFull, hext, hconstruction,
    hPa, hQa, hcoreA, hextA, germ.external_sheet_eventually,
    hrightZero, hregular] with q hslice hq hcore hext hconstruction
      hPa hQa hcoreA hextA hproduct hrightZero hregular
  rcases hslice with ⟨slice⟩
  intro h g
  exact germ.normalizedRate_eq_actual_of_slice q slice h g hq hcore
    hext hconstruction hPa hQa hcoreA hextA hproduct hrightZero
    hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2

end

end ProofProject
