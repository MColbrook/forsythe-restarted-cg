module

public import ProofProject.SpectralDisplacedCarrierNeighborhood

@[expose] public section


/-!
# Positive displaced phase slices with a free recovery coordinate

The spectral comparison differentiates the normalized critical equations in
the recovery coordinate. The displaced slice follows the selected
critical graph. Here we retain the same factor while allowing the
recovery coordinate to vary on a full product neighbourhood.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 2000000

/-- A nearby scalar successor at an independently varying recovery
coordinate, with the exact normalized root labels. -/
structure SpectralDisplacedPositivePhaseSliceAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (qa : ℝ × ℝ) where
  target : PositiveScalarPhaseConfiguration (r + 1)
  P_eq : target.factor.P = germ.elevatedP qa.1
  Q_eq : target.factor.Q = germ.elevatedQ qa.1
  C0_eq : target.factor.C0 = germ.elevatedC0
  recovery_eq : target.recovery = qa.2
  core_eq : target.factor.coreRoot source.restart_succ_ge_two =
    spectralParametricLiteralFullCoreRoot source qa.1 point.epsilon

/-- Phase positivity holds on a product neighbourhood of the
displaced parameter and recovery coordinate. -/
theorem SpectralDisplacedAnalyticFullRootGerm.exists_positivePhaseSliceAt_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ qa in nhds (point.parameter, germ.recovery point.parameter),
      Nonempty (SpectralDisplacedPositivePhaseSliceAt germ qa) := by
  let qae : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun qa ↦
    ((qa.1, qa.2), point.epsilon)
  have hqae : Tendsto qae
      (nhds (point.parameter, germ.recovery point.parameter))
      (nhds ((point.parameter, germ.recovery point.parameter),
        point.epsilon)) := by
    exact (continuousAt_fst.tendsto.prodMk_nhds
      continuousAt_snd).prodMk_nhds continuousAt_const
  have hphase := hqae.eventually point.normalized_phase_positive_eventually
  have hdomain : ∀ᶠ qa in
      nhds (point.parameter, germ.recovery point.parameter),
      qa.1 ∈ source.parameterDomain := by
    have hfst : Tendsto Prod.fst
        (nhds (point.parameter, germ.recovery point.parameter))
        (nhds point.parameter) := continuousAt_fst
    filter_upwards [hfst.eventually
      (isOpen_interior.mem_nhds point.parameter_interior)] with qa hqa
    exact interior_subset hqa
  have hfst : Tendsto Prod.fst
      (nhds (point.parameter, germ.recovery point.parameter))
      (nhds point.parameter) := continuousAt_fst
  filter_upwards [hdomain, hfst.eventually germ.elevatedP_monic_eventually,
    hfst.eventually germ.elevatedQ_monic_eventually,
    hfst.eventually germ.full_factorization_eventually,
    hfst.eventually germ.root_injective_eventually,
    hfst.eventually germ.coreRoot_injective_eventually,
    hfst.eventually germ.coreRoot_eventuallyEq_literalFull,
    hphase] with qa hqDomain hPMonic hQMonic hfactorization
      hrootInjective hcoreInjective hcoreEq hphase
  rcases qa with ⟨q, a⟩
  dsimp only [Prod.fst, Prod.snd, qae] at hcoreInjective hcoreEq hphase
  change Nonempty (SpectralDisplacedPositivePhaseSliceAt germ (q, a))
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
      0 < spectralParametricLiteralFullPhaseWeightP source q a
        point.epsilon i := by
    intro i
    induction i using Fin.lastCases with
    | cast i =>
        simp only [spectralParametricLiteralFullPhaseWeightP,
          adaptedSnocWeight, Fin.lastCases_castSucc]
        rw [← spectralParametricBoundedPhaseWeightP_eq_literal
          source q a point.epsilon i point.epsilon_pos.ne'
          holdInjective hrightGap]
        exact hphase.1 i
    | last =>
        simp only [spectralParametricLiteralFullPhaseWeightP,
          adaptedSnocWeight, Fin.lastCases_last]
        rw [spectralParametricFarPhaseWeightP_eq_pow_mul_scaled
          source q a point.epsilon point.epsilon_pos.ne'
          (source.Q_monic_on q hqDomain).natDegree_eq.le]
        exact mul_pos (pow_pos point.epsilon_pos _) hphase.2.2.1
  have hliteralQ : ∀ i : Fin (r + 3),
      0 < spectralParametricLiteralFullPhaseWeightQ source q a
        point.epsilon i := by
    intro i
    induction i using Fin.lastCases with
    | cast i =>
        simp only [spectralParametricLiteralFullPhaseWeightQ,
          adaptedSnocWeight, Fin.lastCases_castSucc]
        rw [← spectralParametricBoundedPhaseWeightQ_eq_literal
          source q a point.epsilon i point.epsilon_pos.ne'
          holdInjective hrightGap]
        exact hphase.2.1 i
    | last =>
        simp only [spectralParametricLiteralFullPhaseWeightQ,
          adaptedSnocWeight, Fin.lastCases_last]
        rw [spectralParametricFarPhaseWeightQ_eq_mul_scaled
          source q a point.epsilon point.epsilon_pos.ne'
          (source.P_monic_on q hqDomain).natDegree_eq.le]
        exact mul_pos point.epsilon_pos hphase.2.2.2
  have hphaseP := spectralParametricFactorPhaseWeightP_eq_literalFull
    source q a point.epsilon factor rfl hfactorCoreLiteral
  have hphaseQ := spectralParametricFactorPhaseWeightQ_eq_literalFull
    source q a point.epsilon factor rfl hfactorCoreLiteral
  let target : PositiveScalarPhaseConfiguration (r + 1) :=
    { factor := factor
      degree_ge_two := source.restart_succ_ge_two
      recovery := a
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

end

end ProofProject
