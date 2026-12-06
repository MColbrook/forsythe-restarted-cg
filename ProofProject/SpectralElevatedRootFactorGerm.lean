module

public import ProofProject.SpectralElevatableHopfConfiguration
public import ProofProject.OneStepScalarPhasePositivity

@[expose] public section


/-!
# The root/factor layer of elevation

This module treats part (i) of the successor construction. It
forgets no root labels: the `Delta` roots are followed by the `H` roots, so
the generic fixed-parameter elevation theorem can be applied without
reconstructing a partition after the fact.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 1000000

theorem SpectralElevatableHopfConfiguration.restart_ge_two
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    2 ≤ r := by
  have hr := source.restart_ge_four
  omega

private theorem finprod_cast_eq {n m : ℕ} {M : Type*} [CommMonoid M]
    (h : n = m) (f : Fin m → M) :
    (∏ i : Fin n, f (Fin.cast h i)) = ∏ i : Fin m, f i :=
  Fin.prod_congr' f h

/-- Full equality-sheet root list of a scalar germ at its
selected parameter, in `Delta`-then-`H` order. -/
def SpectralElevatableHopfConfiguration.equalityRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    Fin (2 * r) → ℝ :=
  let size : 2 * r = (r + 2) + (r - 2) := by
    have hr := source.restart_ge_four
    omega
  let joined : Fin ((r + 2) + (r - 2)) → ℝ :=
    Fin.append (source.germ.coreRoot source.parameter)
      (source.removedRoot source.parameter)
  joined ∘ Fin.cast size

theorem SpectralElevatableHopfConfiguration.equalityRoot_injective
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Function.Injective source.equalityRoot := by
  apply (Fin.append_injective_iff.mpr
    ⟨source.coreRoot_injective_on source.parameter source.parameter_mem,
      source.removedRoot_injective_on source.parameter source.parameter_mem,
      source.core_removed_ne_on source.parameter source.parameter_mem⟩).comp
  exact Fin.cast_injective _

/-- The fixed-parameter equality-factor configuration underlying the
analytic germ. -/
def SpectralElevatableHopfConfiguration.scalarFactorAtParameter
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ScalarEqualityFactorConfiguration r where
  P := source.P source.parameter
  Q := source.Q source.parameter
  C0 := source.C0
  root := source.equalityRoot
  P_monic := source.P_monic_on source.parameter source.parameter_mem
  Q_monic := source.Q_monic_on source.parameter source.parameter_mem
  C0_pos := source.C0_pos
  root_injective := source.equalityRoot_injective
  factorization := by
    rw [source.factorization_on source.parameter source.parameter_mem]
    let core : Fin (r + 2) → ℝ :=
      source.germ.coreRoot source.parameter
    let hidden : Fin (r - 2) → ℝ :=
      source.removedRoot source.parameter
    let joined : Fin ((r + 2) + (r - 2)) → ℝ :=
      Fin.append core hidden
    let factor : Fin ((r + 2) + (r - 2)) → ℝ[X] :=
      fun i ↦ X - C (joined i)
    have hr := source.restart_ge_four
    let size : 2 * r = (r + 2) + (r - 2) := by omega
    have hcast :
        (∏ i : Fin (2 * r),
          (X - C (source.equalityRoot i))) =
        ∏ i : Fin ((r + 2) + (r - 2)), factor i := by
      change (∏ i : Fin (2 * r), factor (Fin.cast size i)) =
        ∏ i : Fin ((r + 2) + (r - 2)), factor i
      exact finprod_cast_eq size factor
    rw [hcast, Fin.prod_univ_add]
    simp only [scalarHopfDelta, scalarHopfH, factor, joined, core,
      hidden, Fin.append_left, Fin.append_right]

theorem SpectralElevatableHopfConfiguration.scalarFactor_coreRoot
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) :
    source.scalarFactorAtParameter.coreRoot source.restart_ge_two i =
      source.germ.coreRoot source.parameter i := by
  simp [ScalarEqualityFactorConfiguration.coreRoot,
    SpectralElevatableHopfConfiguration.scalarFactorAtParameter,
    SpectralElevatableHopfConfiguration.equalityRoot]

theorem SpectralElevatableHopfConfiguration.scalarFactor_delta
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    source.scalarFactorAtParameter.delta source.restart_ge_two =
      scalarHopfDelta source.germ.coreRoot source.parameter := by
  apply Polynomial.funext
  intro t
  simp only [ScalarEqualityFactorConfiguration.delta, scalarHopfDelta,
    eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_congr rfl
  intro i hi
  change t - source.scalarFactorAtParameter.coreRoot
      source.restart_ge_two i =
    t - source.germ.coreRoot source.parameter i
  rw [source.scalarFactor_coreRoot i]

theorem SpectralElevatableHopfConfiguration.scalarFactor_phaseWeightP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) :
    source.scalarFactorAtParameter.phaseWeightP source.restart_ge_two
        (source.germ.recovery source.parameter) i =
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot
        source.parameter (source.germ.recovery source.parameter) i := by
  simp only [ScalarEqualityFactorConfiguration.phaseWeightP,
    scalarHopfPhaseWeightP]
  rw [source.scalarFactor_coreRoot, source.scalarFactor_delta]
  rfl

theorem SpectralElevatableHopfConfiguration.scalarFactor_phaseWeightQ
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) :
    source.scalarFactorAtParameter.phaseWeightQ source.restart_ge_two
        (source.germ.recovery source.parameter) i =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot
        source.parameter (source.germ.recovery source.parameter) i := by
  simp only [ScalarEqualityFactorConfiguration.phaseWeightQ,
    scalarHopfPhaseWeightQ]
  rw [source.scalarFactor_coreRoot, source.scalarFactor_delta]
  rfl

/-- The exact positive scalar phase configuration extracted from the richer
analytic carrier. -/
def SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    PositiveScalarPhaseConfiguration r where
  factor := source.scalarFactorAtParameter
  degree_ge_two := by
    have hr := source.restart_ge_four
    omega
  recovery := source.germ.recovery source.parameter
  phaseP_pos := by
    intro i
    rw [source.scalarFactor_phaseWeightP]
    exact source.phaseP_pos i
  phaseQ_pos := by
    intro i
    rw [source.scalarFactor_phaseWeightQ]
    exact source.phaseQ_pos i

/-- Root/factor/positive-weight layer already has a partition-preserving fixed-parameter successor for every rich carrier. -/
theorem SpectralElevatableHopfConfiguration.exists_elevatedPositiveScalarPhase
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (PositiveScalarPhaseConfiguration (r + 1)) :=
  source.positiveScalarPhaseAtParameter.exists_elevated

/-! ## Retaining the actual distance -/

/-- A positive scalar successor together with the finite distance used to
construct it. This is the information erased by the convenient
`Nonempty`-only scalar elevation theorem but needed by estimates. -/
structure PositiveScalarPhaseElevationWitness {r : ℕ}
    (source : PositiveScalarPhaseConfiguration r) where
  distance : ℝ
  distance_pos : 0 < distance
  target : PositiveScalarPhaseConfiguration (r + 1)
  target_P_eq : target.factor.P =
    oneStepElevatedP distance source.factor.P
  target_Q_eq : target.factor.Q =
    oneStepElevatedQ distance source.factor.Q
  target_C0_eq : target.factor.C0 =
    oneStepElevatedC distance source.factor.C0
  target_recovery_eq : target.recovery = source.recovery
  target_root_eq : target.factor.root =
    oneStepFactorPartitionedMinusSheetRoots source.degree_ge_two
      source.factor.P_monic source.factor.Q_monic source.factor.C0
      source.factor.root source.factor.root_simple distance⁻¹

/-- Every sufficiently small positive inverse distance produces a
distance-retaining fixed-parameter positive scalar successor. -/
theorem PositiveScalarPhaseConfiguration.elevationWitness_eventually
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      ∃ witness : PositiveScalarPhaseElevationWitness data,
        witness.distance = epsilon⁻¹ := by
  let factor := data.factor
  let hr := data.degree_ge_two
  have hwitness := factor.oneStepElevationWitness_eventually hr
  have hbounded := data.oneStepContinuedPhaseWeights_eventually_pos
  have holdLeft := oneStepOldRootFamily_eventually_lt_leftNewRoot
    hr factor.P_monic factor.Q_monic factor.C0 1 factor.root
      factor.root_simple
  have hstraddle := oneStepMinusNewRoots_eventually_straddle_phase_roots
    hr factor.P_monic factor.Q_monic factor.C0_pos
  have hrecovery :=
    (oneStepRightNewRoot_tendsto_atTop hr factor.P_monic factor.Q_monic
      factor.C0 1).eventually_gt_atTop data.recovery
  have hPright := oneStepRightNewRoot_eventually_monic_eval_pos
    hr factor.P_monic factor.Q_monic factor.P_monic factor.C0 1
  have hQright := oneStepRightNewRoot_eventually_monic_eval_pos
    hr factor.P_monic factor.Q_monic factor.Q_monic factor.C0 1
  have hall : ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      (Function.Injective
          (oneStepFactorPartitionedMinusSheetRoots
            hr factor.P_monic factor.Q_monic factor.C0 factor.root
              factor.root_simple epsilon) ∧
        oneStepElevatedP epsilon⁻¹ factor.P *
              oneStepElevatedQ epsilon⁻¹ factor.Q -
              C (oneStepElevatedC epsilon⁻¹ factor.C0) =
            ∏ i : Fin (2 * r + 2),
              (X - C (oneStepFactorPartitionedMinusSheetRoots
                hr factor.P_monic factor.Q_monic factor.C0 factor.root
                  factor.root_simple epsilon (Fin.cast (by omega) i))) ∧
        0 < epsilon) ∧
      ((∀ i, 0 < factor.oneStepContinuedPhaseWeightP
          hr data.recovery epsilon i) ∧
        (∀ i, 0 < factor.oneStepContinuedPhaseWeightQ
          hr data.recovery epsilon i)) ∧
      (∀ i, oneStepNormalizedElevationOldRootFamily
          factor.P factor.Q factor.C0 1 factor.root factor.root_simple
            epsilon i <
        oneStepLeftNewRoot hr factor.P_monic factor.Q_monic
          factor.C0 1 epsilon) ∧
      (oneStepLeftNewRoot hr factor.P_monic factor.Q_monic
          factor.C0 1 epsilon < epsilon⁻¹ ∧
        epsilon⁻¹ + 1 < oneStepRightNewRoot hr factor.P_monic
          factor.Q_monic factor.C0 1 epsilon) ∧
      data.recovery < oneStepRightNewRoot hr factor.P_monic
        factor.Q_monic factor.C0 1 epsilon ∧
      0 < factor.P.eval (oneStepRightNewRoot hr factor.P_monic
        factor.Q_monic factor.C0 1 epsilon) ∧
      0 < factor.Q.eval (oneStepRightNewRoot hr factor.P_monic
        factor.Q_monic factor.C0 1 epsilon) := by
    filter_upwards [hwitness, hbounded, holdLeft, hstraddle,
      hrecovery, hPright, hQright] with epsilon hwitness hbounded
        holdLeft hstraddle hrecovery hPright hQright
    exact ⟨hwitness, hbounded, holdLeft, hstraddle, hrecovery,
      hPright, hQright⟩
  filter_upwards [hall] with epsilon hAll
  rcases hAll with ⟨⟨hrootInjective, hfactorization, hepsilon⟩,
    hbounded, holdLeft, hstraddle, hrecovery, hPright, hQright⟩
  let next := factor.elevated hr epsilon hrootInjective
    hfactorization hepsilon
  let roots := factor.oneStepContinuedCoreRoot hr epsilon
  let left := oneStepLeftNewRoot hr factor.P_monic factor.Q_monic
    factor.C0 1 epsilon
  let right := oneStepRightNewRoot hr factor.P_monic factor.Q_monic
    factor.C0 1 epsilon
  have hcore : next.coreRoot (by omega) = Fin.snoc roots right := by
    exact factor.elevated_coreRoot_fun hr epsilon hrootInjective
      hfactorization hepsilon
  have hrootsLtLeft : ∀ i, roots i < left := by
    intro i
    let split : (r + 2) + (r - 2) = 2 * r := by omega
    exact holdLeft (Fin.cast split (Fin.castAdd (r - 2) i))
  have hrootsLtRight : ∀ i, roots i < right := by
    intro i
    exact ((hrootsLtLeft i).trans hstraddle.1).trans
      (lt_add_one epsilon⁻¹) |>.trans hstraddle.2
  have hnodalLast :
      0 < Lagrange.nodalWeight Finset.univ
        (Fin.snoc roots right) (Fin.last (r + 2)) :=
    lagrange_nodalWeight_fin_snoc_last_pos roots right hrootsLtRight
  let target : PositiveScalarPhaseConfiguration (r + 1) :=
    { factor := next
      degree_ge_two := by omega
      recovery := data.recovery
      phaseP_pos := by
        intro k
        induction k using Fin.lastCases with
        | cast i =>
            rw [factor.elevated_phaseWeightP_castSucc_eq hr data.recovery
              epsilon hrootInjective hfactorization hepsilon i]
            apply mul_pos (hbounded.1 i)
            apply div_pos_of_neg_of_neg
            · exact sub_neg.mpr
                ((hrootsLtLeft i).trans hstraddle.1 |>.trans
                  (lt_add_one epsilon⁻¹))
            · exact sub_neg.mpr (hrootsLtRight i)
        | last =>
            rw [next.phaseWeightP_eq_nodalWeight (by omega)
              data.recovery (Fin.last (r + 2)), hcore]
            simp only [Fin.snoc_last]
            rw [show next.Q = oneStepElevatedQ epsilon⁻¹ factor.Q by rfl,
              oneStepElevatedQ, eval_mul, eval_sub, eval_X, eval_C]
            exact mul_pos
              (mul_pos (sub_pos.mpr hrecovery)
                (mul_pos (sub_pos.mpr hstraddle.2) hQright))
              hnodalLast
      phaseQ_pos := by
        intro k
        induction k using Fin.lastCases with
        | cast i =>
            rw [factor.elevated_phaseWeightQ_castSucc_eq hr data.recovery
              epsilon hrootInjective hfactorization hepsilon i]
            apply mul_pos (hbounded.2 i)
            apply div_pos_of_neg_of_neg
            · exact sub_neg.mpr ((hrootsLtLeft i).trans hstraddle.1)
            · exact sub_neg.mpr (hrootsLtRight i)
        | last =>
            rw [next.phaseWeightQ_eq_nodalWeight (by omega)
              data.recovery (Fin.last (r + 2)), hcore]
            simp only [Fin.snoc_last]
            rw [show next.P = oneStepElevatedP epsilon⁻¹ factor.P by rfl,
              oneStepElevatedP, eval_mul, eval_sub, eval_X, eval_C]
            have hrightR : epsilon⁻¹ < right := by linarith [hstraddle.2]
            exact mul_pos
              (mul_pos (sub_pos.mpr hrecovery)
                (mul_pos (sub_pos.mpr hrightR) hPright))
              hnodalLast }
  refine ⟨⟨epsilon⁻¹, inv_pos.mpr hepsilon, target, ?_, ?_, ?_, ?_, ?_⟩,
    rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · dsimp [target, next, factor, hr]
    simp only [inv_inv]
    funext i
    exact ScalarEqualityFactorConfiguration.elevated_root
      data.degree_ge_two data.factor epsilon hrootInjective
        hfactorization hepsilon i

/-- Distance-retaining version of fixed-parameter positive scalar
elevation. -/
theorem PositiveScalarPhaseConfiguration.exists_elevationWitness
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    Nonempty (PositiveScalarPhaseElevationWitness data) := by
  rcases data.elevationWitness_eventually.exists with
    ⟨_epsilon, witness, _hdistance⟩
  exact ⟨witness⟩

/-- The root/factor successor of a carrier, now with its
actual distant-node parameter exposed. -/
theorem SpectralElevatableHopfConfiguration.exists_elevatedRootFactorWitness
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Nonempty (PositiveScalarPhaseElevationWitness
      source.positiveScalarPhaseAtParameter) :=
  source.positiveScalarPhaseAtParameter.exists_elevationWitness

end

end ProofProject
