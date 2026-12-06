module

public import ProofProject.SixNodeExternalMovingPhysicalQRegularity
public import ProofProject.SixNodeCompletionClusterMovingRootRegularity

@[expose] public section


/-!
# Moving physical coordinates on completion cluster points

At a zero-external cluster point, the exact two-block returned core is the
cluster core itself.  Its recovered roots are the separated fixed-pair roots,
and its explicit affine normal vanishes.  Consequently the moving
root gap is positive, both moving returned normals vanish, and differentiation
of either normalized source introduces no denominator-derivative term.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Fixed-pair base identities -/

/-- The zero-external return fixes every regular completion
fixed-pair core. This remains valid on its support faces. -/
theorem SixNodeCompletionClusterFixedPairData.externalReturnedCoreJointChart_zero_eq_self
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H t : ℝ}
    (eta : ι → ℝ) (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H) :
    sixNodeExternalReturnedCoreJointChart mu eta ((w, t), 0) = w := by
  have hH : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact hHpos.ne'
  have hJ : threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0 :=
    d.next_energy_pos.ne'
  have hJH : threeStepWeightEnergy mu (threeStepWeightMap mu w) =
      threeStepWeightEnergy mu w :=
    (sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hord.injective
      d.det_ne hH d.next_det_ne hJ d.fixedSheet).1
  have hreturn : threeStepWeightReturn mu w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hord.injective d.det_ne hH d.next_det_ne hJ d.fixedSheet
  change sixNodeExternalReturnedCoreChart mu eta w 0 = w
  rw [sixNodeExternalReturnedCoreChart_zero_eq_mul_return
    eta hH d.next_det_ne d.raw_det_ne hJ]
  rw [hreturn, hJH]
  simp [hH]

/-- At a fixed-pair cluster core, the returned moving-root gap is
exactly the separation of the two recovered roots. -/
theorem SixNodeCompletionClusterFixedPairData.externalReturnedMovingRootGapJoint_eq
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H t : ℝ}
    (eta : ι → ℝ) (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H) :
    sixNodeExternalReturnedMovingRootGapJoint mu eta ((w, t), 0) =
      d.upperRoot - d.lowerRoot := by
  have hcore :
      sixNodeExternalReturnedCoreJointChart mu eta ((w, t), 0) = w :=
    d.externalReturnedCoreJointChart_zero_eq_self eta hord hHpos
  have hrs : d.lowerRoot < d.upperRoot :=
    d.lowerRoot_mem.2.trans_lt
      (hord.2.2.1.trans_le d.upperRoot_mem.1)
  have hlower :
      sixNodeExternalReturnedLowerRootJoint mu eta ((w, t), 0) =
        d.lowerRoot := by
    unfold sixNodeExternalReturnedLowerRootJoint
      sixNodeExternalReturnedQuadraticCoefficientsJoint
    rw [hcore]
    apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic mu w).coeff 0 = _
      rw [d.recovered_eq]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic mu w).coeff 1 = _
      rw [d.recovered_eq]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  have hupper :
      sixNodeExternalReturnedUpperRootJoint mu eta ((w, t), 0) =
        d.upperRoot := by
    unfold sixNodeExternalReturnedUpperRootJoint
      sixNodeExternalReturnedQuadraticCoefficientsJoint
    rw [hcore]
    apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic mu w).coeff 0 = _
      rw [d.recovered_eq]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic mu w).coeff 1 = _
      rw [d.recovered_eq]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  unfold sixNodeExternalReturnedMovingRootGapJoint
  rw [hlower, hupper]

/-- Positivity, hence nonvanishing, of the gap at a fixed-pair
completion cluster core. -/
theorem SixNodeCompletionClusterFixedPairData.externalReturnedMovingRootGapJoint_pos
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H t : ℝ}
    (eta : ι → ℝ) (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H) :
    0 < sixNodeExternalReturnedMovingRootGapJoint mu eta ((w, t), 0) := by
  rw [d.externalReturnedMovingRootGapJoint_eq eta hord hHpos]
  exact sub_pos.mpr <|
    d.lowerRoot_mem.2.trans_lt
      (hord.2.2.1.trans_le d.upperRoot_mem.1)

/-- Both moving returned normals vanish at a completion fixed-pair point.
The endpoint coordinate is immaterial because the whole affine factor normal
is the zero polynomial. -/
theorem SixNodeCompletionClusterFixedPairData.externalReturnedMovingNormalsJoint_zero
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H t : ℝ}
    (eta : ι → ℝ) (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H) :
    sixNodeExternalReturnedMovingUpperNormalJoint mu eta ((w, t), 0) = 0 ∧
      sixNodeExternalReturnedMovingLowerNormalJoint mu eta ((w, t), 0) = 0 := by
  have hcore :
      sixNodeExternalReturnedCoreJointChart mu eta ((w, t), 0) = w :=
    d.externalReturnedCoreJointChart_zero_eq_self eta hord hHpos
  have hnormal : sixNodeExplicitFactorNormal mu w = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      d.fixedSheet d.recovered_eq
  constructor
  · unfold sixNodeExternalReturnedMovingUpperNormalJoint
      sixNodeExplicitFactorNormalJointEval
    simp only [Function.comp_apply]
    rw [hcore, hnormal]
    simp
  · unfold sixNodeExternalReturnedMovingLowerNormalJoint
      sixNodeExplicitFactorNormalJointEval
    simp only [Function.comp_apply]
    rw [hcore, hnormal]
    simp

/-! ## Completion-cluster lift -/

/-- Every point of the zero-external moving completion cluster has a
regular physical coordinate, a positive returned root gap, and
vanishing upper and lower moving returned normals. -/
theorem sixNodeCompletionZeroExternalMovingCluster_physicalQ_facts
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (t : ℕ → ℝ)
    {p : SixNodeExternalReturnPoint ι}
    (hp : p ∈ sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N t) :
    SixNodeExternalReturnedMovingPhysicalQRegular
        (orderedCompletionSpectrum hlam completion hcard) lam p ∧
      0 < sixNodeExternalReturnedMovingRootGapJoint
        (orderedCompletionSpectrum hlam completion hcard) lam p ∧
      sixNodeExternalReturnedMovingUpperNormalJoint
          (orderedCompletionSpectrum hlam completion hcard) lam p = 0 ∧
        sixNodeExternalReturnedMovingLowerNormalJoint
          (orderedCompletionSpectrum hlam completion hcard) lam p = 0 := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  let r : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam completion hcard
  obtain ⟨base, hbase, rfl⟩ := hp
  rcases base with ⟨w, t₀⟩
  have hwCluster : MapClusterPt w atTop r := by
    exact
      SixNodePseudoOrbitFactorSequenceData.completionWeight_cluster_of_pairedCluster
        (hlam := hlam) (completion := completion) (hcard := hcard)
        (N := N) (rho := t) hbase
  obtain ⟨d⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hwCluster
  have hord : SixNodeStrictOrder mu := by
    have hs := orderedCompletionSpectrum_strictMono
      hlam completion hcard
    exact ⟨hs (by decide), hs (by decide), hs (by decide),
      hs (by decide), hs (by decide)⟩
  have hrootRegular : SixNodeExternalReturnedMovingRootRegular
      mu lam ((w, t₀), 0) :=
    sixNodeCompletionClusterFixedPair_movingRootRegular
      (lam := lam) lam hord completion.energy_pos d
  have hgap : 0 < sixNodeExternalReturnedMovingRootGapJoint
      mu lam ((w, t₀), 0) :=
    d.externalReturnedMovingRootGapJoint_pos
      lam hord completion.energy_pos
  have hnormals :
      sixNodeExternalReturnedMovingUpperNormalJoint
          mu lam ((w, t₀), 0) = 0 ∧
        sixNodeExternalReturnedMovingLowerNormalJoint
          mu lam ((w, t₀), 0) = 0 :=
    d.externalReturnedMovingNormalsJoint_zero
      lam hord completion.energy_pos
  exact ⟨⟨hrootRegular, hgap.ne'⟩, hgap, hnormals⟩

/-- Positive returned gap on the actual moving cluster set. -/
theorem sixNodeCompletionZeroExternalMovingCluster_returnedMovingRootGap_pos
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (t : ℕ → ℝ)
    {p : SixNodeExternalReturnPoint ι}
    (hp : p ∈ sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N t) :
    0 < sixNodeExternalReturnedMovingRootGapJoint
      (orderedCompletionSpectrum hlam completion hcard) lam p :=
  (sixNodeCompletionZeroExternalMovingCluster_physicalQ_facts
    hlam hblock hnonzero completion hcard N t hp).2.1

/-- Nonvanishing spelling of the preceding positive-gap theorem. -/
theorem sixNodeCompletionZeroExternalMovingCluster_returnedMovingRootGap_ne
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (t : ℕ → ℝ)
    {p : SixNodeExternalReturnPoint ι}
    (hp : p ∈ sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N t) :
    sixNodeExternalReturnedMovingRootGapJoint
      (orderedCompletionSpectrum hlam completion hcard) lam p ≠ 0 :=
  (sixNodeCompletionZeroExternalMovingCluster_returnedMovingRootGap_pos
    hlam hblock hnonzero completion hcard N t hp).ne'

/-- The upper moving returned normal vanishes on the cluster set. -/
theorem sixNodeCompletionZeroExternalMovingCluster_upperMovingNormalJoint_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (t : ℕ → ℝ)
    {p : SixNodeExternalReturnPoint ι}
    (hp : p ∈ sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N t) :
    sixNodeExternalReturnedMovingUpperNormalJoint
      (orderedCompletionSpectrum hlam completion hcard) lam p = 0 :=
  (sixNodeCompletionZeroExternalMovingCluster_physicalQ_facts
    hlam hblock hnonzero completion hcard N t hp).2.2.1

/-- The lower moving returned normal vanishes on the cluster set. -/
theorem sixNodeCompletionZeroExternalMovingCluster_lowerMovingNormalJoint_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (t : ℕ → ℝ)
    {p : SixNodeExternalReturnPoint ι}
    (hp : p ∈ sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N t) :
    sixNodeExternalReturnedMovingLowerNormalJoint
      (orderedCompletionSpectrum hlam completion hcard) lam p = 0 :=
  (sixNodeCompletionZeroExternalMovingCluster_physicalQ_facts
    hlam hblock hnonzero completion hcard N t hp).2.2.2

/-- The combined moving physical-coordinate regularity theorem on the
zero-external completion cluster. -/
theorem sixNodeCompletionZeroExternalMovingCluster_physicalQRegular
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (t : ℕ → ℝ)
    {p : SixNodeExternalReturnPoint ι}
    (hp : p ∈ sixNodeCompletionZeroExternalMovingClusterSet
      hlam completion hcard N t) :
    SixNodeExternalReturnedMovingPhysicalQRegular
      (orderedCompletionSpectrum hlam completion hcard) lam p :=
  (sixNodeCompletionZeroExternalMovingCluster_physicalQ_facts
    hlam hblock hnonzero completion hcard N t hp).1

end

end ProofProject
