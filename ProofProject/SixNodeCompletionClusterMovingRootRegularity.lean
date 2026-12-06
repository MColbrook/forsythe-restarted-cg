module

public import ProofProject.SixNodeCompletionClusterFixedPairRegularity
public import ProofProject.SixNodeCompletionExternalMovingRootConormalLaw
public import ProofProject.SixNodeSignedEndpointReconstructedReturn

@[expose] public section


namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {completion : ThreeStepCompletionData lam y}
  {hcard : completion.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
  {factorData : SixNodePseudoOrbitFactorSequenceData
    (orderedCompletionSpectrum hlam completion hcard)
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
    rho sigma rhoReturn sigmaReturn}

theorem completionWeight_cluster_of_pairedCluster
    {w : Fin 6 → ℝ} {t : ℝ}
    (hq : MapClusterPt (w, t) atTop (fun n ↦
      (orderedCompletionRetraction hlam completion hcard (N + n), rho n))) :
    MapClusterPt w atTop
      (orderedCompletionRetraction hlam completion hcard) := by
  obtain ⟨phi, hphi, hsub⟩ := hq.tendsto_subseq
  have hwSub : Tendsto
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        (N + phi n)) atTop (nhds w) := by
    simpa [Function.comp_def] using
      (continuous_fst.tendsto (w, t)).comp hsub
  have hwTailCluster : MapClusterPt w atTop
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n)) := by
    exact hwSub.mapClusterPt.of_comp hphi.tendsto_atTop
  have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat N
  exact hwTailCluster.of_comp hshift

private theorem fixedPair_lower_lt_upper
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H) :
    d.lowerRoot < d.upperRoot :=
  d.lowerRoot_mem.2.trans_lt
    (hord.2.2.1.trans_le d.upperRoot_mem.1)

theorem lowerRoot_eq_clusterFixedPairData
    {w : Fin 6 → ℝ} {t : ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hq : MapClusterPt (w, t) atTop (fun n ↦
      (orderedCompletionRetraction hlam completion hcard (N + n), rho n)))
    (d : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) w
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy) :
    t = d.lowerRoot := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let r : ℕ → Fin 6 → ℝ := orderedCompletionRetraction hlam completion hcard
  let kc : (Fin 6 → ℝ) → Fin 2 → ℝ :=
    sixNodeExplicitRecoveredQuadraticCoefficients mu
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hord : SixNodeStrictOrder mu := by
    have hs := orderedCompletionSpectrum_strictMono hlam completion hcard
    exact ⟨hs (by decide), hs (by decide), hs (by decide),
      hs (by decide), hs (by decide)⟩
  have hrs : d.lowerRoot < d.upperRoot :=
    fixedPair_lower_lt_upper hord d
  have hH : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact completion.energy_pos.ne'
  have hk0 : kc w 0 = d.lowerRoot * d.upperRoot := by
    change (sixNodeExplicitRecoveredQuadratic mu w).coeff 0 = _
    rw [d.recovered_eq]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  have hk1 : kc w 1 = -(d.lowerRoot + d.upperRoot) := by
    change (sixNodeExplicitRecoveredQuadratic mu w).coeff 1 = _
    rw [d.recovered_eq]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  have hdisc : sixNodeQuadraticDiscriminant (kc w) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (kc w) =
        (d.upperRoot - d.lowerRoot) ^ 2 := by
      simp [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  obtain ⟨phi, hphi, hsub⟩ := hq.tendsto_subseq
  have hwSub : Tendsto (fun n ↦ r (N + phi n)) atTop (nhds w) := by
    simpa [r, Function.comp_def] using
      (continuous_fst.tendsto (w, t)).comp hsub
  have htSub : Tendsto (rho ∘ phi) atTop (nhds t) := by
    simpa [Function.comp_def] using
      (continuous_snd.tendsto (w, t)).comp hsub
  have hkcSub : Tendsto (fun n ↦ kc (r (N + phi n))) atTop
      (nhds (kc w)) := by
    rw [tendsto_pi_nhds]
    intro j
    exact ((contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hmu d.det_ne hH (j : ℕ)).continuousAt.tendsto).comp hwSub
  have hrootSub : Tendsto
      (fun n ↦ sixNodeLowerRootOfCoefficients (kc (r (N + phi n))))
      atTop (nhds (sixNodeLowerRootOfCoefficients (kc w))) :=
    (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).continuousAt.tendsto.comp
      hkcSub
  have hrootEq (n : ℕ) :
      sixNodeLowerRootOfCoefficients (kc (r (N + phi n))) = rho (phi n) := by
    apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic mu (r (N + phi n))).coeff 0 = _
      rw [factorData.explicitRecoveredQuadratic_factorization hmu (phi n)]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic mu (r (N + phi n))).coeff 1 = _
      rw [factorData.explicitRecoveredQuadratic_factorization hmu (phi n)]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (factorData.root0 (phi n)).2.1.2.trans
        (hord.2.2.1.trans (factorData.root0 (phi n)).2.2.1)
  have hrootLimit : Tendsto (rho ∘ phi) atTop
      (nhds (sixNodeLowerRootOfCoefficients (kc w))) := by
    simpa [Function.comp_def, hrootEq] using hrootSub
  have ht : t = sixNodeLowerRootOfCoefficients (kc w) :=
    tendsto_nhds_unique htSub hrootLimit
  exact ht.trans (sixNodeLowerRootOfCoefficients_eq hk0 hk1 hrs)

theorem upperRoot_eq_clusterFixedPairData
    {w : Fin 6 → ℝ} {t : ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hq : MapClusterPt (w, t) atTop (fun n ↦
      (orderedCompletionRetraction hlam completion hcard (N + n), sigma n)))
    (d : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) w
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy) :
    t = d.upperRoot := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let r : ℕ → Fin 6 → ℝ := orderedCompletionRetraction hlam completion hcard
  let kc : (Fin 6 → ℝ) → Fin 2 → ℝ :=
    sixNodeExplicitRecoveredQuadraticCoefficients mu
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hord : SixNodeStrictOrder mu := by
    have hs := orderedCompletionSpectrum_strictMono hlam completion hcard
    exact ⟨hs (by decide), hs (by decide), hs (by decide),
      hs (by decide), hs (by decide)⟩
  have hrs : d.lowerRoot < d.upperRoot :=
    fixedPair_lower_lt_upper hord d
  have hH : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact completion.energy_pos.ne'
  have hk0 : kc w 0 = d.lowerRoot * d.upperRoot := by
    change (sixNodeExplicitRecoveredQuadratic mu w).coeff 0 = _
    rw [d.recovered_eq]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  have hk1 : kc w 1 = -(d.lowerRoot + d.upperRoot) := by
    change (sixNodeExplicitRecoveredQuadratic mu w).coeff 1 = _
    rw [d.recovered_eq]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  have hdisc : sixNodeQuadraticDiscriminant (kc w) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (kc w) =
        (d.upperRoot - d.lowerRoot) ^ 2 := by
      simp [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  obtain ⟨phi, hphi, hsub⟩ := hq.tendsto_subseq
  have hwSub : Tendsto (fun n ↦ r (N + phi n)) atTop (nhds w) := by
    simpa [r, Function.comp_def] using
      (continuous_fst.tendsto (w, t)).comp hsub
  have htSub : Tendsto (sigma ∘ phi) atTop (nhds t) := by
    simpa [Function.comp_def] using
      (continuous_snd.tendsto (w, t)).comp hsub
  have hkcSub : Tendsto (fun n ↦ kc (r (N + phi n))) atTop
      (nhds (kc w)) := by
    rw [tendsto_pi_nhds]
    intro j
    exact ((contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hmu d.det_ne hH (j : ℕ)).continuousAt.tendsto).comp hwSub
  have hrootSub : Tendsto
      (fun n ↦ sixNodeUpperRootOfCoefficients (kc (r (N + phi n))))
      atTop (nhds (sixNodeUpperRootOfCoefficients (kc w))) :=
    (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).continuousAt.tendsto.comp
      hkcSub
  have hrootEq (n : ℕ) :
      sixNodeUpperRootOfCoefficients (kc (r (N + phi n))) = sigma (phi n) := by
    apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic mu (r (N + phi n))).coeff 0 = _
      rw [factorData.explicitRecoveredQuadratic_factorization hmu (phi n)]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic mu (r (N + phi n))).coeff 1 = _
      rw [factorData.explicitRecoveredQuadratic_factorization hmu (phi n)]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (factorData.root0 (phi n)).2.1.2.trans
        (hord.2.2.1.trans (factorData.root0 (phi n)).2.2.1)
  have hrootLimit : Tendsto (sigma ∘ phi) atTop
      (nhds (sixNodeUpperRootOfCoefficients (kc w))) := by
    simpa [Function.comp_def, hrootEq] using hrootSub
  have ht : t = sixNodeUpperRootOfCoefficients (kc w) :=
    tendsto_nhds_unique htSub hrootLimit
  exact ht.trans (sixNodeUpperRootOfCoefficients_eq hk0 hk1 hrs)

end SixNodePseudoOrbitFactorSequenceData

/-- The zero-external moving return is regular at every completion
cluster fixed-pair point, including all four endpoint faces and corners. -/
theorem sixNodeCompletionClusterFixedPair_movingRootRegular
    {lam : ι → ℝ} (eta : ι → ℝ)
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H t : ℝ}
    (hord : SixNodeStrictOrder mu)
    (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H) :
    SixNodeExternalReturnedMovingRootRegular mu eta ((w, t), 0) := by
  have hmu : Function.Injective mu := hord.injective
  have hH : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact hHpos.ne'
  have hJ : threeStepWeightEnergy mu (threeStepWeightMap mu w) ≠ 0 :=
    d.next_energy_pos.ne'
  have hJH : threeStepWeightEnergy mu (threeStepWeightMap mu w) =
      threeStepWeightEnergy mu w :=
    (sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hmu d.det_ne hH d.next_det_ne hJ d.fixedSheet).1
  have hreturn : threeStepWeightReturn mu w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hmu d.det_ne hH d.next_det_ne hJ d.fixedSheet
  have hchart : sixNodeExternalReturnedCoreChart mu eta w 0 = w := by
    rw [sixNodeExternalReturnedCoreChart_zero_eq_mul_return
      eta hH d.next_det_ne d.raw_det_ne hJ]
    rw [hreturn, hJH]
    simp [hH]
  have hrawAmbient :
      (finiteMomentGram 3 (sixNodeExternalAmbientSpectrum mu eta)
        (threeStepUnnormalizedNextWeight
          (sixNodeExternalAmbientSpectrum mu eta)
          (sixNodeExternalAmbientWeight w 0))).det ≠ 0 := by
    rw [threeStepUnnormalizedNextWeight_sixNodeExternalAmbientWeight_zero]
    have heq : finiteMomentGram 3
        (sixNodeExternalAmbientSpectrum mu eta)
        (fun x : Sum (Fin 6) ι => match x with
          | Sum.inl i => threeStepUnnormalizedNextWeight mu w i
          | Sum.inr _ => 0) =
        finiteMomentGram 3 mu (threeStepUnnormalizedNextWeight mu w) := by
      ext j k
      simp [finiteMomentGram, Fintype.sum_sum_type,
        sixNodeExternalAmbientSpectrum]
    have hdetEq := congrArg Matrix.det heq
    intro hz
    apply d.raw_det_ne
    rw [← hdetEq]
    exact hz
  have hjoint : SixNodeExternalReturnedJointRegular mu eta ((w, t), 0) := by
    refine ⟨d.det_ne, hH, ?_⟩
    unfold SixNodeExternalReturnedRegular
    refine ⟨?_, hrawAmbient, ?_, ?_, ?_⟩
    · simpa [finiteMomentGram_sixNodeExternalAmbientWeight_zero]
        using d.det_ne
    · simpa [hchart] using d.det_ne
    · simpa [hchart] using hH
    · simpa [hchart] using d.next_det_ne
  refine ⟨hjoint, ?_⟩
  unfold sixNodeExternalReturnedQuadraticCoefficientsJoint
  rw [show sixNodeExternalReturnedCoreJointChart mu eta ((w, t), 0) = w by
    exact hchart]
  have hrs : d.lowerRoot < d.upperRoot := by
    exact d.lowerRoot_mem.2.trans_lt
      (hord.2.2.1.trans_le d.upperRoot_mem.1)
  have hk0 : sixNodeExplicitRecoveredQuadraticCoefficients mu w 0 =
      d.lowerRoot * d.upperRoot := by
    change (sixNodeExplicitRecoveredQuadratic mu w).coeff 0 = _
    rw [d.recovered_eq]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  have hk1 : sixNodeExplicitRecoveredQuadraticCoefficients mu w 1 =
      -(d.lowerRoot + d.upperRoot) := by
    change (sixNodeExplicitRecoveredQuadratic mu w).coeff 1 = _
    rw [d.recovered_eq]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  have heq : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients mu w) =
      (d.upperRoot - d.lowerRoot) ^ 2 := by
    simp [sixNodeQuadraticDiscriminant, hk0, hk1]
    ring
  rw [heq]
  exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')

end

end ProofProject
