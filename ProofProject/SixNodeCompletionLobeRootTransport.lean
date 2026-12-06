module

public import ProofProject.SixNodeCompletionOneSidedRootConvergence
public import ProofProject.SixNodeCompletionRootRecovery
public import ProofProject.SixNodeNeutralCocycleRootLobes

@[expose] public section


/-!
# Transporting six-node lobe alternatives to labelled root limits

The neutral cocycle is naturally stated on cluster points of the ordered
completion weights, whereas the one-crossing argument produces convergence
of one labelled recovered-quadratic root.  This file synchronizes the two
descriptions.  The exact recovery identity is passed to a common
subsequence, so no continuity of a chosen root chart is needed at an
endpoint.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact six-node recovery survives any common subsequential limit of the
shifted completion weights and its two labelled roots. -/
theorem ThreeStepCompletionData.shifted_sixNode_recovery_identity_at_root_limit
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    {wStar : Fin 6 → ℝ} {rhoStar sigmaStar : ℝ}
    (hw : Tendsto
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + phi n))
      atTop (nhds wStar))
    (hrho : Tendsto (rho ∘ phi) atTop (nhds rhoStar))
    (hsigma : Tendsto (sigma ∘ phi) atTop (nhds sigmaStar))
    (i : Fin 6) :
    wStar i * threeStepLimitEval data.cEven
        (orderedCompletionSpectrum hlam data hcard i) =
      data.energy * sixNodeNodalWeight
          (orderedCompletionSpectrum hlam data hcard) i *
        ((orderedCompletionSpectrum hlam data hcard i - rhoStar) *
          (orderedCompletionSpectrum hlam data hcard i - sigmaStar)) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  let wTail : ℕ → Fin 6 → ℝ := fun n ↦ w (N + n)
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu (wTail n)
  let cubic : ℕ → Polynomial ℝ := fun n ↦
    sixNodeCanonicalCubic mu (wTail n)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hwpos (n : ℕ) (j : Fin 6) : 0 < wTail n j := by
    have hj := (factorData.block n).weight_positive (0 : Fin 4) j
    simpa [mu, wTail, w, sixNodeCanonicalWeightOrbit] using hj
  have henergyFull : Tendsto energy atTop (nhds data.energy) := by
    have h := data.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [energy, wTail, w, mu, Function.comp_def, Nat.add_comm] using htail
  have hcoeffFull : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu (wTail n)) atTop
      (nhds data.cEven) := by
    have h := data.ordered_retraction_coefficients_tendsto_even
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [wTail, w, mu, Function.comp_def, Nat.add_comm] using htail
  have hcubicFull : Tendsto
      (fun n ↦ (cubic n).eval (mu i)) atTop
      (nhds (threeStepLimitEval data.cEven (mu i))) := by
    simpa [cubic, sixNodeCanonicalCubic_eval, threeStepWeightEval] using
      tendsto_threeStepLimitEval_of_coefficients hcoeffFull (mu i)
  have hleft : Tendsto
      (fun n ↦ wTail (phi n) i * (cubic (phi n)).eval (mu i)) atTop
      (nhds (wStar i * threeStepLimitEval data.cEven (mu i))) := by
    have hweight : Tendsto (fun n ↦ wTail (phi n)) atTop
        (nhds wStar) := by
      simpa [wTail, w] using hw
    exact (tendsto_pi_nhds.1 hweight i).mul (hcubicFull.comp hphi)
  have hright : Tendsto
      (fun n ↦ energy (phi n) * sixNodeNodalWeight mu i *
        ((mu i - rho (phi n)) * (mu i - sigma (phi n)))) atTop
      (nhds (data.energy * sixNodeNodalWeight mu i *
        ((mu i - rhoStar) * (mu i - sigmaStar)))) := by
    exact ((henergyFull.comp hphi).mul tendsto_const_nhds).mul
      ((tendsto_const_nhds.sub hrho).mul
        (tendsto_const_nhds.sub hsigma))
  have heq (n : ℕ) :
      wTail (phi n) i * (cubic (phi n)).eval (mu i) =
        energy (phi n) * sixNodeNodalWeight mu i *
          ((mu i - rho (phi n)) * (mu i - sigma (phi n))) := by
    have hid := sixNode_explicit_recovery_identity_of_positive
      hmu (hwpos (phi n)) i
    rw [factorData.explicitRecoveredQuadratic_factorization hmu (phi n)] at hid
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hid
    simpa [energy, cubic] using hid
  simpa [mu] using tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall fun n ↦ (heq n).symm))

/-- A common labelled-root subsequence admits a further completion-weight
subsequence with the same root limits. The resulting weight is a cluster point of the original (unshifted) ordered retraction and satisfies
the limiting recovery identity for that labelled pair. -/
theorem ThreeStepCompletionData.exists_shifted_sixNode_weightCluster_recovery_of_root_subsequence
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {phi : ℕ → ℕ} (hphi : StrictMono phi)
    {rhoStar sigmaStar : ℝ}
    (hrho : Tendsto (rho ∘ phi) atTop (nhds rhoStar))
    (hsigma : Tendsto (sigma ∘ phi) atTop (nhds sigmaStar)) :
    ∃ wStar : Fin 6 → ℝ,
      MapClusterPt wStar atTop
        (orderedCompletionRetraction hlam data hcard) ∧
      ∀ i : Fin 6,
        wStar i * threeStepLimitEval data.cEven
            (orderedCompletionSpectrum hlam data hcard i) =
          data.energy * sixNodeNodalWeight
              (orderedCompletionSpectrum hlam data hcard) i *
            ((orderedCompletionSpectrum hlam data hcard i - rhoStar) *
              (orderedCompletionSpectrum hlam data hcard i - sigmaStar)) := by
  let r : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  let wTail : ℕ → Fin 6 → ℝ := fun n ↦ r (N + n)
  have hwMem (n : ℕ) : (wTail ∘ phi) n ∈ stdSimplex ℝ (Fin 6) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) (N + phi n)
  have hwFreq : ∃ᶠ n in atTop, (wTail ∘ phi) n ∈ stdSimplex ℝ (Fin 6) :=
    (Eventually.of_forall hwMem).frequently
  obtain ⟨wStar, _hwStarMem, hwStarCluster⟩ :=
    (isCompact_stdSimplex ℝ (Fin 6)).exists_mapClusterPt_of_frequently
      hwFreq
  obtain ⟨psi, hpsi, hwPsi⟩ := hwStarCluster.tendsto_subseq
  let theta : ℕ → ℕ := phi ∘ psi
  have htheta : StrictMono theta := hphi.comp hpsi
  have hwCommon : Tendsto (fun n ↦ wTail (theta n)) atTop
      (nhds wStar) := by
    simpa [theta, Function.comp_def] using hwPsi
  have hrhoCommon : Tendsto (rho ∘ theta) atTop (nhds rhoStar) := by
    simpa [theta, Function.comp_def, Function.comp_assoc] using
      hrho.comp hpsi.tendsto_atTop
  have hsigmaCommon : Tendsto (sigma ∘ theta) atTop
      (nhds sigmaStar) := by
    simpa [theta, Function.comp_def, Function.comp_assoc] using
      hsigma.comp hpsi.tendsto_atTop
  have hwTailCluster : MapClusterPt wStar atTop wTail := by
    have hmap : MapClusterPt wStar atTop (wTail ∘ theta) :=
      hwCommon.mapClusterPt
    exact hmap.of_comp htheta.tendsto_atTop
  have hwOriginal : MapClusterPt wStar atTop r := by
    have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat N
    exact hwTailCluster.of_comp
      (by simpa [wTail, Function.comp_def] using hshift)
  refine ⟨wStar, by simpa [r] using hwOriginal, ?_⟩
  intro i
  exact data.shifted_sixNode_recovery_identity_at_root_limit
    hlam hblock hcard factorData htheta.tendsto_atTop hwCommon
      hrhoCommon hsigmaCommon i

/-- A left-lobe neutral mode forces the lower root to its upper endpoint
once the upper root has a limit strictly below its exceptional upper face. -/
theorem ThreeStepCompletionData.shifted_lowerRoot_tendsto_upperEndpoint_of_leftNeutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hleft : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    {sigmaStar : ℝ}
    (hsigma : Tendsto sigma atTop (nhds sigmaStar))
    (hsigmaLt : sigmaStar < orderedCompletionSpectrum hlam data hcard 4) :
    Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam data hcard 2)) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have h12 : mu 1 < mu 2 := hstrict (by decide)
  have h23 : mu 2 < mu 3 := hstrict (by decide)
  have h34 : mu 3 < mu 4 := hstrict (by decide)
  have hsigmaClosed : sigmaStar ∈ Icc (mu 3) (mu 4) := by
    apply isClosed_Icc.mem_of_tendsto hsigma
    exact Eventually.of_forall fun n ↦
      ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  have hcluster : ∀ {rhoStar : ℝ}, MapClusterPt rhoStar atTop rho →
      rhoStar = mu 2 := by
    intro rhoStar hrhoCluster
    have hrhoClosed : rhoStar ∈ Icc (mu 1) (mu 2) := by
      apply isClosed_Icc.mem_of_mapClusterPt hrhoCluster
      exact Eventually.of_forall fun n ↦
        ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
    obtain ⟨phi, hphi, hrhoPhi⟩ := hrhoCluster.tendsto_subseq
    obtain ⟨wStar, hwOriginal, hrecover⟩ :=
      data.exists_shifted_sixNode_weightCluster_recovery_of_root_subsequence
        hlam hblock hnonzero hcard factorData hphi hrhoPhi
          (hsigma.comp hphi.tendsto_atTop)
    have hlobes := sixNode_neutral_cluster_lobe_alternatives
      hlam hblock hnonzero data hcard hneutral hwOriginal
    have hzero : wStar 2 = 0 ∨ wStar 4 = 0 := by
      rcases hlobes with hL | hM | hR
      · exact hL.2
      · exfalso
        have hxL : lam external < mu 1 := by simpa [mu] using hleft.2
        have hxM : mu 2 < lam external := by simpa [mu] using hM.1.1
        linarith
      · exfalso
        have hxL : lam external < mu 1 := by simpa [mu] using hleft.2
        have hxR : mu 4 < lam external := by simpa [mu] using hR.1.1
        linarith
    rcases hzero with hw2 | hw4
    · have hprod : (mu 2 - rhoStar) * (mu 2 - sigmaStar) = 0 := by
        have hz : data.energy * sixNodeNodalWeight mu 2 *
            ((mu 2 - rhoStar) * (mu 2 - sigmaStar)) = 0 := by
          simpa [mu, hw2] using (hrecover 2).symm
        exact (mul_eq_zero.mp hz).resolve_left
          (mul_ne_zero data.energy_pos.ne'
            (sixNode_nodalWeight_ne_zero hstrict.injective 2))
      rcases mul_eq_zero.mp hprod with hr | hs
      · exact (sub_eq_zero.mp hr).symm
      · have : mu 2 < sigmaStar := lt_of_lt_of_le h23 hsigmaClosed.1
        exact False.elim (this.ne (sub_eq_zero.mp hs))
    · have hprod : (mu 4 - rhoStar) * (mu 4 - sigmaStar) = 0 := by
        have hz : data.energy * sixNodeNodalWeight mu 4 *
            ((mu 4 - rhoStar) * (mu 4 - sigmaStar)) = 0 := by
          simpa [mu, hw4] using (hrecover 4).symm
        exact (mul_eq_zero.mp hz).resolve_left
          (mul_ne_zero data.energy_pos.ne'
            (sixNode_nodalWeight_ne_zero hstrict.injective 4))
      rcases mul_eq_zero.mp hprod with hr | hs
      · have : rhoStar < mu 4 := lt_of_le_of_lt hrhoClosed.2
          (lt_trans h23 h34)
        exact False.elim (this.ne' (sub_eq_zero.mp hr))
      · exact False.elim (hsigmaLt.ne (sub_eq_zero.mp hs).symm)
  obtain ⟨rhoStar, _hrhoStar, hrho⟩ :=
    tendsto_of_compact_range_of_subsingleton_mapClusterPts
      (K := Icc (mu 1) (mu 2)) isCompact_Icc
      (fun n ↦ ⟨(factorData.root0 n).2.1.1.le,
        (factorData.root0 n).2.1.2.le⟩)
      (fun hx hz ↦ (hcluster hx).trans (hcluster hz).symm)
  have hrhoStar : rhoStar = mu 2 := hcluster hrho.mapClusterPt
  simpa [mu, hrhoStar] using hrho

/-- A right-lobe neutral mode forces the upper root to its lower endpoint
once the lower root has a limit strictly above its exceptional lower face. -/
theorem ThreeStepCompletionData.shifted_upperRoot_tendsto_lowerEndpoint_of_rightNeutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hright : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    {rhoStar : ℝ}
    (hrho : Tendsto rho atTop (nhds rhoStar))
    (hrhoGt : orderedCompletionSpectrum hlam data hcard 1 < rhoStar) :
    Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam data hcard 3)) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have h12 : mu 1 < mu 2 := hstrict (by decide)
  have h23 : mu 2 < mu 3 := hstrict (by decide)
  have h34 : mu 3 < mu 4 := hstrict (by decide)
  have hrhoClosed : rhoStar ∈ Icc (mu 1) (mu 2) := by
    apply isClosed_Icc.mem_of_tendsto hrho
    exact Eventually.of_forall fun n ↦
      ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  have hcluster : ∀ {sigmaStar : ℝ}, MapClusterPt sigmaStar atTop sigma →
      sigmaStar = mu 3 := by
    intro sigmaStar hsigmaCluster
    have hsigmaClosed : sigmaStar ∈ Icc (mu 3) (mu 4) := by
      apply isClosed_Icc.mem_of_mapClusterPt hsigmaCluster
      exact Eventually.of_forall fun n ↦
        ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
    obtain ⟨phi, hphi, hsigmaPhi⟩ := hsigmaCluster.tendsto_subseq
    obtain ⟨wStar, hwOriginal, hrecover⟩ :=
      data.exists_shifted_sixNode_weightCluster_recovery_of_root_subsequence
        hlam hblock hnonzero hcard factorData hphi
          (hrho.comp hphi.tendsto_atTop) hsigmaPhi
    have hlobes := sixNode_neutral_cluster_lobe_alternatives
      hlam hblock hnonzero data hcard hneutral hwOriginal
    have hzero : wStar 1 = 0 ∨ wStar 3 = 0 := by
      rcases hlobes with hL | hM | hR
      · exfalso
        have hxR : mu 4 < lam external := by simpa [mu] using hright.1
        have hxL : lam external < mu 1 := by simpa [mu] using hL.1.2
        linarith
      · exfalso
        have hxR : mu 4 < lam external := by simpa [mu] using hright.1
        have hxM : lam external < mu 3 := by simpa [mu] using hM.1.2
        linarith
      · exact hR.2
    rcases hzero with hw1 | hw3
    · have hprod : (mu 1 - rhoStar) * (mu 1 - sigmaStar) = 0 := by
        have hz : data.energy * sixNodeNodalWeight mu 1 *
            ((mu 1 - rhoStar) * (mu 1 - sigmaStar)) = 0 := by
          simpa [mu, hw1] using (hrecover 1).symm
        exact (mul_eq_zero.mp hz).resolve_left
          (mul_ne_zero data.energy_pos.ne'
            (sixNode_nodalWeight_ne_zero hstrict.injective 1))
      rcases mul_eq_zero.mp hprod with hr | hs
      · exact False.elim (hrhoGt.ne (sub_eq_zero.mp hr))
      · have : mu 1 < sigmaStar :=
          lt_of_lt_of_le (lt_trans h12 h23) hsigmaClosed.1
        exact False.elim (this.ne (sub_eq_zero.mp hs))
    · have hprod : (mu 3 - rhoStar) * (mu 3 - sigmaStar) = 0 := by
        have hz : data.energy * sixNodeNodalWeight mu 3 *
            ((mu 3 - rhoStar) * (mu 3 - sigmaStar)) = 0 := by
          simpa [mu, hw3] using (hrecover 3).symm
        exact (mul_eq_zero.mp hz).resolve_left
          (mul_ne_zero data.energy_pos.ne'
            (sixNode_nodalWeight_ne_zero hstrict.injective 3))
      rcases mul_eq_zero.mp hprod with hr | hs
      · have : rhoStar < mu 3 := lt_of_le_of_lt hrhoClosed.2 h23
        exact False.elim (this.ne' (sub_eq_zero.mp hr))
      · exact (sub_eq_zero.mp hs).symm
  obtain ⟨sigmaStar, _hsigmaStar, hsigma⟩ :=
    tendsto_of_compact_range_of_subsingleton_mapClusterPts
      (K := Icc (mu 3) (mu 4)) isCompact_Icc
      (fun n ↦ ⟨(factorData.root0 n).2.2.1.le,
        (factorData.root0 n).2.2.2.le⟩)
      (fun hx hz ↦ (hcluster hx).trans (hcluster hz).symm)
  have hsigmaStar : sigmaStar = mu 3 := hcluster hsigma.mapClusterPt
  simpa [mu, hsigmaStar] using hsigma

end

end ProofProject
