module

public import ProofProject.SixNodeCompletionLobeRootTransport
public import ProofProject.CocycleSummableContradiction

@[expose] public section


/-!
# The upper exceptional face: reduced-cocycle consumer

At the face `sigma -> mu 4`, the ordinary six-node neutral cocycle
contains a divergent term from the disappearing fourth coordinate. The
source removes that term and adds one continuous moving-root correction.
This file proves the complete compactness/contradiction consequence of that
reduced cocycle. The retained interface asks only for its exact increment
lower bound by a summable error; construction of that bound is the local
signed-chart calculation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reduced logarithmic scalar on the shifted six-node tail. -/
def sixNodeCompletionUpperExceptionalLogCocycle
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ) (external : ι)
    (beta : Fin 6 → ℝ) (theta : ℕ → ℝ) (correction : ℝ → ℝ)
    (n : ℕ) : ℝ :=
  Real.log (spectralWeight (y (2 * (N + n))) external) +
    ∑ i : Fin 6, beta i *
      Real.log (orderedCompletionRetraction hlam data hcard (N + n) i) +
    correction (theta n)

/-- Exactly the data needed from the local expansion. The omitted
upper-face coefficient is zero. Every other coordinate that can disappear
with a nonselected lower-root cluster has strictly positive logarithmic
coefficient, so its logarithm reinforces rather than cancels the external
`-∞` divergence. -/
structure SixNodeUpperExceptionalSummableCocycleWitness
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι) : Type where
  beta : Fin 6 → ℝ
  beta_omitted : beta 4 = 0
  theta : ℕ → ℝ
  theta_tracks : Tendsto (fun n ↦ theta n - rho n) atTop (nhds 0)
  correction : ℝ → ℝ
  correction_continuous :
    ∀ t ∈ Icc
      (orderedCompletionSpectrum hlam data hcard 1)
      (orderedCompletionSpectrum hlam data hcard 2),
      ContinuousAt correction t
  beta_pos_at_nonselected_lower_zero :
    ∀ i : Fin 6,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2) →
      orderedCompletionSpectrum hlam data hcard i ≠
        orderedCompletionSpectrum hlam data hcard 2 →
      0 < beta i
  error : ℕ → ℝ
  error_summable : Summable error
  eventually_increment_ge_neg_error :
    ∀ᶠ n in atTop,
      -error n ≤
        sixNodeCompletionUpperExceptionalLogCocycle
              hlam data hcard N external beta theta correction (n + 1) -
          sixNodeCompletionUpperExceptionalLogCocycle
              hlam data hcard N external beta theta correction n

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {data : ThreeStepCompletionData lam y}
  {hcard : data.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
  {factorData : SixNodePseudoOrbitFactorSequenceData
    (orderedCompletionSpectrum hlam data hcard)
    (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
    rho sigma rhoReturn sigmaReturn}

/-- At the upper exceptional face, one reduced summable cocycle rules out
every lower-root cluster value except the right endpoint `mu 2`. -/
theorem lowerRoot_cluster_eq_upperEndpoint_of_upperExceptionalSummableCocycle
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam data hcard 4)))
    (witness : SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external)
    {rhoStar : ℝ} (hrhoCluster : MapClusterPt rhoStar atTop rho) :
    rhoStar = orderedCompletionSpectrum hlam data hcard 2 := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let W : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam data hcard (N + n)
  let J : ℕ → ℝ := fun n ↦
    sixNodeCompletionUpperExceptionalLogCocycle
      hlam data hcard N external witness.beta witness.theta
        witness.correction n
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hrhoClosed : rhoStar ∈ Icc (mu 1) (mu 2) := by
    apply isClosed_Icc.mem_of_mapClusterPt hrhoCluster
    exact Eventually.of_forall fun n ↦
      ⟨(factorData.root0 n).2.1.1.le,
        (factorData.root0 n).2.1.2.le⟩
  by_contra hdesired
  obtain ⟨phi, hphi, hrhoPhi⟩ := hrhoCluster.tendsto_subseq
  have hwMem (n : ℕ) : (W ∘ phi) n ∈ stdSimplex ℝ (Fin 6) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) (N + phi n)
  have hwFreq : ∃ᶠ n in atTop, (W ∘ phi) n ∈ stdSimplex ℝ (Fin 6) :=
    (Eventually.of_forall hwMem).frequently
  obtain ⟨wStar, hwStarSimplex, hwStarCluster⟩ :=
    (isCompact_stdSimplex ℝ (Fin 6)).exists_mapClusterPt_of_frequently
      hwFreq
  obtain ⟨psi, hpsi, hwPsi⟩ := hwStarCluster.tendsto_subseq
  let chi : ℕ → ℕ := phi ∘ psi
  have hchi : StrictMono chi := hphi.comp hpsi
  have hwCommon : Tendsto (fun n ↦ W (chi n)) atTop (nhds wStar) := by
    simpa [chi, Function.comp_def] using hwPsi
  have hrhoCommon : Tendsto (rho ∘ chi) atTop (nhds rhoStar) := by
    simpa [chi, Function.comp_def, Function.comp_assoc] using
      hrhoPhi.comp hpsi.tendsto_atTop
  have hsigmaCommon : Tendsto (sigma ∘ chi) atTop (nhds (mu 4)) := by
    simpa [mu, chi, Function.comp_assoc] using
      hsigma.comp hchi.tendsto_atTop
  have hrecover (i : Fin 6) :
      wStar i * threeStepLimitEval data.cEven (mu i) =
        data.energy * sixNodeNodalWeight mu i *
          ((mu i - rhoStar) * (mu i - mu 4)) := by
    exact data.shifted_sixNode_recovery_identity_at_root_limit
      hlam hblock hcard factorData hchi.tendsto_atTop
        (by simpa [W] using hwCommon) hrhoCommon hsigmaCommon i
  have hthetaTrack : Tendsto
      (fun n ↦ witness.theta (chi n) - rho (chi n))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      witness.theta_tracks.comp hchi.tendsto_atTop
  have htheta : Tendsto (fun n ↦ witness.theta (chi n)) atTop
      (nhds rhoStar) := by
    have hadd := hthetaTrack.add hrhoCommon
    simpa only [sub_add_cancel, zero_add, Function.comp_apply] using hadd
  have hcorrection : Tendsto
      (fun n ↦ witness.correction (witness.theta (chi n))) atTop
      (nhds (witness.correction rhoStar)) :=
    (witness.correction_continuous rhoStar hrhoClosed).tendsto.comp htheta
  have hneutralLimit :
      threeStepLimitEval data.cEven (lam external) *
          threeStepLimitEval data.cOdd (lam external) = -data.energy := by
    simpa [ThreeStepCompletionNeutralIndex] using hneutral
  have hnotCompletionLimit :
      threeStepLimitEval data.cEven (lam external) *
          threeStepLimitEval data.cOdd (lam external) ≠ data.energy := by
    rw [hneutralLimit]
    linarith [data.energy_pos]
  have hextSummable : Summable
      (fun n ↦ spectralWeight (y (2 * n)) external) :=
    threeStepOrbit_external_even_weight_summable
      hblock data.even_products data.energy_tendsto external
        hnotCompletionLimit
  have hindexTop : Tendsto (fun n ↦ N + chi n) atTop atTop := by
    change Tendsto ((fun n : ℕ ↦ N + n) ∘ chi) atTop atTop
    simpa [Nat.add_comm] using
      (tendsto_add_atTop_nat N).comp hchi.tendsto_atTop
  have hextZero : Tendsto
      (fun n ↦ spectralWeight (y (2 * (N + chi n))) external)
      atTop (nhds 0) :=
    hextSummable.tendsto_atTop_zero.comp hindexTop
  have hextLog : Tendsto
      (fun n ↦ Real.log
        (spectralWeight (y (2 * (N + chi n))) external))
      atTop atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hextZero,
      Eventually.of_forall fun n ↦
        sq_pos_of_ne_zero (hnonzero (2 * (N + chi n)) external)⟩
  have hcoreTerm (i : Fin 6) :
      Tendsto
          (fun n ↦ witness.beta i * Real.log (W (chi n) i))
          atTop atBot ∨
        ∃ a : ℝ, Tendsto
          (fun n ↦ witness.beta i * Real.log (W (chi n) i))
          atTop (nhds a) := by
    have hiSub : Tendsto (fun n ↦ W (chi n) i) atTop
        (nhds (wStar i)) := tendsto_pi_nhds.1 hwCommon i
    by_cases hiZero : wStar i = 0
    · by_cases hiOmitted : i = 4
      · right
        subst i
        refine ⟨0, ?_⟩
        simpa [witness.beta_omitted] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ))
            atTop (nhds 0))
      · left
        have hz : data.energy * sixNodeNodalWeight mu i *
            ((mu i - rhoStar) * (mu i - mu 4)) = 0 := by
          simpa [hiZero] using (hrecover i).symm
        have hprod : (mu i - rhoStar) * (mu i - mu 4) = 0 :=
          (mul_eq_zero.mp hz).resolve_left
            (mul_ne_zero data.energy_pos.ne'
              (sixNode_nodalWeight_ne_zero hmu i))
        have hirho : mu i = rhoStar := by
          rcases mul_eq_zero.mp hprod with hroot | homitted
          · exact sub_eq_zero.mp hroot
          · exact False.elim (hiOmitted
              (hmu (sub_eq_zero.mp homitted)))
        have hmui : mu i ∈ Icc (mu 1) (mu 2) := by
          simpa [hirho] using hrhoClosed
        have hmudesired : mu i ≠ mu 2 := by
          intro heq
          apply hdesired
          exact hirho.symm.trans heq
        have hbeta : 0 < witness.beta i :=
          witness.beta_pos_at_nonselected_lower_zero i hmui hmudesired
        have hlog : Tendsto (fun n ↦ Real.log (W (chi n) i))
            atTop atBot := by
          apply Real.tendsto_log_nhdsGT_zero.comp
          exact tendsto_nhdsWithin_iff.mpr ⟨by
            simpa [hiZero] using hiSub,
            Eventually.of_forall fun n ↦
              data.ordered_retraction_pos_of_spectralWeight_ne_zero
                hlam (fun m j ↦ by
                  change y m j ^ 2 ≠ 0
                  exact pow_ne_zero 2 (hnonzero m j))
                hcard (N + chi n) i⟩
        exact hlog.const_mul_atBot hbeta
    · right
      have hiPos : 0 < wStar i :=
        lt_of_le_of_ne (hwStarSimplex.1 i) (Ne.symm hiZero)
      refine ⟨witness.beta i * Real.log (wStar i), ?_⟩
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log hiPos.ne').tendsto.comp hiSub)
  have hbase : Tendsto
      (fun n ↦ Real.log
          (spectralWeight (y (2 * (N + chi n))) external) +
        ∑ i : Fin 6,
          witness.beta i * Real.log (W (chi n) i))
      atTop atBot :=
    tendsto_atBot_add_finset_of_atBot_or_finite
      (S := Finset.univ) hextLog (fun i _ ↦ hcoreTerm i)
  have hbot : Tendsto (fun n ↦ J (chi n)) atTop atBot := by
    have h := hbase.atBot_add hcorrection
    simpa [J, W, sixNodeCompletionUpperExceptionalLogCocycle,
      add_assoc] using h
  have hincrement : ∀ᶠ n in atTop,
      -witness.error n ≤ J (n + 1) - J n := by
    simpa [J] using witness.eventually_increment_ge_neg_error
  exact false_of_eventually_increment_ge_neg_summable_and_subseq_tendsto_atBot
    witness.error_summable hincrement hchi hbot

/-- The cluster conclusion plus compactness of the labelled lower-root
interval gives the actual lower-root limit. -/
theorem lowerRoot_tendsto_upperEndpoint_of_upperExceptionalSummableCocycle
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam data hcard 4)))
    (witness : SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external) :
    Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam data hcard 2)) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hcluster : ∀ {rhoStar : ℝ}, MapClusterPt rhoStar atTop rho →
      rhoStar = mu 2 := by
    intro rhoStar hrhoStar
    exact factorData.lowerRoot_cluster_eq_upperEndpoint_of_upperExceptionalSummableCocycle
      hblock hnonzero hneutral hsigma witness hrhoStar
  obtain ⟨rhoStar, _hrhoMem, hrho⟩ :=
    tendsto_of_compact_range_of_subsingleton_mapClusterPts
      (K := Icc (mu 1) (mu 2)) isCompact_Icc
      (fun n ↦ ⟨(factorData.root0 n).2.1.1.le,
        (factorData.root0 n).2.1.2.le⟩)
      (fun hx hz ↦ (hcluster hx).trans (hcluster hz).symm)
  have hrhoStar : rhoStar = mu 2 := hcluster hrho.mapClusterPt
  simpa [mu, hrhoStar] using hrho

/-- Orbit form: the reduced upper-face cocycle discharges the exact
exceptional leaf left by the ordinary neutral case split. -/
theorem
    threeStepOrbit_even_odd_tendsto_of_upperExceptionalSummableCocycle
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam data hcard 4)))
    (witness : SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  have hrho :=
    factorData.lowerRoot_tendsto_upperEndpoint_of_upperExceptionalSummableCocycle
      hblock hnonzero hneutral hsigma witness
  exact
    threeStepOrbit_even_odd_tendsto_of_shifted_orderedCompletionRoots_tendsto
      hlam hblock hnonzero data hcard factorData hrho hsigma

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
