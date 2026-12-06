module

public import ProofProject.FiveNodeCompletionFactorDefect
public import ProofProject.FiveNodeCompletionClusterTube

@[expose] public section


/-!
# Uniform separation of the actual transverse gap

If every completion-weight cluster point has its affine recovery pivot in a
fixed closed gap, then the finite-time recovery pivot is eventually
uniformly separated from every root strictly outside that gap. This is the
compactness input needed to turn `U_n(alpha) → 0` into `q_n → 0`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cluster confinement in `[ell,r]` gives an actual-tail positive lower
bound on `|alpha-theta_n|` whenever `alpha` lies strictly outside that
interval. -/
theorem fiveNodeCompletion_eventually_uniform_transverseGap_of_clusterIcc
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {ell r alpha : ℝ}
    (hpivotIcc : ∀ {v : Fin 5 → ℝ},
      MapClusterPt v atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard v ∈ Icc ell r)
    (hside : r < alpha ∨ alpha < ell) :
    ∃ g0 : ℝ, 0 < g0 ∧ ∀ᶠ n in atTop,
      g0 ≤ |alpha - fiveNodeCurrentRecoveryPivot
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n)| := by
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let K : Set (Fin 5 → ℝ) :=
    fiveNodeCompletionCoreClusterSet hlam data hcard
  let pivot : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCompletionRecoveryPivot hlam data hcard
  let theta : ℕ → ℝ := fiveNodeCompletionMovingPivot hlam data hcard
  have hwSimplex : ∀ᶠ n in atTop, w n ∈ stdSimplex ℝ (Fin 5) :=
    Filter.Eventually.of_forall fun n ↦
      orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by norm_num) n
  have hwNear : Tendsto w atTop (nhdsSet K) := by
    apply (isCompact_stdSimplex ℝ (Fin 5)).tendsto_nhdsSet_of_mapClusterPt
      hwSimplex
    intro v _hv hcluster
    exact hcluster
  have hpivotContinuous : Continuous pivot := by
    unfold pivot fiveNodeCompletionRecoveryPivot
    fun_prop
  have htracks : Tendsto
      (fun n ↦ theta n - pivot (w n)) atTop (nhds 0) := by
    simpa [theta, pivot, w] using
      data.fiveNodeCompletionMovingPivot_tracks
        hlam hblock hnonzero hcard
  rcases hside with hright | hleft
  · let delta := (alpha - r) / 4
    have hdelta : 0 < delta := div_pos (sub_pos.mpr hright) (by norm_num)
    have hpivotTail : ∀ᶠ n in atTop, pivot (w n) < r + delta := by
      have hmem : pivot ⁻¹' Iio (r + delta) ∈ nhdsSet K := by
        apply (isOpen_Iio.preimage hpivotContinuous).mem_nhdsSet.mpr
        intro v hv
        have hp := hpivotIcc (v := v) (by
          simpa [K, fiveNodeCompletionCoreClusterSet] using hv)
        change pivot v < r + delta
        exact hp.2.trans_lt (lt_add_of_pos_right r hdelta)
      simpa only [Set.mem_preimage, mem_Iio] using hwNear.eventually hmem
    have htrackSmall : ∀ᶠ n in atTop,
        |theta n - pivot (w n)| < delta :=
      htracks.abs.eventually (eventually_lt_nhds (by simpa using hdelta))
    refine ⟨delta, hdelta, ?_⟩
    filter_upwards [hpivotTail, htrackSmall] with n hp hn
    have htheta : theta n < r + 2 * delta := by
      have hdiff : theta n - pivot (w n) < delta :=
        (lt_of_le_of_lt (le_abs_self _) hn)
      linarith
    have hgap : delta ≤ alpha - theta n := by
      dsimp only [delta] at htheta ⊢
      linarith
    have hgapPos : 0 < alpha - theta n := hdelta.trans_le hgap
    change delta ≤ |alpha - theta n|
    rw [abs_of_pos hgapPos]
    exact hgap
  · let delta := (ell - alpha) / 4
    have hdelta : 0 < delta := div_pos (sub_pos.mpr hleft) (by norm_num)
    have hpivotTail : ∀ᶠ n in atTop, ell - delta < pivot (w n) := by
      have hmem : pivot ⁻¹' Ioi (ell - delta) ∈ nhdsSet K := by
        apply (isOpen_Ioi.preimage hpivotContinuous).mem_nhdsSet.mpr
        intro v hv
        have hp := hpivotIcc (v := v) (by
          simpa [K, fiveNodeCompletionCoreClusterSet] using hv)
        change ell - delta < pivot v
        exact (sub_lt_self ell hdelta).trans_le hp.1
      simpa only [Set.mem_preimage, mem_Ioi] using hwNear.eventually hmem
    have htrackSmall : ∀ᶠ n in atTop,
        |theta n - pivot (w n)| < delta :=
      htracks.abs.eventually (eventually_lt_nhds (by simpa using hdelta))
    refine ⟨delta, hdelta, ?_⟩
    filter_upwards [hpivotTail, htrackSmall] with n hp hn
    have htheta : ell - 2 * delta < theta n := by
      have hdiff : -delta < theta n - pivot (w n) :=
        (lt_of_lt_of_le (neg_lt_neg hn) (neg_abs_le _))
      linarith
    have hgap : delta ≤ theta n - alpha := by
      dsimp only [delta] at htheta ⊢
      linarith
    have hgapNeg : alpha - theta n < 0 := by linarith [hdelta]
    change delta ≤ |alpha - theta n|
    rw [abs_of_neg hgapNeg]
    simpa only [neg_sub] using hgap

/-- Consequently the actual adapted coordinate tends to zero on either
selected one-sided pivot gap. -/
theorem fiveNodeCompletionActualTransverseQ_tendsto_zero_of_clusterIcc
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {ell r alpha : ℝ}
    (halpha : ∀ i,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (Polynomial.X - Polynomial.C alpha))
    (hpivotIcc : ∀ {v : Fin 5 → ℝ},
      MapClusterPt v atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard v ∈ Icc ell r)
    (hside : r < alpha ∨ alpha < ell) :
    Tendsto (fiveNodeCompletionActualTransverseQ
      hlam data hcard alpha) atTop (nhds 0) := by
  obtain ⟨g0, hg0, hgap⟩ :=
    fiveNodeCompletion_eventually_uniform_transverseGap_of_clusterIcc
      hlam hblock hnonzero data hcard hpivotIcc hside
  exact fiveNodeCompletionActualTransverseQ_tendsto_zero_of_uniform_gap
    hlam hblock hnonzero data hcard halpha hfactor hg0 hgap

end

end ProofProject
