module

public import ProofProject.FiveNodeCurrentNormalSquareCoefficient

@[expose] public section


/-!
# Strict sign of a recovered boundary coefficient

At a four-node endpoint, the signed fixed-union generators have zero
differential.  Their leading coefficient is instead determined by positive
five-node fixed pairs approaching the endpoint.  This lemma keeps the
endpoint distance until after evaluating at a positive pair, and passes a
uniform negative bound to the endpoint by continuity.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

/-- The recovered coefficient stays strictly negative at either endpoint.
The approximation may converge to an interior point as well.  Neither a
nonzero endpoint distance nor a transverse derivative of a signed product
generator is assumed at the limit. -/
theorem fiveNodeContinuedTransverseQ_recoveredBoundaryCoefficient_neg
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {P Q : ℝ[X]} {H alpha ell r theta c0 : ℝ}
    (hsum : ∑ i : Fin 5, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hPQ : P ≠ Q) (hH : 0 < H) (hc0 : 0 < c0)
    (hfactorPolynomial : P * Q - C H =
      Lagrange.nodal Finset.univ mu * (X - C alpha))
    (hgap : alpha ≠ theta)
    (weights : ℕ → Fin 5 → ℝ) (pivots : ℕ → ℝ)
    (hweights : Tendsto weights atTop (nhds w))
    (hpivots : Tendsto pivots atTop (nhds theta))
    (hpositive : ∀ n i, 0 < weights n i)
    (hweightsSum : ∀ n, ∑ i : Fin 5, weights n i = 1)
    (hrecovery : ∀ n i, weights n i =
      fiveNodeNodalWeight mu i * (mu i - pivots n) * Q.eval (mu i))
    (hpivotsIoo : ∀ n, pivots n ∈ Ioo ell r)
    (hposition : alpha < ell ∨ r < alpha)
    (hcurvature : ∀ t ∈ Icc ell r,
      c0 * ((t - ell) * (r - t)) ≤
        fiveNodeMissingRootCurvature P Q
          (fiveNodeCompletedNodalPolynomial mu alpha) H t alpha)
    (coefficient : FiveNodeProbabilityTangent → ℝ)
    (hcoefficient : ContinuousAt coefficient 0)
    (hcoefficientNear : ∀ᶠ u in nhds 0, ContinuousAt coefficient u)
    (hfactor : ∀ᶠ u in nhds 0,
      (∀ i, 0 < fiveNodeProbabilityAffineChart w u i) →
        fiveNodeContinuedTransverseQ mu alpha
              (threeStepWeightReturn mu (fiveNodeProbabilityAffineChart w u)) -
            fiveNodeContinuedTransverseQ mu alpha
              (fiveNodeProbabilityAffineChart w u) =
          fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
              (fiveNodeProbabilityAffineChart w u) ^ 2 *
            ((fiveNodeCurrentRecoveryPivot mu
                (fiveNodeProbabilityAffineChart w u) - ell) *
              (r - fiveNodeCurrentRecoveryPivot mu
                (fiveNodeProbabilityAffineChart w u))) * coefficient u) :
    coefficient 0 < 0 := by
  let z : ℕ → FiveNodeProbabilityTangent := fun n ↦
    ⟨weights n - w, by
      change ∑ i : Fin 5, (weights n i - w i) = 0
      rw [Finset.sum_sub_distrib, hweightsSum n, hsum]
      ring⟩
  have hchart (n : ℕ) :
      fiveNodeProbabilityAffineChart w (z n) = weights n := by
    funext i
    simp [z, fiveNodeProbabilityAffineChart]
  have hz : Tendsto z atTop (nhds 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n ↦ weights n - w) atTop
      (nhds (0 : Fin 5 → ℝ))
    simpa only [sub_self] using hweights.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ w) atTop (nhds w))
  let scale : ℝ → ℝ := fun t ↦
    1 / |alpha - t| ^ 3
  have hscaleContinuous : ContinuousAt scale theta := by
    dsimp only [scale]
    exact continuousAt_const.div
      ((continuousAt_const.sub continuousAt_id).abs.pow 3)
      (pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr hgap)))
  have hscalePos : 0 < scale theta := by
    dsimp only [scale]
    exact one_div_pos.mpr (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hgap)) 3)
  have hscaleNonneg (t : ℝ) : 0 ≤ scale t := by
    dsimp only [scale]
    positivity
  have hscaleLimit : Tendsto (fun n ↦ scale (pivots n)) atTop
      (nhds (scale theta)) := hscaleContinuous.tendsto.comp hpivots
  obtain ⟨U, hUsub, hUopen, hzeroU⟩ := mem_nhds_iff.mp hfactor
  have hzU : ∀ᶠ n in atTop, z n ∈ U :=
    hz.eventually (hUopen.mem_nhds hzeroU)
  have hzContinuous : ∀ᶠ n in atTop, ContinuousAt coefficient (z n) :=
    hz.eventually hcoefficientNear
  have hcoefficientBound : ∀ᶠ n in atTop,
      coefficient (z n) ≤ -c0 * scale (pivots n) := by
    filter_upwards [hzU, hzContinuous] with n hnU hnContinuous
    have hgapN : alpha ≠ pivots n := by
      rcases hposition with hleft | hright
      · exact ne_of_lt (hleft.trans (hpivotsIoo n).1)
      · exact ne_of_gt ((hpivotsIoo n).2.trans hright)
    have hpivotN : fiveNodeCurrentRecoveryPivot mu (weights n) = pivots n :=
      fiveNode_positive_recoveredFixedPair_currentRecoveryPivot_eq
        hmu (hpositive n) hP hQ hH hfactorPolynomial (hrecovery n)
    have hdetN : (finiteMomentGram 3 mu (weights n)).det ≠ 0 :=
      finiteMomentGram_three_det_ne_zero_of_positive_five hmu (hpositive n)
    have henergyN : threeStepWeightEnergy mu (weights n) ≠ 0 :=
      (fiveNode_threeStepWeightEnergy_pos_of_positive hmu (hpositive n)).ne'
    have hpivotSmooth : ContinuousAt (fiveNodeCurrentRecoveryPivot mu)
        (weights n) :=
      (contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdetN henergyN).continuousAt
    have hchartContinuous : Continuous (fiveNodeProbabilityAffineChart w) := by
      change Continuous (fun u : FiveNodeProbabilityTangent ↦ w + u.1)
      exact continuous_const.add
        (LinearMap.ker fiveNodeWeightSumLinear).subtypeL.continuous
    have hpivotChart : ContinuousAt (fun u ↦ fiveNodeCurrentRecoveryPivot mu
        (fiveNodeProbabilityAffineChart w u)) (z n) := by
      have hpivotSmooth' : ContinuousAt (fiveNodeCurrentRecoveryPivot mu)
          (fiveNodeProbabilityAffineChart w (z n)) := by
        simpa only [hchart n] using hpivotSmooth
      exact hpivotSmooth'.comp hchartContinuous.continuousAt
    let distance : FiveNodeProbabilityTangent → ℝ := fun u ↦
      (fiveNodeCurrentRecoveryPivot mu (fiveNodeProbabilityAffineChart w u) - ell) *
        (r - fiveNodeCurrentRecoveryPivot mu (fiveNodeProbabilityAffineChart w u))
    let squareCoefficient : FiveNodeProbabilityTangent → ℝ :=
      fun u ↦ distance u * coefficient u
    have hSquareContinuous : ContinuousAt squareCoefficient (z n) :=
      ((hpivotChart.sub continuousAt_const).mul
        (continuousAt_const.sub hpivotChart)).mul hnContinuous
    have hnearPositive : ∀ᶠ u in nhds (z n),
        ∀ i, 0 < fiveNodeProbabilityAffineChart w u i := by
      apply Filter.eventually_all.2
      intro i
      have hi : ContinuousAt (fun u ↦ fiveNodeProbabilityAffineChart w u i)
          (z n) :=
        (continuous_apply i).continuousAt.comp hchartContinuous.continuousAt
      apply hi.tendsto.eventually
      apply eventually_gt_nhds
      rw [hchart n]
      exact hpositive n i
    have hfactorN : ∀ᶠ u in nhds (z n),
        fiveNodeContinuedTransverseQ mu alpha
              (threeStepWeightReturn mu (fiveNodeProbabilityAffineChart w u)) -
            fiveNodeContinuedTransverseQ mu alpha
              (fiveNodeProbabilityAffineChart w u) =
          fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
              (fiveNodeProbabilityAffineChart w u) ^ 2 * squareCoefficient u := by
      filter_upwards [hUopen.mem_nhds hnU, hnearPositive] with u hu hupos
      rw [hUsub hu hupos]
      dsimp only [squareCoefficient, distance]
      ring
    have hidentity :=
      fiveNodeContinuedTransverseQ_currentSquareCoefficient_eq_neg_curvature
        hmu (z n) (by simpa only [hchart n] using hpositive n)
          (by simpa only [hchart n] using hweightsSum n)
          hP hQ hPQ hH hfactorPolynomial
          (by simpa only [hchart n] using hrecovery n)
          hgapN squareCoefficient hSquareContinuous hfactorN
    have hidentity' :
        ((pivots n - ell) * (r - pivots n)) * coefficient (z n) =
          -(fiveNodeMissingRootCurvature P Q
              (fiveNodeCompletedNodalPolynomial mu alpha) H (pivots n) alpha *
            scale (pivots n)) := by
      simpa only [squareCoefficient, distance, hchart n, hpivotN, scale,
        mul_one_div] using hidentity
    have hdpos : 0 < (pivots n - ell) * (r - pivots n) :=
      mul_pos (sub_pos.mpr (hpivotsIoo n).1)
        (sub_pos.mpr (hpivotsIoo n).2)
    have hcurvN := hcurvature (pivots n)
      ⟨(hpivotsIoo n).1.le, (hpivotsIoo n).2.le⟩
    have hmul := mul_le_mul_of_nonneg_right hcurvN (hscaleNonneg (pivots n))
    apply (mul_le_mul_iff_right₀ hdpos).mp
    rw [hidentity']
    nlinarith only [hmul]
  have hlimit : coefficient 0 ≤ -c0 * scale theta :=
    le_of_tendsto_of_tendsto (hcoefficient.tendsto.comp hz)
      (tendsto_const_nhds.mul hscaleLimit) hcoefficientBound
  exact hlimit.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hc0) hscalePos)

end

end ProofProject
