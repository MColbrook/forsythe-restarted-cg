module

public import ProofProject.SixNodePositiveLinearGcdAllocationActual
public import ProofProject.SixNodePositivePairSquareTranslation
public import ProofProject.SixNodePositivePairSquareExplicitCurvature

@[expose] public section


/-!
# Curvature transport through a positive linear-gcd collision

The collision-safe pair square is recentered along the analytic
fixed-quadratic allocation.  At every punctured point its two residual
coefficients are the explicit coprime root curvatures.  Continuity on both
sides identifies their collision values with the finite positive limits.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-- Continuous projection of an arbitrary six-coordinate displacement to
the mass-zero probability tangent. -/
def sixNodeProbabilityTangentProjection
    (x : Fin 6 → ℝ) : SixNodeProbabilityTangent :=
  ⟨fun i ↦ x i - (∑ j : Fin 6, x j) / 6, by
    simp only [sixNodeWeightSumLinear, LinearMap.mem_ker,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_fin]
    norm_num
    ring⟩

@[simp] theorem sixNodeProbabilityTangentProjection_zero :
    sixNodeProbabilityTangentProjection 0 = 0 := by
  apply Subtype.ext
  funext i
  simp [sixNodeProbabilityTangentProjection]

theorem sixNodeProbabilityAffineChart_projection_eq_of_sum
    {base w : Fin 6 → ℝ}
    (hbase : ∑ i : Fin 6, base i = 1)
    (hw : ∑ i : Fin 6, w i = 1) :
    sixNodeProbabilityAffineChart base
        (sixNodeProbabilityTangentProjection (w - base)) = w := by
  funext i
  simp [sixNodeProbabilityAffineChart, sixNodeProbabilityTangentProjection,
    Finset.sum_sub_distrib, hw, hbase]

namespace SixNodeLinearGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r a₀ a₁ b₀ b₁ : ℝ}

/-- The collision pair-square residuals are strictly positive when a
punctured coprime linear-gcd allocation is supplied. -/
theorem pairSquare_residuals_pos_of_positiveFixedFactorAllocation
    {lam base : Fin 6 → ℝ}
    (split : SixNodeLinearGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r a₀ a₁ b₀ b₁)
    (d : SixNodePositiveTangentReturnedNormalPairSquareData lam base)
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hPzero : sixNodeLinearGcdLeft (split.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeLinearGcdRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    0 < d.lowerResidual 0 ∧ 0 < d.upperResidual 0 := by
  let W : ℝ → Fin 6 → ℝ := split.positiveFixedFactorWeight lam base
  let z : ℝ → SixNodeProbabilityTangent := fun q ↦
    sixNodeProbabilityTangentProjection (W q - base)
  let lowerLimit : ℝ → ℝ := fun q ↦
    (sigma - rho)⁻¹ ^ 2 *
      sixNodeFirstRootCurvature
        (sixNodeLinearGcdLeft (split.root q))
        (sixNodeLinearGcdRight (split.root q))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam base - q ^ 2) rho sigma
  let upperLimit : ℝ → ℝ := fun q ↦
    (rho - sigma)⁻¹ ^ 2 *
      sixNodeSecondRootCurvature
        (sixNodeLinearGcdLeft (split.root q))
        (sixNodeLinearGcdRight (split.root q))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam base - q ^ 2) rho sigma
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using split.positiveFixedFactorWeight_analyticAt lam base
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hord.injective hbase
  have henergyPos :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hbase
  have hWzero : W 0 = base := by
    exact split.positiveFixedFactorWeight_zero_of_regular
      hord.injective hdet henergyPos.ne' hfixed hQzero
  have hzCont : ContinuousAt z 0 := by
    rw [ContinuousAt, tendsto_subtype_rng]
    change ContinuousAt (fun q ↦
      fun i ↦ (W q - base) i -
        (∑ j : Fin 6, (W q - base) j) / 6) 0
    fun_prop
  have hz0 : z 0 = 0 := by
    simp [z, hWzero]
  have hzT : Tendsto z (nhds 0)
      (nhds (0 : SixNodeProbabilityTangent)) := by
    simpa only [hz0] using hzCont.tendsto
  have hactual := split.eventually_positiveFixedFactorActualData
    hord.injective hbase hfixed hPzero hQzero
  have hrecenter := hzT.eventually d.eventually_recenter
  have hleftCont : ContinuousAt (fun q ↦ d.lowerResidual (z q)) 0 := by
    exact d.lowerResidual_contDiffAt.continuousAt.comp_of_eq hzCont hz0
  have hrightCont : ContinuousAt (fun q ↦ d.upperResidual (z q)) 0 := by
    exact d.upperResidual_contDiffAt.continuousAt.comp_of_eq hzCont hz0
  have hC : ContinuousAt
      (fun q : ℝ ↦ threeStepWeightEnergy lam base - q ^ 2) 0 :=
    continuousAt_const.sub (continuousAt_id.pow 2)
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hbase hfixed
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord henergyPos hfixed hPsign hQsign hrho hsigma
  have hPρ : ContinuousAt
      (fun q ↦ (sixNodeLinearGcdLeft (split.root q)).eval rho) 0 :=
    (split.left_eval_analyticAt rho).continuousAt
  have hPσ : ContinuousAt
      (fun q ↦ (sixNodeLinearGcdLeft (split.root q)).eval sigma) 0 :=
    (split.left_eval_analyticAt sigma).continuousAt
  have hQρ : ContinuousAt
      (fun q ↦ (sixNodeLinearGcdRight (split.root q)).eval rho) 0 :=
    (split.right_eval_analyticAt rho).continuousAt
  have hQσ : ContinuousAt
      (fun q ↦ (sixNodeLinearGcdRight (split.root q)).eval sigma) 0 :=
    (split.right_eval_analyticAt sigma).continuousAt
  have hPρ0 : (sixNodeLinearGcdLeft (split.root 0)).eval rho ≠ 0 := by
    rw [hPzero]
    exact hPrho.ne'
  have hPσ0 : (sixNodeLinearGcdLeft (split.root 0)).eval sigma ≠ 0 := by
    rw [hPzero]
    exact hPsigma.ne
  have hQρ0 : (sixNodeLinearGcdRight (split.root 0)).eval rho ≠ 0 := by
    rw [hQzero]
    exact hQrho.ne'
  have hQσ0 : (sixNodeLinearGcdRight (split.root 0)).eval sigma ≠ 0 := by
    rw [hQzero]
    exact hQsigma.ne
  have hlowerLimitCont : ContinuousAt lowerLimit 0 := by
    dsimp only [lowerLimit, sixNodeFirstRootCurvature]
    exact continuousAt_const.mul
      ((continuousAt_const.div hC (by simpa using henergyPos.ne')).mul
        ((hPσ.div hPρ hPρ0).add (hQσ.div hQρ hQρ0)))
  have hupperLimitCont : ContinuousAt upperLimit 0 := by
    dsimp only [upperLimit, sixNodeSecondRootCurvature]
    exact continuousAt_const.mul
      ((continuousAt_const.div hC (by simpa using henergyPos.ne')).mul
        ((hPρ.div hPσ hPσ0).add (hQρ.div hQσ hQσ0)))
  have hlowerEq : (fun q ↦ d.lowerResidual (z q))
      =ᶠ[nhdsWithin 0 {0}ᶜ] lowerLimit := by
    filter_upwards [hactual.filter_mono inf_le_left,
      hrecenter.filter_mono inf_le_left, self_mem_nhdsWithin] with
      q hq ⟨dq, hdqlower, _hdqupper⟩ hqmem
    have hq0 : q ≠ 0 := hqmem
    have hchart : sixNodeProbabilityAffineChart base (z q) = W q := by
      exact sixNodeProbabilityAffineChart_projection_eq_of_sum
        hsum (by simpa only [W] using hq.weight_sum)
    have hcurv :=
      dq.lowerResidual_eq_scaledFirstRootCurvature_of_coprime
        hord (by simpa only [hchart] using hq.weight_pos)
          (by simpa only [hchart] using hq.weight_sum)
          (by simpa only [hchart] using hq.fixed_sheet)
          (by simpa only [hchart] using hq.coprime_of_ne hq0)
          (by
            rw [hchart]
            exact (hq.recovered_current.trans hK)) hrho hsigma
    calc
      d.lowerResidual (z q) = dq.lowerResidual 0 := hdqlower.symm
      _ = lowerLimit q := by
        rw [hcurv]
        simp only [lowerLimit]
        rw [hchart, show sixNodeCanonicalCubic lam (W q) =
              sixNodeLinearGcdLeft (split.root q) by
                simpa only [W] using hq.canonical_current,
          show threeStepWeightMap lam (W q) =
              split.positiveFixedFactorWeightSwap lam base q by
                simpa only [W] using hq.weight_map,
          hq.canonical_swap,
          show threeStepWeightEnergy lam (W q) =
              threeStepWeightEnergy lam base - q ^ 2 by
                simpa only [W] using hq.energy_current]
  have hupperEq : (fun q ↦ d.upperResidual (z q))
      =ᶠ[nhdsWithin 0 {0}ᶜ] upperLimit := by
    filter_upwards [hactual.filter_mono inf_le_left,
      hrecenter.filter_mono inf_le_left, self_mem_nhdsWithin] with
      q hq ⟨dq, _hdqlower, hdqupper⟩ hqmem
    have hq0 : q ≠ 0 := hqmem
    have hchart : sixNodeProbabilityAffineChart base (z q) = W q := by
      exact sixNodeProbabilityAffineChart_projection_eq_of_sum
        hsum (by simpa only [W] using hq.weight_sum)
    have hcurv :=
      dq.upperResidual_eq_scaledSecondRootCurvature_of_coprime
        hord (by simpa only [hchart] using hq.weight_pos)
          (by simpa only [hchart] using hq.weight_sum)
          (by simpa only [hchart] using hq.fixed_sheet)
          (by simpa only [hchart] using hq.coprime_of_ne hq0)
          (by
            rw [hchart]
            exact (hq.recovered_current.trans hK)) hrho hsigma
    calc
      d.upperResidual (z q) = dq.upperResidual 0 := hdqupper.symm
      _ = upperLimit q := by
        rw [hcurv]
        simp only [upperLimit]
        rw [hchart, show sixNodeCanonicalCubic lam (W q) =
              sixNodeLinearGcdLeft (split.root q) by
                simpa only [W] using hq.canonical_current,
          show threeStepWeightMap lam (W q) =
              split.positiveFixedFactorWeightSwap lam base q by
                simpa only [W] using hq.weight_map,
          hq.canonical_swap,
          show threeStepWeightEnergy lam (W q) =
              threeStepWeightEnergy lam base - q ^ 2 by
                simpa only [W] using hq.energy_current]
  have hlowerBase : d.lowerResidual 0 = lowerLimit 0 := by
    have hleftT : Tendsto (fun q ↦ d.lowerResidual (z q))
        (nhdsWithin 0 {0}ᶜ) (nhds (d.lowerResidual (z 0))) :=
      hleftCont.tendsto.mono_left inf_le_left
    have hrightT : Tendsto lowerLimit
        (nhdsWithin 0 {0}ᶜ) (nhds (lowerLimit 0)) :=
      hlowerLimitCont.tendsto.mono_left inf_le_left
    have hleftT' := hrightT.congr' hlowerEq.symm
    simpa only [hz0] using tendsto_nhds_unique hleftT hleftT'
  have hupperBase : d.upperResidual 0 = upperLimit 0 := by
    have hleftT : Tendsto (fun q ↦ d.upperResidual (z q))
        (nhdsWithin 0 {0}ᶜ) (nhds (d.upperResidual (z 0))) :=
      hrightCont.tendsto.mono_left inf_le_left
    have hrightT : Tendsto upperLimit
        (nhdsWithin 0 {0}ᶜ) (nhds (upperLimit 0)) :=
      hupperLimitCont.tendsto.mono_left inf_le_left
    have hleftT' := hrightT.congr' hupperEq.symm
    simpa only [hz0] using tendsto_nhds_unique hleftT hleftT'
  obtain ⟨hlowerCurv, hupperCurv⟩ :=
    sixNodeCanonicalFixedSheet_rootCurvatures_pos
      hord hbase hfixed hrho hsigma
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hlowerLimitPos : 0 < lowerLimit 0 := by
    have hgap : 0 < (sigma - rho)⁻¹ ^ 2 :=
      sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hrs.ne.symm))
    simpa [lowerLimit, hPzero, hQzero] using mul_pos hgap hlowerCurv
  have hupperLimitPos : 0 < upperLimit 0 := by
    have hgap : 0 < (rho - sigma)⁻¹ ^ 2 :=
      sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hrs.ne))
    simpa [upperLimit, hPzero, hQzero] using mul_pos hgap hupperCurv
  exact ⟨hlowerBase.symm ▸ hlowerLimitPos,
    hupperBase.symm ▸ hupperLimitPos⟩

end SixNodeLinearGcdSplitRootData

end

end ProofProject
