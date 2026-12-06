module

public import ProofProject.SixNodeOrbitDividedRootIncrement
public import ProofProject.SixNodeOneFaceRootIncrement

@[expose] public section


/-!
# Boundary-divided root increments on the actual six-node orbit

This file removes the compactness argument from the signs of the two
fixed-sheet diagonal root-increment coefficients. On the full closed root
rectangle their regularized nodal quotients have explicit positive floors,
whereas the canonical cubic energy has a universal sixth-moment upper bound.
Consequently the two coefficients have explicit uniform rates.

The remaining boundary-chart input is isolated at the end of the file. It
only asks for the analytic part: off-sheet diagonal coefficients
which remain within half of the fixed-sheet rate, and the two sharp
cross-face divided remainder estimates. Those data construct
`UniformDividedRootIncrementEstimates` with no further compactness or sign
hypotheses.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

/-- A strictly positive universal upper bound for the canonical cubic energy
of a probability weight on the fixed six-node spectrum. -/
def sixNodeCubicEnergyUpper (lam : Fin 6 → ℝ) : ℝ :=
  1 + ∑ i : Fin 6, |lam i| ^ 6

theorem sixNodeCubicEnergyUpper_pos (lam : Fin 6 → ℝ) :
    0 < sixNodeCubicEnergyUpper lam := by
  unfold sixNodeCubicEnergyUpper
  have hsum : 0 ≤ ∑ i : Fin 6, |lam i| ^ 6 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- The canonical cubic energy of any positive probability weight is bounded
by the universal sixth-moment constant. -/
theorem threeStepWeightEnergy_lt_sixNodeCubicEnergyUpper
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1) :
    threeStepWeightEnergy lam w < sixNodeCubicEnergyUpper lam := by
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hminimal := generalMonicEnergy_minimal 3 lam w
    (0 : Fin 3 → ℝ) hdet (fun i ↦ (hw i).le)
  have henergyMoment :
      threeStepWeightEnergy lam w ≤ ∑ i : Fin 6, w i * |lam i| ^ 6 := by
    calc
      threeStepWeightEnergy lam w =
          generalMonicEnergy 3 lam w
            (generalMonicCoefficients 3 lam w) := rfl
      _ ≤ generalMonicEnergy 3 lam w (0 : Fin 3 → ℝ) := hminimal
      _ = ∑ i : Fin 6, w i * |lam i| ^ 6 := by
        unfold generalMonicEnergy
        apply Finset.sum_congr rfl
        intro i _
        simp only [generalMonicEval, lowerPolynomialEval]
        simp
        rw [show |lam i| ^ 6 = |lam i ^ 3| ^ 2 by
          rw [abs_pow]
          ring, sq_abs]
        simp
  have hweightOne (i : Fin 6) : w i ≤ 1 := by
    calc
      w i ≤ ∑ j : Fin 6, w j :=
        Finset.single_le_sum (fun j _ ↦ (hw j).le) (Finset.mem_univ i)
      _ = 1 := hsum
  have hmoment :
      ∑ i : Fin 6, w i * |lam i| ^ 6 ≤
        ∑ i : Fin 6, |lam i| ^ 6 := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_left (by positivity) (hweightOne i)
  unfold sixNodeCubicEnergyUpper
  linarith

/-- Explicit positive floor for `D(rho) / d_rho` on the closed lower-root
interval. -/
def sixNodeLowerNodalGapQuotientFloor (lam : Fin 6 → ℝ) : ℝ :=
  (lam 1 - lam 0) * (lam 3 - lam 2) *
    (lam 4 - lam 2) * (lam 5 - lam 2)

/-- Explicit positive floor for `D(sigma) / d_sigma` on the closed
upper-root interval. -/
def sixNodeUpperNodalGapQuotientFloor (lam : Fin 6 → ℝ) : ℝ :=
  (lam 3 - lam 0) * (lam 3 - lam 1) *
    (lam 3 - lam 2) * (lam 5 - lam 4)

theorem sixNodeLowerNodalGapQuotientFloor_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeLowerNodalGapQuotientFloor lam := by
  unfold sixNodeLowerNodalGapQuotientFloor
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have h02 : lam 0 < lam 2 := h01.trans h12
  have h24 : lam 2 < lam 4 := h23.trans h34
  have h25 : lam 2 < lam 5 := h24.trans h45
  positivity

theorem sixNodeUpperNodalGapQuotientFloor_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeUpperNodalGapQuotientFloor lam := by
  unfold sixNodeUpperNodalGapQuotientFloor
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have h03 : lam 0 < lam 3 := h01.trans (h12.trans h23)
  have h13 : lam 1 < lam 3 := h12.trans h23
  positivity

theorem sixNodeLowerNodalGapQuotientFloor_le
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho : ℝ} (hrho : rho ∈ Icc (lam 1) (lam 2)) :
    sixNodeLowerNodalGapQuotientFloor lam ≤
      sixNodeLowerNodalGapQuotient lam rho := by
  rw [show sixNodeLowerNodalGapQuotient lam rho =
      (rho - lam 0) * (lam 3 - rho) *
        (lam 4 - rho) * (lam 5 - rho) by
    unfold sixNodeLowerNodalGapQuotient
    ring]
  unfold sixNodeLowerNodalGapQuotientFloor
  have h10 : 0 ≤ lam 1 - lam 0 := (sub_pos.mpr hord.1).le
  have h32 : 0 ≤ lam 3 - lam 2 := (sub_pos.mpr hord.2.2.1).le
  have h42 : 0 ≤ lam 4 - lam 2 :=
    (sub_pos.mpr (hord.2.2.1.trans hord.2.2.2.1)).le
  have h52 : 0 ≤ lam 5 - lam 2 :=
    (sub_pos.mpr
      (hord.2.2.1.trans (hord.2.2.2.1.trans hord.2.2.2.2))).le
  have h0 : lam 1 - lam 0 ≤ rho - lam 0 :=
    sub_le_sub_right hrho.1 (lam 0)
  have h3 : lam 3 - lam 2 ≤ lam 3 - rho :=
    sub_le_sub_left hrho.2 (lam 3)
  have h4 : lam 4 - lam 2 ≤ lam 4 - rho :=
    sub_le_sub_left hrho.2 (lam 4)
  have h5 : lam 5 - lam 2 ≤ lam 5 - rho :=
    sub_le_sub_left hrho.2 (lam 5)
  have hr0 : 0 ≤ rho - lam 0 := h10.trans h0
  have hr3 : 0 ≤ lam 3 - rho := h32.trans h3
  have hr4 : 0 ≤ lam 4 - rho := h42.trans h4
  have hr5 : 0 ≤ lam 5 - rho := h52.trans h5
  exact mul_le_mul
    (mul_le_mul (mul_le_mul h0 h3 h32 hr0) h4 h42
      (mul_nonneg hr0 hr3))
    h5 h52 (mul_nonneg (mul_nonneg hr0 hr3) hr4)

theorem sixNodeUpperNodalGapQuotientFloor_le
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {sigma : ℝ} (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    sixNodeUpperNodalGapQuotientFloor lam ≤
      sixNodeUpperNodalGapQuotient lam sigma := by
  rw [show sixNodeUpperNodalGapQuotient lam sigma =
      (sigma - lam 0) * (sigma - lam 1) *
        (sigma - lam 2) * (lam 5 - sigma) by
    unfold sixNodeUpperNodalGapQuotient
    ring]
  unfold sixNodeUpperNodalGapQuotientFloor
  have h30 : 0 ≤ lam 3 - lam 0 :=
    (sub_pos.mpr (hord.1.trans (hord.2.1.trans hord.2.2.1))).le
  have h31 : 0 ≤ lam 3 - lam 1 :=
    (sub_pos.mpr (hord.2.1.trans hord.2.2.1)).le
  have h32 : 0 ≤ lam 3 - lam 2 := (sub_pos.mpr hord.2.2.1).le
  have h54 : 0 ≤ lam 5 - lam 4 := (sub_pos.mpr hord.2.2.2.2).le
  have h0 : lam 3 - lam 0 ≤ sigma - lam 0 :=
    sub_le_sub_right hsigma.1 (lam 0)
  have h1 : lam 3 - lam 1 ≤ sigma - lam 1 :=
    sub_le_sub_right hsigma.1 (lam 1)
  have h2 : lam 3 - lam 2 ≤ sigma - lam 2 :=
    sub_le_sub_right hsigma.1 (lam 2)
  have h5 : lam 5 - lam 4 ≤ lam 5 - sigma :=
    sub_le_sub_left hsigma.2 (lam 5)
  have hs0 : 0 ≤ sigma - lam 0 := h30.trans h0
  have hs1 : 0 ≤ sigma - lam 1 := h31.trans h1
  have hs2 : 0 ≤ sigma - lam 2 := h32.trans h2
  have hs5 : 0 ≤ lam 5 - sigma := h54.trans h5
  exact mul_le_mul
    (mul_le_mul (mul_le_mul h0 h1 h31 hs0) h2 h32
      (mul_nonneg hs0 hs1))
    h5 h54 (mul_nonneg (mul_nonneg hs0 hs1) hs2)

/-- Explicit lower magnitude for the lower coefficient. -/
def sixNodeLowerRootPrincipalRate (lam : Fin 6 → ℝ) : ℝ :=
  2 * sixNodeLowerNodalGapQuotientFloor lam /
    (sixNodeCubicEnergyUpper lam * (lam 4 - lam 1))

/-- Explicit lower magnitude for the upper coefficient. -/
def sixNodeUpperRootPrincipalRate (lam : Fin 6 → ℝ) : ℝ :=
  2 * sixNodeUpperNodalGapQuotientFloor lam /
    (sixNodeCubicEnergyUpper lam * (lam 4 - lam 1))

theorem sixNodeLowerRootPrincipalRate_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeLowerRootPrincipalRate lam := by
  unfold sixNodeLowerRootPrincipalRate
  exact div_pos
    (mul_pos (by norm_num) (sixNodeLowerNodalGapQuotientFloor_pos hord))
    (mul_pos (sixNodeCubicEnergyUpper_pos lam)
      (sub_pos.mpr (hord.2.1.trans
        (hord.2.2.1.trans hord.2.2.2.1))))

theorem sixNodeUpperRootPrincipalRate_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeUpperRootPrincipalRate lam := by
  unfold sixNodeUpperRootPrincipalRate
  exact div_pos
    (mul_pos (by norm_num) (sixNodeUpperNodalGapQuotientFloor_pos hord))
    (mul_pos (sixNodeCubicEnergyUpper_pos lam)
      (sub_pos.mpr (hord.2.1.trans
        (hord.2.2.1.trans hord.2.2.2.1))))

theorem sixNodeRootPrincipalCoefficients_uniform_rates
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin 6, w i = 1)
    {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    sixNodeLowerRootPrincipalCoefficient lam w rho sigma ≤
        -sixNodeLowerRootPrincipalRate lam ∧
      sixNodeUpperRootPrincipalRate lam ≤
        sixNodeUpperRootPrincipalCoefficient lam w rho sigma := by
  have hH : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have hHupper : threeStepWeightEnergy lam w <
      sixNodeCubicEnergyUpper lam :=
    threeStepWeightEnergy_lt_sixNodeCubicEnergyUpper hord.injective hw hsum
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hsepUpper : sigma - rho ≤ lam 4 - lam 1 :=
    sub_le_sub hsigma.2.le hrho.1.le
  have hsepMax : 0 < lam 4 - lam 1 :=
    sub_pos.mpr (hord.2.1.trans
      (hord.2.2.1.trans hord.2.2.2.1))
  have hdenUpper :
      threeStepWeightEnergy lam w * (sigma - rho) ≤
        sixNodeCubicEnergyUpper lam * (lam 4 - lam 1) :=
    mul_le_mul hHupper.le hsepUpper (sub_pos.mpr hrs).le
      (sixNodeCubicEnergyUpper_pos lam).le
  have hrhoClosed : rho ∈ Icc (lam 1) (lam 2) := ⟨hrho.1.le, hrho.2.le⟩
  have hsigmaClosed : sigma ∈ Icc (lam 3) (lam 4) :=
    ⟨hsigma.1.le, hsigma.2.le⟩
  have hqRho := sixNodeLowerNodalGapQuotientFloor_le hord hrhoClosed
  have hqSigma := sixNodeUpperNodalGapQuotientFloor_le hord hsigmaClosed
  have hden : 0 < threeStepWeightEnergy lam w * (sigma - rho) :=
    mul_pos hH (sub_pos.mpr hrs)
  have hdenMax : 0 <
      sixNodeCubicEnergyUpper lam * (lam 4 - lam 1) :=
    mul_pos (sixNodeCubicEnergyUpper_pos lam) hsepMax
  have hnumRho : 0 ≤ 2 * sixNodeLowerNodalGapQuotientFloor lam :=
    (mul_pos (by norm_num)
      (sixNodeLowerNodalGapQuotientFloor_pos hord)).le
  have hnumSigma : 0 ≤ 2 * sixNodeUpperNodalGapQuotientFloor lam :=
    (mul_pos (by norm_num)
      (sixNodeUpperNodalGapQuotientFloor_pos hord)).le
  have hratioRho :
      sixNodeLowerRootPrincipalRate lam ≤
        2 * sixNodeLowerNodalGapQuotient lam rho /
          (threeStepWeightEnergy lam w * (sigma - rho)) := by
    unfold sixNodeLowerRootPrincipalRate
    apply (div_le_div_iff₀ hdenMax hden).2
    calc
      (2 * sixNodeLowerNodalGapQuotientFloor lam) *
          (threeStepWeightEnergy lam w * (sigma - rho)) ≤
        (2 * sixNodeLowerNodalGapQuotient lam rho) *
          (threeStepWeightEnergy lam w * (sigma - rho)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqRho (by norm_num)) hden.le
      _ ≤ (2 * sixNodeLowerNodalGapQuotient lam rho) *
          (sixNodeCubicEnergyUpper lam * (lam 4 - lam 1)) := by
            exact mul_le_mul_of_nonneg_left hdenUpper
              (mul_nonneg (by norm_num)
                (sixNodeLowerNodalGapQuotient_pos hord hrhoClosed).le)
  have hratioSigma :
      sixNodeUpperRootPrincipalRate lam ≤
        2 * sixNodeUpperNodalGapQuotient lam sigma /
          (threeStepWeightEnergy lam w * (sigma - rho)) := by
    unfold sixNodeUpperRootPrincipalRate
    apply (div_le_div_iff₀ hdenMax hden).2
    calc
      (2 * sixNodeUpperNodalGapQuotientFloor lam) *
          (threeStepWeightEnergy lam w * (sigma - rho)) ≤
        (2 * sixNodeUpperNodalGapQuotient lam sigma) *
          (threeStepWeightEnergy lam w * (sigma - rho)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqSigma (by norm_num)) hden.le
      _ ≤ (2 * sixNodeUpperNodalGapQuotient lam sigma) *
          (sixNodeCubicEnergyUpper lam * (lam 4 - lam 1)) := by
            exact mul_le_mul_of_nonneg_left hdenUpper
              (mul_nonneg (by norm_num)
                (sixNodeUpperNodalGapQuotient_pos hord hsigmaClosed).le)
  have hlow := sixNodeLowerRootPrincipalCoefficient_eq_regularized
    hH.ne' hrs.ne (sixNodeLowerRootGapWeight_pos hrho).ne'
  have hupp := sixNodeUpperRootPrincipalCoefficient_eq_regularized
    hH.ne' hrs.ne (sixNodeUpperRootGapWeight_pos hsigma).ne'
  constructor
  · rw [hlow]
    rw [show rho - sigma = -(sigma - rho) by ring, mul_neg, div_neg]
    exact neg_le_neg hratioRho
  · rw [hupp]
    simpa only [mul_assoc] using hratioSigma

namespace SixNodeOrbitMovingBaseChartData

/-- Boundary-chart estimates for the actual orbit.
The exact face invariance and collision promotion are
responsible for the two displayed cross-gap estimates.  Analytic continuity
from the fixed sheet is recorded only through a half-rate proximity bound;
the uniform rates themselves are supplied unconditionally above. -/
structure ActualBoundaryDividedRootIncrementControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data) where
  coefficientRho : ℕ → ℝ
  coefficientSigma : ℕ → ℝ
  crossBound : ℝ
  crossBound_nonneg : 0 ≤ crossBound
  coefficientRho_close : ∀ n,
    |coefficientRho n -
        sixNodeLowerRootPrincipalCoefficient lam (chart.baseWeight n)
          (rho n) (sigma n)| ≤ sixNodeLowerRootPrincipalRate lam / 2
  coefficientSigma_close : ∀ n,
    |coefficientSigma n -
        sixNodeUpperRootPrincipalCoefficient lam (chart.baseWeight n)
          (rho n) (sigma n)| ≤ sixNodeUpperRootPrincipalRate lam / 2
  lower_remainder_bound : ∀ n,
    |data.lowerCombinedNormalContribution n -
        sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
          data.lowerIncomingNormal n| ≤
      crossBound * sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2
  upper_remainder_bound : ∀ n,
    |data.upperCombinedNormalContribution n -
        sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
          data.upperIncomingNormal n| ≤
      crossBound * sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2

/-- Once the signed boundary-chart division has supplied only the preceding
analytic control, the full uniform divided estimates follow with the
explicit half-rates. -/
def uniformDividedRootIncrementEstimates_of_actualBoundaryControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (control : ActualBoundaryDividedRootIncrementControl hord data chart) :
    UniformDividedRootIncrementEstimates hord data chart := by
  let lowerRate := sixNodeLowerRootPrincipalRate lam / 2
  let upperRate := sixNodeUpperRootPrincipalRate lam / 2
  refine {
    coefficientRho := control.coefficientRho
    coefficientSigma := control.coefficientSigma
    lowerRate := lowerRate
    upperRate := upperRate
    crossBound := control.crossBound
    lowerRate_pos := div_pos (sixNodeLowerRootPrincipalRate_pos hord) (by norm_num)
    upperRate_pos := div_pos (sixNodeUpperRootPrincipalRate_pos hord) (by norm_num)
    crossBound_nonneg := control.crossBound_nonneg
    coefficientRho_le := ?_
    coefficientSigma_ge := ?_
    lower_remainder_bound := control.lower_remainder_bound
    upper_remainder_bound := control.upper_remainder_bound }
  · intro n
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord
        (chart.base_positive n) (chart.base_sum n)
        (data.root0 n).2.1 (data.root0 n).2.2).1
    have hclose := (abs_le.mp (control.coefficientRho_close n)).2
    dsimp [lowerRate]
    linarith
  · intro n
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord
        (chart.base_positive n) (chart.base_sum n)
        (data.root0 n).2.1 (data.root0 n).2.2).2
    have hclose := (abs_le.mp (control.coefficientSigma_close n)).1
    dsimp [upperRate]
    linarith

/-- Existential form convenient for an eventual signed-chart construction. -/
theorem nonempty_uniformDividedRootIncrementEstimates_of_actualBoundaryControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (hcontrol : Nonempty
      (ActualBoundaryDividedRootIncrementControl hord data chart)) :
    Nonempty (UniformDividedRootIncrementEstimates hord data chart) := by
  exact hcontrol.map
    (uniformDividedRootIncrementEstimates_of_actualBoundaryControl
      hord data chart)

end SixNodeOrbitMovingBaseChartData

end

end ProofProject
