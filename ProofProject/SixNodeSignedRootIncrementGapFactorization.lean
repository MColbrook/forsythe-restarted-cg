module

public import ProofProject.SixNodeOrbitCombinedRootNormalForm

@[expose] public section


/-!
# Endpoint-safe gap factorization of signed six-node root increments

The exact one-phase root coefficient contains the nodal polynomial at the
current root. Its two vanishing endpoint factors can be cancelled
algebraically, without division by the root gap. This module gives that
factorization and transports the intermediate-phase gap back to the current
gap by an exact polynomial identity. Thus a two-phase increment is a current
gap times two coefficients of the correct sign even arbitrarily close to a
root endpoint.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- Endpoint-regular part of the lower one-phase root-increment coefficient. -/
def sixNodeLowerRootIncrementRegularizedCoefficient
    (lam : Fin 6 → ℝ) (next : SixNodeFactorPhase lam)
    (rho sigmaNext : ℝ) : ℝ :=
  sixNodeLowerNodalGapQuotient lam rho /
    (next.energy * (rho - sigmaNext))

/-- Endpoint-regular part of the upper one-phase root-increment coefficient. -/
def sixNodeUpperRootIncrementRegularizedCoefficient
    (lam : Fin 6 → ℝ) (next : SixNodeFactorPhase lam)
    (sigma rhoNext : ℝ) : ℝ :=
  sixNodeUpperNodalGapQuotient lam sigma /
    (next.energy * (sigma - rhoNext))

/-- Exact lower gap factorization.  No nonvanishing hypothesis is needed. -/
theorem sixNodeLowerRootIncrementCoefficient_eq_gap_mul_regularized
    (lam : Fin 6 → ℝ) (next : SixNodeFactorPhase lam)
    (rho sigmaNext : ℝ) :
    sixNodeLowerRootIncrementCoefficient lam next rho sigmaNext =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerRootIncrementRegularizedCoefficient
          lam next rho sigmaNext := by
  unfold sixNodeLowerRootIncrementCoefficient
  unfold sixNodeLowerRootIncrementRegularizedCoefficient
  rw [sixNodeNodalPolynomial_eval_eq_lowerGap_mul_quotient]
  ring

/-- Exact upper gap factorization, including both closed root endpoints. -/
theorem sixNodeUpperRootIncrementCoefficient_eq_gap_mul_regularized
    (lam : Fin 6 → ℝ) (next : SixNodeFactorPhase lam)
    (sigma rhoNext : ℝ) :
    sixNodeUpperRootIncrementCoefficient lam next sigma rhoNext =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperRootIncrementRegularizedCoefficient
          lam next sigma rhoNext := by
  unfold sixNodeUpperRootIncrementCoefficient
  unfold sixNodeUpperRootIncrementRegularizedCoefficient
  rw [sixNodeNodalPolynomial_eval_eq_upperGap_mul_quotient]
  ring

/-- The regularized lower coefficient remains strictly negative on the full
closed lower/upper root rectangle. -/
theorem sixNodeLowerRootIncrementRegularizedCoefficient_neg
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {next : SixNodeFactorPhase lam} (henergy : 0 < next.energy)
    {rho sigmaNext : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigmaNext : sigmaNext ∈ Icc (lam 3) (lam 4)) :
    sixNodeLowerRootIncrementRegularizedCoefficient
      lam next rho sigmaNext < 0 := by
  have hrs : rho < sigmaNext :=
    hrho.2.trans_lt (hord.2.2.1.trans_le hsigmaNext.1)
  exact div_neg_of_pos_of_neg
    (sixNodeLowerNodalGapQuotient_pos hord hrho)
    (mul_neg_of_pos_of_neg henergy (sub_neg.mpr hrs))

/-- The regularized upper coefficient remains strictly positive on the full
closed root rectangle. -/
theorem sixNodeUpperRootIncrementRegularizedCoefficient_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {next : SixNodeFactorPhase lam} (henergy : 0 < next.energy)
    {sigma rhoNext : ℝ}
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hrhoNext : rhoNext ∈ Icc (lam 1) (lam 2)) :
    0 < sixNodeUpperRootIncrementRegularizedCoefficient
      lam next sigma rhoNext := by
  have hrs : rhoNext < sigma :=
    hrhoNext.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  exact div_pos
    (sixNodeUpperNodalGapQuotient_pos hord hsigma)
    (mul_pos henergy (sub_pos.mpr hrs))

/-- Explicit ceiling for the lower regularized nodal quotient on its closed
root interval. -/
def sixNodeLowerNodalGapQuotientCeiling (lam : Fin 6 → ℝ) : ℝ :=
  (lam 2 - lam 0) * (lam 3 - lam 1) *
    (lam 4 - lam 1) * (lam 5 - lam 1)

/-- Explicit ceiling for the upper regularized nodal quotient. -/
def sixNodeUpperNodalGapQuotientCeiling (lam : Fin 6 → ℝ) : ℝ :=
  (lam 4 - lam 0) * (lam 4 - lam 1) *
    (lam 4 - lam 2) * (lam 5 - lam 3)

theorem sixNodeLowerNodalGapQuotientCeiling_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeLowerNodalGapQuotientCeiling lam := by
  unfold sixNodeLowerNodalGapQuotientCeiling
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have h02 : lam 0 < lam 2 := h01.trans h12
  have h13 : lam 1 < lam 3 := h12.trans h23
  have h14 : lam 1 < lam 4 := h13.trans h34
  have h15 : lam 1 < lam 5 := h14.trans h45
  positivity

theorem sixNodeUpperNodalGapQuotientCeiling_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeUpperNodalGapQuotientCeiling lam := by
  unfold sixNodeUpperNodalGapQuotientCeiling
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have h04 : lam 0 < lam 4 := h01.trans (h12.trans (h23.trans h34))
  have h14 : lam 1 < lam 4 := h12.trans (h23.trans h34)
  have h24 : lam 2 < lam 4 := h23.trans h34
  have h35 : lam 3 < lam 5 := h34.trans h45
  positivity

theorem sixNodeLowerNodalGapQuotient_le_ceiling
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho : ℝ} (hrho : rho ∈ Icc (lam 1) (lam 2)) :
    sixNodeLowerNodalGapQuotient lam rho ≤
      sixNodeLowerNodalGapQuotientCeiling lam := by
  rw [show sixNodeLowerNodalGapQuotient lam rho =
      (rho - lam 0) * (lam 3 - rho) *
        (lam 4 - rho) * (lam 5 - rho) by
    unfold sixNodeLowerNodalGapQuotient
    ring]
  unfold sixNodeLowerNodalGapQuotientCeiling
  have h20 : 0 ≤ lam 2 - lam 0 :=
    (sub_pos.mpr (hord.1.trans hord.2.1)).le
  have h31 : 0 ≤ lam 3 - lam 1 :=
    (sub_pos.mpr (hord.2.1.trans hord.2.2.1)).le
  have h41 : 0 ≤ lam 4 - lam 1 :=
    (sub_pos.mpr (hord.2.1.trans
      (hord.2.2.1.trans hord.2.2.2.1))).le
  have h51 : 0 ≤ lam 5 - lam 1 :=
    (sub_pos.mpr (hord.2.1.trans
      (hord.2.2.1.trans
        (hord.2.2.2.1.trans hord.2.2.2.2)))).le
  have h0 : rho - lam 0 ≤ lam 2 - lam 0 :=
    sub_le_sub_right hrho.2 (lam 0)
  have h3 : lam 3 - rho ≤ lam 3 - lam 1 :=
    sub_le_sub_left hrho.1 (lam 3)
  have h4 : lam 4 - rho ≤ lam 4 - lam 1 :=
    sub_le_sub_left hrho.1 (lam 4)
  have h5 : lam 5 - rho ≤ lam 5 - lam 1 :=
    sub_le_sub_left hrho.1 (lam 5)
  have hr0 : 0 ≤ rho - lam 0 :=
    (sub_nonneg.mpr (hord.1.le.trans hrho.1))
  have hr3 : 0 ≤ lam 3 - rho :=
    sub_nonneg.mpr (hrho.2.trans (hord.2.2.1.le))
  have hr4 : 0 ≤ lam 4 - rho :=
    sub_nonneg.mpr (hrho.2.trans
      (hord.2.2.1.le.trans hord.2.2.2.1.le))
  have hr5 : 0 ≤ lam 5 - rho :=
    sub_nonneg.mpr (hrho.2.trans
      (hord.2.2.1.le.trans
        (hord.2.2.2.1.le.trans hord.2.2.2.2.le)))
  exact mul_le_mul
    (mul_le_mul (mul_le_mul h0 h3 hr3 h20) h4
      hr4 (mul_nonneg h20 h31))
    h5 hr5
      (mul_nonneg (mul_nonneg h20 h31) h41)

theorem sixNodeUpperNodalGapQuotient_le_ceiling
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {sigma : ℝ} (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    sixNodeUpperNodalGapQuotient lam sigma ≤
      sixNodeUpperNodalGapQuotientCeiling lam := by
  rw [show sixNodeUpperNodalGapQuotient lam sigma =
      (sigma - lam 0) * (sigma - lam 1) *
        (sigma - lam 2) * (lam 5 - sigma) by
    unfold sixNodeUpperNodalGapQuotient
    ring]
  unfold sixNodeUpperNodalGapQuotientCeiling
  have h40 : 0 ≤ lam 4 - lam 0 :=
    (sub_pos.mpr (hord.1.trans
      (hord.2.1.trans (hord.2.2.1.trans hord.2.2.2.1)))).le
  have h41 : 0 ≤ lam 4 - lam 1 :=
    (sub_pos.mpr (hord.2.1.trans
      (hord.2.2.1.trans hord.2.2.2.1))).le
  have h42 : 0 ≤ lam 4 - lam 2 :=
    (sub_pos.mpr (hord.2.2.1.trans hord.2.2.2.1)).le
  have h53 : 0 ≤ lam 5 - lam 3 :=
    (sub_pos.mpr (hord.2.2.2.1.trans hord.2.2.2.2)).le
  have h0 : sigma - lam 0 ≤ lam 4 - lam 0 :=
    sub_le_sub_right hsigma.2 (lam 0)
  have h1 : sigma - lam 1 ≤ lam 4 - lam 1 :=
    sub_le_sub_right hsigma.2 (lam 1)
  have h2 : sigma - lam 2 ≤ lam 4 - lam 2 :=
    sub_le_sub_right hsigma.2 (lam 2)
  have h5 : lam 5 - sigma ≤ lam 5 - lam 3 :=
    sub_le_sub_left hsigma.1 (lam 5)
  have hs0 : 0 ≤ sigma - lam 0 :=
    sub_nonneg.mpr ((hord.1.le.trans
      (hord.2.1.le.trans hord.2.2.1.le)).trans hsigma.1)
  have hs1 : 0 ≤ sigma - lam 1 :=
    sub_nonneg.mpr ((hord.2.1.le.trans hord.2.2.1.le).trans hsigma.1)
  have hs2 : 0 ≤ sigma - lam 2 :=
    sub_nonneg.mpr (hord.2.2.1.le.trans hsigma.1)
  have hs5 : 0 ≤ lam 5 - sigma :=
    sub_nonneg.mpr (hsigma.2.trans
      (hord.2.2.2.2.le))
  exact mul_le_mul
    (mul_le_mul (mul_le_mul h0 h1 hs1 h40) h2
      hs2 (mul_nonneg h40 h41))
    h5 hs5
      (mul_nonneg (mul_nonneg h40 h41) h42)

/-- Explicit magnitude bound for the lower regularized coefficient.  An
energy floor is the only phase-dependent input. -/
theorem abs_sixNodeLowerRootIncrementRegularizedCoefficient_le
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {energyMin : ℝ} (henergyMin : 0 < energyMin)
    {next : SixNodeFactorPhase lam}
    (henergy : energyMin ≤ next.energy)
    {rho sigmaNext : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigmaNext : sigmaNext ∈ Icc (lam 3) (lam 4)) :
    |sixNodeLowerRootIncrementRegularizedCoefficient
        lam next rho sigmaNext| ≤
      sixNodeLowerNodalGapQuotientCeiling lam /
        (energyMin * (lam 3 - lam 2)) := by
  have henergyPos : 0 < next.energy := henergyMin.trans_le henergy
  have hsepMin : lam 3 - lam 2 ≤ sigmaNext - rho :=
    sub_le_sub hsigmaNext.1 hrho.2
  have hsepPos : 0 < sigmaNext - rho :=
    sub_pos.mpr (hrho.2.trans_lt
      (hord.2.2.1.trans_le hsigmaNext.1))
  have hgapPos : 0 < lam 3 - lam 2 := sub_pos.mpr hord.2.2.1
  have hden : 0 < next.energy * (sigmaNext - rho) :=
    mul_pos henergyPos hsepPos
  have hdenMin : 0 < energyMin * (lam 3 - lam 2) :=
    mul_pos henergyMin hgapPos
  have hdenLower : energyMin * (lam 3 - lam 2) ≤
      next.energy * (sigmaNext - rho) :=
    mul_le_mul henergy hsepMin hgapPos.le henergyPos.le
  have hqPos := sixNodeLowerNodalGapQuotient_pos hord hrho
  have hqBound := sixNodeLowerNodalGapQuotient_le_ceiling hord hrho
  have hratio : sixNodeLowerNodalGapQuotient lam rho /
        (next.energy * (sigmaNext - rho)) ≤
      sixNodeLowerNodalGapQuotientCeiling lam /
        (energyMin * (lam 3 - lam 2)) := by
    apply (div_le_div_iff₀ hden hdenMin).2
    calc
      sixNodeLowerNodalGapQuotient lam rho *
          (energyMin * (lam 3 - lam 2)) ≤
        sixNodeLowerNodalGapQuotientCeiling lam *
          (energyMin * (lam 3 - lam 2)) :=
            mul_le_mul_of_nonneg_right hqBound hdenMin.le
      _ ≤ sixNodeLowerNodalGapQuotientCeiling lam *
          (next.energy * (sigmaNext - rho)) :=
            mul_le_mul_of_nonneg_left hdenLower
              (sixNodeLowerNodalGapQuotientCeiling_pos hord).le
  unfold sixNodeLowerRootIncrementRegularizedCoefficient
  rw [show next.energy * (rho - sigmaNext) =
      -(next.energy * (sigmaNext - rho)) by ring,
    div_neg, abs_neg, abs_of_pos (div_pos hqPos hden)]
  exact hratio

/-- Explicit upper regularized-coefficient magnitude bound. -/
theorem abs_sixNodeUpperRootIncrementRegularizedCoefficient_le
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {energyMin : ℝ} (henergyMin : 0 < energyMin)
    {next : SixNodeFactorPhase lam}
    (henergy : energyMin ≤ next.energy)
    {sigma rhoNext : ℝ}
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hrhoNext : rhoNext ∈ Icc (lam 1) (lam 2)) :
    |sixNodeUpperRootIncrementRegularizedCoefficient
        lam next sigma rhoNext| ≤
      sixNodeUpperNodalGapQuotientCeiling lam /
        (energyMin * (lam 3 - lam 2)) := by
  have henergyPos : 0 < next.energy := henergyMin.trans_le henergy
  have hsepMin : lam 3 - lam 2 ≤ sigma - rhoNext :=
    sub_le_sub hsigma.1 hrhoNext.2
  have hsepPos : 0 < sigma - rhoNext :=
    sub_pos.mpr (hrhoNext.2.trans_lt
      (hord.2.2.1.trans_le hsigma.1))
  have hgapPos : 0 < lam 3 - lam 2 := sub_pos.mpr hord.2.2.1
  have hden : 0 < next.energy * (sigma - rhoNext) :=
    mul_pos henergyPos hsepPos
  have hdenMin : 0 < energyMin * (lam 3 - lam 2) :=
    mul_pos henergyMin hgapPos
  have hdenLower : energyMin * (lam 3 - lam 2) ≤
      next.energy * (sigma - rhoNext) :=
    mul_le_mul henergy hsepMin hgapPos.le henergyPos.le
  have hqPos := sixNodeUpperNodalGapQuotient_pos hord hsigma
  have hqBound := sixNodeUpperNodalGapQuotient_le_ceiling hord hsigma
  have hratio : sixNodeUpperNodalGapQuotient lam sigma /
        (next.energy * (sigma - rhoNext)) ≤
      sixNodeUpperNodalGapQuotientCeiling lam /
        (energyMin * (lam 3 - lam 2)) := by
    apply (div_le_div_iff₀ hden hdenMin).2
    calc
      sixNodeUpperNodalGapQuotient lam sigma *
          (energyMin * (lam 3 - lam 2)) ≤
        sixNodeUpperNodalGapQuotientCeiling lam *
          (energyMin * (lam 3 - lam 2)) :=
            mul_le_mul_of_nonneg_right hqBound hdenMin.le
      _ ≤ sixNodeUpperNodalGapQuotientCeiling lam *
          (next.energy * (sigma - rhoNext)) :=
            mul_le_mul_of_nonneg_left hdenLower
              (sixNodeUpperNodalGapQuotientCeiling_pos hord).le
  unfold sixNodeUpperRootIncrementRegularizedCoefficient
  rw [abs_of_pos (div_pos hqPos hden)]
  exact hratio

/-- Uniform lower regularized-coefficient bound associated to an energy
floor. -/
def sixNodeLowerRootIncrementRegularizedBound
    (lam : Fin 6 → ℝ) (energyMin : ℝ) : ℝ :=
  sixNodeLowerNodalGapQuotientCeiling lam /
    (energyMin * (lam 3 - lam 2))

/-- Uniform upper regularized-coefficient bound associated to an energy
floor. -/
def sixNodeUpperRootIncrementRegularizedBound
    (lam : Fin 6 → ℝ) (energyMin : ℝ) : ℝ :=
  sixNodeUpperNodalGapQuotientCeiling lam /
    (energyMin * (lam 3 - lam 2))

theorem sixNodeLowerRootIncrementRegularizedBound_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {energyMin : ℝ} (henergyMin : 0 < energyMin) :
    0 < sixNodeLowerRootIncrementRegularizedBound lam energyMin := by
  unfold sixNodeLowerRootIncrementRegularizedBound
  exact div_pos (sixNodeLowerNodalGapQuotientCeiling_pos hord)
    (mul_pos henergyMin (sub_pos.mpr hord.2.2.1))

theorem sixNodeUpperRootIncrementRegularizedBound_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {energyMin : ℝ} (henergyMin : 0 < energyMin) :
    0 < sixNodeUpperRootIncrementRegularizedBound lam energyMin := by
  unfold sixNodeUpperRootIncrementRegularizedBound
  exact div_pos (sixNodeUpperNodalGapQuotientCeiling_pos hord)
    (mul_pos henergyMin (sub_pos.mpr hord.2.2.1))

/-- Explicit one-phase signed increments after endpoint-safe gap
factorization. -/
theorem IsSixNodeFactorNormalStep.signedRootIncrements_gapFactorized
    {lam : Fin 6 → ℝ}
    {current next : SixNodeFactorPhase lam} {U : Polynomial ℝ}
    {rho sigma rhoNext sigmaNext : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hstep : IsSixNodeFactorNormalStep current next U)
    (henergy : 0 < next.energy)
    (hcurrent :
      IsSixNodeInteriorRootPair lam current.secondKind rho sigma)
    (hnext :
      IsSixNodeInteriorRootPair lam next.secondKind rhoNext sigmaNext) :
    sixNodeLowerRootIncrementRegularizedCoefficient
        lam next rho sigmaNext < 0 ∧
      0 < sixNodeUpperRootIncrementRegularizedCoefficient
        lam next sigma rhoNext ∧
      rhoNext - rho =
        sixNodeLowerRootGapWeight lam rho *
          sixNodeLowerRootIncrementRegularizedCoefficient
            lam next rho sigmaNext * U.eval rho ∧
      sigmaNext - sigma =
        sixNodeUpperRootGapWeight lam sigma *
          sixNodeUpperRootIncrementRegularizedCoefficient
            lam next sigma rhoNext * U.eval sigma := by
  have hexplicit := hstep.signedRootIncrements_explicit
    hord henergy hcurrent hnext
  refine ⟨
    sixNodeLowerRootIncrementRegularizedCoefficient_neg hord henergy
      ⟨hcurrent.2.1.1.le, hcurrent.2.1.2.le⟩
      ⟨hnext.2.2.1.le, hnext.2.2.2.le⟩,
    sixNodeUpperRootIncrementRegularizedCoefficient_pos hord henergy
      ⟨hcurrent.2.2.1.le, hcurrent.2.2.2.le⟩
      ⟨hnext.2.1.1.le, hnext.2.1.2.le⟩, ?_, ?_⟩
  · rw [hexplicit.2.2.1,
      sixNodeLowerRootIncrementCoefficient_eq_gap_mul_regularized]
  · rw [hexplicit.2.2.2,
      sixNodeUpperRootIncrementCoefficient_eq_gap_mul_regularized]

/-- Exact transport of the lower endpoint gap across a gap-divisible root
increment.  This identity replaces the potentially singular ratio
`d(rhoNext) / d(rho)`. -/
theorem sixNodeLowerRootGapWeight_update_factor
    (lam : Fin 6 → ℝ) {rho rhoNext a u : ℝ}
    (hinc : rhoNext - rho =
      sixNodeLowerRootGapWeight lam rho * a * u) :
    sixNodeLowerRootGapWeight lam rhoNext =
      sixNodeLowerRootGapWeight lam rho *
        (1 + a * u * (lam 1 + lam 2 - rho - rhoNext)) := by
  calc
    sixNodeLowerRootGapWeight lam rhoNext =
        sixNodeLowerRootGapWeight lam rho +
          (rhoNext - rho) * (lam 1 + lam 2 - rho - rhoNext) := by
            unfold sixNodeLowerRootGapWeight
            ring
    _ = sixNodeLowerRootGapWeight lam rho +
          (sixNodeLowerRootGapWeight lam rho * a * u) *
            (lam 1 + lam 2 - rho - rhoNext) := by rw [hinc]
    _ = sixNodeLowerRootGapWeight lam rho *
        (1 + a * u * (lam 1 + lam 2 - rho - rhoNext)) := by ring

/-- Upper-gap analogue of `sixNodeLowerRootGapWeight_update_factor`. -/
theorem sixNodeUpperRootGapWeight_update_factor
    (lam : Fin 6 → ℝ) {sigma sigmaNext b u : ℝ}
    (hinc : sigmaNext - sigma =
      sixNodeUpperRootGapWeight lam sigma * b * u) :
    sixNodeUpperRootGapWeight lam sigmaNext =
      sixNodeUpperRootGapWeight lam sigma *
        (1 + b * u * (lam 3 + lam 4 - sigma - sigmaNext)) := by
  calc
    sixNodeUpperRootGapWeight lam sigmaNext =
        sixNodeUpperRootGapWeight lam sigma +
          (sigmaNext - sigma) *
            (lam 3 + lam 4 - sigma - sigmaNext) := by
              unfold sixNodeUpperRootGapWeight
              ring
    _ = sixNodeUpperRootGapWeight lam sigma +
          (sixNodeUpperRootGapWeight lam sigma * b * u) *
            (lam 3 + lam 4 - sigma - sigmaNext) := by rw [hinc]
    _ = sixNodeUpperRootGapWeight lam sigma *
        (1 + b * u * (lam 3 + lam 4 - sigma - sigmaNext)) := by ring

/-- The exact lower multiplier transporting the current gap to the
intermediate gap. -/
def sixNodeLowerRootGapTransitionMultiplier
    (lam : Fin 6 → ℝ) (next : SixNodeFactorPhase lam)
    (rho rhoNext sigmaNext : ℝ) (U : Polynomial ℝ) : ℝ :=
  1 + sixNodeLowerRootIncrementRegularizedCoefficient
      lam next rho sigmaNext * U.eval rho *
        (lam 1 + lam 2 - rho - rhoNext)

/-- The exact upper gap-transport multiplier. -/
def sixNodeUpperRootGapTransitionMultiplier
    (lam : Fin 6 → ℝ) (next : SixNodeFactorPhase lam)
    (sigma sigmaNext rhoNext : ℝ) (U : Polynomial ℝ) : ℝ :=
  1 + sixNodeUpperRootIncrementRegularizedCoefficient
      lam next sigma rhoNext * U.eval sigma *
        (lam 3 + lam 4 - sigma - sigmaNext)

/-- Uniform magnitude bound for the lower gap-transport multiplier.  Besides
the energy floor, it uses only a bound for the incoming affine normal at the
current root. -/
theorem abs_sixNodeLowerRootGapTransitionMultiplier_le
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {energyMin : ℝ} (henergyMin : 0 < energyMin)
    {next : SixNodeFactorPhase lam}
    (henergy : energyMin ≤ next.energy)
    {rho rhoNext sigmaNext normalBound : ℝ} {U : Polynomial ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hrhoNext : rhoNext ∈ Icc (lam 1) (lam 2))
    (hsigmaNext : sigmaNext ∈ Icc (lam 3) (lam 4))
    (hnormal : |U.eval rho| ≤ normalBound) :
    |sixNodeLowerRootGapTransitionMultiplier
        lam next rho rhoNext sigmaNext U| ≤
      1 + sixNodeLowerRootIncrementRegularizedBound lam energyMin *
        normalBound * (lam 2 - lam 1) := by
  have ha : |sixNodeLowerRootIncrementRegularizedCoefficient
        lam next rho sigmaNext| ≤
      sixNodeLowerRootIncrementRegularizedBound lam energyMin := by
    simpa [sixNodeLowerRootIncrementRegularizedBound] using
      abs_sixNodeLowerRootIncrementRegularizedCoefficient_le
        hord henergyMin henergy hrho hsigmaNext
  have hA : 0 ≤ sixNodeLowerRootIncrementRegularizedBound
      lam energyMin :=
    (sixNodeLowerRootIncrementRegularizedBound_pos hord henergyMin).le
  have hnormalNonneg : 0 ≤ normalBound :=
    (abs_nonneg (U.eval rho)).trans hnormal
  have hwidth : 0 ≤ lam 2 - lam 1 := (sub_pos.mpr hord.2.1).le
  have hlinear : |lam 1 + lam 2 - rho - rhoNext| ≤
      lam 2 - lam 1 := by
    rw [abs_le]
    constructor <;> linarith [hrho.1, hrho.2, hrhoNext.1, hrhoNext.2]
  have hau :
      |sixNodeLowerRootIncrementRegularizedCoefficient
          lam next rho sigmaNext| * |U.eval rho| ≤
        sixNodeLowerRootIncrementRegularizedBound lam energyMin *
          normalBound :=
    mul_le_mul ha hnormal (abs_nonneg _) hA
  have haul :
      |sixNodeLowerRootIncrementRegularizedCoefficient
          lam next rho sigmaNext| * |U.eval rho| *
          |lam 1 + lam 2 - rho - rhoNext| ≤
        sixNodeLowerRootIncrementRegularizedBound lam energyMin *
          normalBound * (lam 2 - lam 1) :=
    mul_le_mul hau hlinear (abs_nonneg _)
      (mul_nonneg hA hnormalNonneg)
  unfold sixNodeLowerRootGapTransitionMultiplier
  calc
    |1 + sixNodeLowerRootIncrementRegularizedCoefficient
          lam next rho sigmaNext * U.eval rho *
            (lam 1 + lam 2 - rho - rhoNext)| ≤
        |(1 : ℝ)| +
          |sixNodeLowerRootIncrementRegularizedCoefficient
            lam next rho sigmaNext * U.eval rho *
              (lam 1 + lam 2 - rho - rhoNext)| := abs_add_le _ _
    _ = 1 +
        |sixNodeLowerRootIncrementRegularizedCoefficient
          lam next rho sigmaNext| * |U.eval rho| *
            |lam 1 + lam 2 - rho - rhoNext| := by
          simp only [abs_one, abs_mul]
    _ ≤ 1 + sixNodeLowerRootIncrementRegularizedBound lam energyMin *
        normalBound * (lam 2 - lam 1) := add_le_add le_rfl haul

/-- Uniform upper gap-transport multiplier bound. -/
theorem abs_sixNodeUpperRootGapTransitionMultiplier_le
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {energyMin : ℝ} (henergyMin : 0 < energyMin)
    {next : SixNodeFactorPhase lam}
    (henergy : energyMin ≤ next.energy)
    {sigma sigmaNext rhoNext normalBound : ℝ} {U : Polynomial ℝ}
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hsigmaNext : sigmaNext ∈ Icc (lam 3) (lam 4))
    (hrhoNext : rhoNext ∈ Icc (lam 1) (lam 2))
    (hnormal : |U.eval sigma| ≤ normalBound) :
    |sixNodeUpperRootGapTransitionMultiplier
        lam next sigma sigmaNext rhoNext U| ≤
      1 + sixNodeUpperRootIncrementRegularizedBound lam energyMin *
        normalBound * (lam 4 - lam 3) := by
  have hb : |sixNodeUpperRootIncrementRegularizedCoefficient
        lam next sigma rhoNext| ≤
      sixNodeUpperRootIncrementRegularizedBound lam energyMin := by
    simpa [sixNodeUpperRootIncrementRegularizedBound] using
      abs_sixNodeUpperRootIncrementRegularizedCoefficient_le
        hord henergyMin henergy hsigma hrhoNext
  have hB : 0 ≤ sixNodeUpperRootIncrementRegularizedBound
      lam energyMin :=
    (sixNodeUpperRootIncrementRegularizedBound_pos hord henergyMin).le
  have hnormalNonneg : 0 ≤ normalBound :=
    (abs_nonneg (U.eval sigma)).trans hnormal
  have hwidth : 0 ≤ lam 4 - lam 3 :=
    (sub_pos.mpr hord.2.2.2.1).le
  have hlinear : |lam 3 + lam 4 - sigma - sigmaNext| ≤
      lam 4 - lam 3 := by
    rw [abs_le]
    constructor <;>
      linarith [hsigma.1, hsigma.2, hsigmaNext.1, hsigmaNext.2]
  have hbu :
      |sixNodeUpperRootIncrementRegularizedCoefficient
          lam next sigma rhoNext| * |U.eval sigma| ≤
        sixNodeUpperRootIncrementRegularizedBound lam energyMin *
          normalBound :=
    mul_le_mul hb hnormal (abs_nonneg _) hB
  have hbul :
      |sixNodeUpperRootIncrementRegularizedCoefficient
          lam next sigma rhoNext| * |U.eval sigma| *
          |lam 3 + lam 4 - sigma - sigmaNext| ≤
        sixNodeUpperRootIncrementRegularizedBound lam energyMin *
          normalBound * (lam 4 - lam 3) :=
    mul_le_mul hbu hlinear (abs_nonneg _)
      (mul_nonneg hB hnormalNonneg)
  unfold sixNodeUpperRootGapTransitionMultiplier
  calc
    |1 + sixNodeUpperRootIncrementRegularizedCoefficient
          lam next sigma rhoNext * U.eval sigma *
            (lam 3 + lam 4 - sigma - sigmaNext)| ≤
        |(1 : ℝ)| +
          |sixNodeUpperRootIncrementRegularizedCoefficient
            lam next sigma rhoNext * U.eval sigma *
              (lam 3 + lam 4 - sigma - sigmaNext)| := abs_add_le _ _
    _ = 1 +
        |sixNodeUpperRootIncrementRegularizedCoefficient
          lam next sigma rhoNext| * |U.eval sigma| *
            |lam 3 + lam 4 - sigma - sigmaNext| := by
          simp only [abs_one, abs_mul]
    _ ≤ 1 + sixNodeUpperRootIncrementRegularizedBound lam energyMin *
        normalBound * (lam 4 - lam 3) := add_le_add le_rfl hbul

/-- A two-phase root increment is exactly the *current* endpoint gap times
a two-normal combination.  Both effective lower coefficients are negative
and both effective upper coefficients are positive.  No ratio of endpoint
gaps and no endpoint-continuity assertion occurs. -/
theorem IsSixNodeTwoBlockFactorChain.signedRootIncrements_currentGap
    {lam : Fin 6 → ℝ}
    {phase0 phase1 phase2 phase3 : SixNodeFactorPhase lam}
    {U₀ U₁ U₂ : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hchain :
      IsSixNodeTwoBlockFactorChain phase0 phase1 phase2 phase3 U₀ U₁ U₂)
    {rho0 sigma0 rho1 sigma1 rho2 sigma2 : ℝ}
    (henergy1 : 0 < phase1.energy) (henergy2 : 0 < phase2.energy)
    (hroot0 : IsSixNodeInteriorRootPair
      lam phase0.secondKind rho0 sigma0)
    (hroot1 : IsSixNodeInteriorRootPair
      lam phase1.secondKind rho1 sigma1)
    (hroot2 : IsSixNodeInteriorRootPair
      lam phase2.secondKind rho2 sigma2) :
    let a0 := sixNodeLowerRootIncrementRegularizedCoefficient
      lam phase1 rho0 sigma1
    let a1 := sixNodeLowerRootIncrementRegularizedCoefficient
      lam phase2 rho1 sigma2
    let b0 := sixNodeUpperRootIncrementRegularizedCoefficient
      lam phase1 sigma0 rho1
    let b1 := sixNodeUpperRootIncrementRegularizedCoefficient
      lam phase2 sigma1 rho2
    let mRho := sixNodeLowerRootGapTransitionMultiplier
      lam phase1 rho0 rho1 sigma1 U₀
    let mSigma := sixNodeUpperRootGapTransitionMultiplier
      lam phase1 sigma0 sigma1 rho1 U₀
    a0 < 0 ∧ mRho * a1 < 0 ∧
      0 < b0 ∧ 0 < mSigma * b1 ∧
      rho2 - rho0 = sixNodeLowerRootGapWeight lam rho0 *
        (a0 * U₀.eval rho0 + (mRho * a1) * U₁.eval rho1) ∧
      sigma2 - sigma0 = sixNodeUpperRootGapWeight lam sigma0 *
        (b0 * U₀.eval sigma0 + (mSigma * b1) * U₁.eval sigma1) := by
  dsimp only
  have hinc0 := hchain.1.signedRootIncrements_gapFactorized
    hord henergy1 hroot0 hroot1
  have hinc1 := hchain.2.1.signedRootIncrements_gapFactorized
    hord henergy2 hroot1 hroot2
  have hgapRho := sixNodeLowerRootGapWeight_update_factor lam hinc0.2.2.1
  have hgapSigma := sixNodeUpperRootGapWeight_update_factor lam hinc0.2.2.2
  have hmRho : 0 < sixNodeLowerRootGapTransitionMultiplier
      lam phase1 rho0 rho1 sigma1 U₀ := by
    have hprod : 0 < sixNodeLowerRootGapWeight lam rho0 *
        sixNodeLowerRootGapTransitionMultiplier
          lam phase1 rho0 rho1 sigma1 U₀ := by
      rw [sixNodeLowerRootGapTransitionMultiplier, ← hgapRho]
      exact sixNodeLowerRootGapWeight_pos hroot1.2.1
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge
        (sixNodeLowerRootGapWeight_pos hroot0.2.1).le) h.1)
  have hmSigma : 0 < sixNodeUpperRootGapTransitionMultiplier
      lam phase1 sigma0 sigma1 rho1 U₀ := by
    have hprod : 0 < sixNodeUpperRootGapWeight lam sigma0 *
        sixNodeUpperRootGapTransitionMultiplier
          lam phase1 sigma0 sigma1 rho1 U₀ := by
      rw [sixNodeUpperRootGapTransitionMultiplier, ← hgapSigma]
      exact sixNodeUpperRootGapWeight_pos hroot1.2.2
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge
        (sixNodeUpperRootGapWeight_pos hroot0.2.2).le) h.1)
  refine ⟨hinc0.1, mul_neg_of_pos_of_neg hmRho hinc1.1,
    hinc0.2.1, mul_pos hmSigma hinc1.2.1, ?_, ?_⟩
  · calc
      rho2 - rho0 = (rho1 - rho0) + (rho2 - rho1) := by ring
      _ = sixNodeLowerRootGapWeight lam rho0 *
            sixNodeLowerRootIncrementRegularizedCoefficient
              lam phase1 rho0 sigma1 * U₀.eval rho0 +
          sixNodeLowerRootGapWeight lam rho1 *
            sixNodeLowerRootIncrementRegularizedCoefficient
              lam phase2 rho1 sigma2 * U₁.eval rho1 := by
            rw [hinc0.2.2.1, hinc1.2.2.1]
      _ = sixNodeLowerRootGapWeight lam rho0 *
          (sixNodeLowerRootIncrementRegularizedCoefficient
                lam phase1 rho0 sigma1 * U₀.eval rho0 +
            (sixNodeLowerRootGapTransitionMultiplier
                lam phase1 rho0 rho1 sigma1 U₀ *
              sixNodeLowerRootIncrementRegularizedCoefficient
                lam phase2 rho1 sigma2) * U₁.eval rho1) := by
            rw [hgapRho]
            unfold sixNodeLowerRootGapTransitionMultiplier
            ring
  · calc
      sigma2 - sigma0 = (sigma1 - sigma0) + (sigma2 - sigma1) := by ring
      _ = sixNodeUpperRootGapWeight lam sigma0 *
            sixNodeUpperRootIncrementRegularizedCoefficient
              lam phase1 sigma0 rho1 * U₀.eval sigma0 +
          sixNodeUpperRootGapWeight lam sigma1 *
            sixNodeUpperRootIncrementRegularizedCoefficient
              lam phase2 sigma1 rho2 * U₁.eval sigma1 := by
            rw [hinc0.2.2.2, hinc1.2.2.2]
      _ = sixNodeUpperRootGapWeight lam sigma0 *
          (sixNodeUpperRootIncrementRegularizedCoefficient
                lam phase1 sigma0 rho1 * U₀.eval sigma0 +
            (sixNodeUpperRootGapTransitionMultiplier
                lam phase1 sigma0 sigma1 rho1 U₀ *
              sixNodeUpperRootIncrementRegularizedCoefficient
                lam phase2 sigma1 rho2) * U₁.eval sigma1) := by
            rw [hgapSigma]
            unfold sixNodeUpperRootGapTransitionMultiplier
            ring

end

end ProofProject
