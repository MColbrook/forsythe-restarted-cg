module

public import ProofProject.SixNodeOrbitNormalSequences
public import ProofProject.SixNodeMovingRootIncrementTaylor
public import ProofProject.SixNodeMovingSheetNormalForm

@[expose] public section


/-!
# Moving-base root increments on the actual six-node orbit

This module matches the shifted orbit-normal sequences with the local
moving-root chart. It identifies the exact diagonal coefficient and
packages the pointwise quadratic Taylor estimate which is available.
The uniform boundary-divided normal form of root increment estimates is
isolated rather than inferred from a nonuniform pointwise estimate.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators

/-- The lower principal coefficient `A_rho` in the root increment estimates, written on the
strict root rectangle. -/
def sixNodeLowerRootPrincipalCoefficient
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  (2 * (sixNodeNodalPolynomial lam).eval rho) /
    (threeStepWeightEnergy lam w * (rho - sigma) *
      sixNodeLowerRootGapWeight lam rho)

/-- The upper principal coefficient `A_sigma` in the root increment estimates. -/
def sixNodeUpperRootPrincipalCoefficient
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  (2 * (sixNodeNodalPolynomial lam).eval sigma) /
    (threeStepWeightEnergy lam w * (sigma - rho) *
      sixNodeUpperRootGapWeight lam sigma)

/-- The endpoint-regular extension of `D(rho) / d_rho`. Writing this
quotient as a polynomial, instead of a division, is the algebraic reduction
behind the endpoint estimate. -/
def sixNodeLowerNodalGapQuotient
    (lam : Fin 6 → ℝ) (rho : ℝ) : ℝ :=
  -((rho - lam 0) * (rho - lam 3) *
    (rho - lam 4) * (rho - lam 5))

/-- The endpoint-regular extension of `D(sigma) / d_sigma`. -/
def sixNodeUpperNodalGapQuotient
    (lam : Fin 6 → ℝ) (sigma : ℝ) : ℝ :=
  -((sigma - lam 0) * (sigma - lam 1) *
    (sigma - lam 2) * (sigma - lam 5))

/-- Exact cancellation of the lower endpoint gap, valid also at the two
endpoints where division itself would be unavailable. -/
theorem sixNodeNodalPolynomial_eval_eq_lowerGap_mul_quotient
    (lam : Fin 6 → ℝ) (rho : ℝ) :
    (sixNodeNodalPolynomial lam).eval rho =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerNodalGapQuotient lam rho := by
  rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
  simp [Fin.prod_univ_succ, sixNodeLowerRootGapWeight,
    sixNodeLowerNodalGapQuotient]
  ring

/-- Exact upper-gap cancellation, likewise valid on the closed interval. -/
theorem sixNodeNodalPolynomial_eval_eq_upperGap_mul_quotient
    (lam : Fin 6 → ℝ) (sigma : ℝ) :
    (sixNodeNodalPolynomial lam).eval sigma =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperNodalGapQuotient lam sigma := by
  rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
  simp [Fin.prod_univ_succ, sixNodeUpperRootGapWeight,
    sixNodeUpperNodalGapQuotient]
  ring

/-- The lower regularized nodal quotient is strictly positive on the whole
closed root interval, including both support-loss endpoints. -/
theorem sixNodeLowerNodalGapQuotient_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho : ℝ} (hrho : rho ∈ Icc (lam 1) (lam 2)) :
    0 < sixNodeLowerNodalGapQuotient lam rho := by
  rcases hord with ⟨h01, _h12, h23, h34, h45⟩
  have h0 : 0 < rho - lam 0 :=
    sub_pos.mpr (h01.trans_le hrho.1)
  have h3 : 0 < lam 3 - rho :=
    sub_pos.mpr (hrho.2.trans_lt h23)
  have h4 : 0 < lam 4 - rho :=
    sub_pos.mpr (hrho.2.trans_lt (h23.trans h34))
  have h5 : 0 < lam 5 - rho :=
    sub_pos.mpr (hrho.2.trans_lt (h23.trans (h34.trans h45)))
  rw [show sixNodeLowerNodalGapQuotient lam rho =
      (rho - lam 0) * (lam 3 - rho) *
        (lam 4 - rho) * (lam 5 - rho) by
    unfold sixNodeLowerNodalGapQuotient
    ring]
  positivity

/-- The upper regularized quotient is strictly positive on its closed root
interval. -/
theorem sixNodeUpperNodalGapQuotient_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {sigma : ℝ} (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeUpperNodalGapQuotient lam sigma := by
  rcases hord with ⟨h01, h12, h23, _h34, h45⟩
  have h0 : 0 < sigma - lam 0 :=
    sub_pos.mpr ((h01.trans (h12.trans h23)).trans_le hsigma.1)
  have h1 : 0 < sigma - lam 1 :=
    sub_pos.mpr ((h12.trans h23).trans_le hsigma.1)
  have h2 : 0 < sigma - lam 2 :=
    sub_pos.mpr (h23.trans_le hsigma.1)
  have h5 : 0 < lam 5 - sigma :=
    sub_pos.mpr (hsigma.2.trans_lt h45)
  rw [show sixNodeUpperNodalGapQuotient lam sigma =
      (sigma - lam 0) * (sigma - lam 1) *
        (sigma - lam 2) * (lam 5 - sigma) by
    unfold sixNodeUpperNodalGapQuotient
    ring]
  positivity

/-- Interior root increment estimates after cancelling the endpoint gap. This spelling has a
well-defined coefficient expression all the way to the closed root face. -/
theorem sixNodeLowerRootPrincipalCoefficient_eq_regularized
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma)
    (hd : sixNodeLowerRootGapWeight lam rho ≠ 0) :
    sixNodeLowerRootPrincipalCoefficient lam w rho sigma =
      (2 * sixNodeLowerNodalGapQuotient lam rho) /
        (threeStepWeightEnergy lam w * (rho - sigma)) := by
  unfold sixNodeLowerRootPrincipalCoefficient
  rw [sixNodeNodalPolynomial_eval_eq_lowerGap_mul_quotient]
  field_simp

/-- Upper root increment estimates in its endpoint-regularized spelling. -/
theorem sixNodeUpperRootPrincipalCoefficient_eq_regularized
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma)
    (hd : sixNodeUpperRootGapWeight lam sigma ≠ 0) :
    sixNodeUpperRootPrincipalCoefficient lam w rho sigma =
      (2 * sixNodeUpperNodalGapQuotient lam sigma) /
        (threeStepWeightEnergy lam w * (sigma - rho)) := by
  unfold sixNodeUpperRootPrincipalCoefficient
  rw [sixNodeNodalPolynomial_eval_eq_upperGap_mul_quotient]
  field_simp

theorem sixNodeLowerRootGapWeight_pos
    {lam : Fin 6 → ℝ} {rho : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2)) :
    0 < sixNodeLowerRootGapWeight lam rho := by
  exact mul_pos (sub_pos.mpr hrho.1) (sub_pos.mpr hrho.2)

theorem sixNodeUpperRootGapWeight_pos
    {lam : Fin 6 → ℝ} {sigma : ℝ}
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeUpperRootGapWeight lam sigma := by
  exact mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2)

/-- Exact sign of the lower coefficient. -/
theorem sixNodeLowerRootPrincipalCoefficient_neg
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hw : ∀ i, 0 < w i) {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    sixNodeLowerRootPrincipalCoefficient lam w rho sigma < 0 := by
  have hH : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have hD : 0 < (sixNodeNodalPolynomial lam).eval rho :=
    sixNodeNodalPolynomial_pos_on_one_two hord hrho
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hd : 0 < sixNodeLowerRootGapWeight lam rho :=
    sixNodeLowerRootGapWeight_pos hrho
  exact div_neg_of_pos_of_neg (mul_pos (by norm_num) hD)
    (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hH (sub_neg.mpr hrs)) hd)

/-- Exact sign of the upper coefficient. -/
theorem sixNodeUpperRootPrincipalCoefficient_pos
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hw : ∀ i, 0 < w i) {rho sigma : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeUpperRootPrincipalCoefficient lam w rho sigma := by
  have hH : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have hD : 0 < (sixNodeNodalPolynomial lam).eval sigma :=
    sixNodeNodalPolynomial_pos_on_three_four hord hsigma
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hd : 0 < sixNodeUpperRootGapWeight lam sigma :=
    sixNodeUpperRootGapWeight_pos hsigma
  exact div_pos (mul_pos (by norm_num) hD)
    (mul_pos (mul_pos hH (sub_pos.mpr hrs)) hd)

/-- Multiplying `A_rho` by its endpoint gap gives exactly the diagonal
first derivative computed by the local return map. -/
theorem sixNodeLowerRootGap_mul_principalCoefficient
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma)
    (hd : sixNodeLowerRootGapWeight lam rho ≠ 0) :
    sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerRootPrincipalCoefficient lam w rho sigma =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho) /
        (sigma - rho) := by
  unfold sixNodeLowerRootPrincipalCoefficient
  field_simp
  ring

/-- Upper analogue of the preceding identity. -/
theorem sixNodeUpperRootGap_mul_principalCoefficient
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma)
    (hd : sixNodeUpperRootGapWeight lam sigma ≠ 0) :
    sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperRootPrincipalCoefficient lam w rho sigma =
      ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma) /
        (rho - sigma) := by
  unfold sixNodeUpperRootPrincipalCoefficient
  field_simp
  ring

/-- The local returned-lower-root derivative in the exact form. -/
theorem sixNodeActualReturnedLowerRoot_fderiv_apply_eq_gap_principal
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (e : Fin 2 → ℝ) :
    fderiv ℝ
        (sixNodeActualReturnedLowerRoot
          hord.injective hw hsum hfixed hcoprime rho sigma) 0 e =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerRootPrincipalCoefficient lam w rho sigma * e 0 := by
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hH := (sixNode_threeStepWeightEnergy_pos_of_positive
    hord.injective hw).ne'
  have hd := (sixNodeLowerRootGapWeight_pos hrho).ne'
  calc
    fderiv ℝ
        (sixNodeActualReturnedLowerRoot
          hord.injective hw hsum hfixed hcoprime rho sigma) 0 e =
        (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
            (sixNodeNodalPolynomial lam).eval rho * e 0) /
          (sigma - rho)) :=
      sixNodeActualReturnedLowerRoot_fderiv_apply_exact
        hord.injective hw hsum hfixed hcoprime hK hrs e
    _ = sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerRootPrincipalCoefficient lam w rho sigma * e 0 := by
      rw [sixNodeLowerRootGap_mul_principalCoefficient hH hrs.ne hd]
      ring

/-- The local returned-upper-root derivative in the exact form. -/
theorem sixNodeActualReturnedUpperRoot_fderiv_apply_eq_gap_principal
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (e : Fin 2 → ℝ) :
    fderiv ℝ
        (sixNodeActualReturnedUpperRoot
          hord.injective hw hsum hfixed hcoprime rho sigma) 0 e =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperRootPrincipalCoefficient lam w rho sigma * e 1 := by
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hH := (sixNode_threeStepWeightEnergy_pos_of_positive
    hord.injective hw).ne'
  have hd := (sixNodeUpperRootGapWeight_pos hsigma).ne'
  calc
    fderiv ℝ
        (sixNodeActualReturnedUpperRoot
          hord.injective hw hsum hfixed hcoprime rho sigma) 0 e =
        (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
            (sixNodeNodalPolynomial lam).eval sigma * e 1) /
          (rho - sigma)) :=
      sixNodeActualReturnedUpperRoot_fderiv_apply_exact
        hord.injective hw hsum hfixed hcoprime hK hrs e
    _ = sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperRootPrincipalCoefficient lam w rho sigma * e 1 := by
      rw [sixNodeUpperRootGap_mul_principalCoefficient hH hrs.ne hd]
      ring

/-- Primitive moving-base chart data for an actual shifted orbit.  The
`reconstruct` field is the exact local-chart overlap assertion: the actual
phase-zero weight is represented by the root values of its incoming affine
normal over a nearby fixed-sheet base. -/
structure SixNodeOrbitMovingBaseChartData
    (lam : Fin 6 → ℝ) (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma) where
  baseWeight : ℕ → Fin 6 → ℝ
  base_positive : ∀ n i, 0 < baseWeight n i
  base_sum : ∀ n, ∑ i : Fin 6, baseWeight n i = 1
  base_fixed : ∀ n,
    sixNodeCanonicalCubic lam (baseWeight n) *
          sixNodeCanonicalCubic lam
            (threeStepWeightMap lam (baseWeight n)) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam (baseWeight n))
  base_coprime : ∀ n,
    IsCoprime (sixNodeCanonicalCubic lam (baseWeight n))
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam (baseWeight n)))
  base_quadratic : ∀ n,
    sixNodeExplicitRecoveredQuadratic lam (baseWeight n) =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n))
  reconstruct : ∀ n,
    sixNodeActualCoordinateWeight hord.injective
        (base_positive n) (base_sum n) (base_fixed n) (base_coprime n)
        (sixNodeRootValueNormalFibre lam (baseWeight n) (rho n) (sigma n)
          ![data.lowerIncomingNormal n, data.upperIncomingNormal n]) =
      spectralWeight (y (2 * (shift + n)))

namespace SixNodeOrbitMovingBaseChartData

/-- The chart-defined returned lower root is the next labelled orbit root. -/
theorem returnedLowerRoot_eq_next
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (n : ℕ) :
    sixNodeActualReturnedLowerRoot hord.injective
        (chart.base_positive n) (chart.base_sum n)
        (chart.base_fixed n) (chart.base_coprime n)
        (rho n) (sigma n)
        ![data.lowerIncomingNormal n, data.upperIncomingNormal n] =
      rho (n + 1) := by
  have hreturn :
      threeStepWeightReturn lam
          (spectralWeight (y (2 * (shift + n)))) =
        spectralWeight (y (2 * (shift + (n + 1)))) := by
    have h := (threeStepOrbit_weight_return hblock (2 * (shift + n))).symm
    simpa [Nat.mul_add, Nat.add_assoc] using h
  have hKreturn :
      sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (spectralWeight (y (2 * (shift + n))))) =
        (Polynomial.X - Polynomial.C (rho (n + 1))) *
          (Polynomial.X - Polynomial.C (sigma (n + 1))) := by
    rw [hreturn]
    exact data.explicitRecoveredQuadratic_factorization hord (n + 1)
  unfold sixNodeActualReturnedLowerRoot
  unfold sixNodeActualReturnedQuadraticCoefficients
  unfold sixNodeActualFactorCoordinateReturn
  rw [chart.reconstruct n]
  apply sixNodeLowerRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam
          (spectralWeight (y (2 * (shift + n)))))).coeff 0 = _
    rw [hKreturn]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam
          (spectralWeight (y (2 * (shift + n)))))).coeff 1 = _
    rw [hKreturn]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  · exact (data.root0 (n + 1)).2.1.2.trans
      (hord.2.2.1.trans (data.root0 (n + 1)).2.2.1)

/-- The analogous identification for the returned upper root. -/
theorem returnedUpperRoot_eq_next
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (n : ℕ) :
    sixNodeActualReturnedUpperRoot hord.injective
        (chart.base_positive n) (chart.base_sum n)
        (chart.base_fixed n) (chart.base_coprime n)
        (rho n) (sigma n)
        ![data.lowerIncomingNormal n, data.upperIncomingNormal n] =
      sigma (n + 1) := by
  have hreturn :
      threeStepWeightReturn lam
          (spectralWeight (y (2 * (shift + n)))) =
        spectralWeight (y (2 * (shift + (n + 1)))) := by
    have h := (threeStepOrbit_weight_return hblock (2 * (shift + n))).symm
    simpa [Nat.mul_add, Nat.add_assoc] using h
  have hKreturn :
      sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam
            (spectralWeight (y (2 * (shift + n))))) =
        (Polynomial.X - Polynomial.C (rho (n + 1))) *
          (Polynomial.X - Polynomial.C (sigma (n + 1))) := by
    rw [hreturn]
    exact data.explicitRecoveredQuadratic_factorization hord (n + 1)
  unfold sixNodeActualReturnedUpperRoot
  unfold sixNodeActualReturnedQuadraticCoefficients
  unfold sixNodeActualFactorCoordinateReturn
  rw [chart.reconstruct n]
  apply sixNodeUpperRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam
          (spectralWeight (y (2 * (shift + n)))))).coeff 0 = _
    rw [hKreturn]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam
          (spectralWeight (y (2 * (shift + n)))))).coeff 1 = _
    rw [hKreturn]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  · exact (data.root0 (n + 1)).2.1.2.trans
      (hord.2.2.1.trans (data.root0 (n + 1)).2.2.1)

/-- Taylor expansion of the moving roots for one step of the parity subsequence.
The constants and radii depend on the base point on the fixed sheet. -/
theorem exists_pointwise_rootIncrement_quadratic_remainders
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (n : ℕ) :
    ∃ C_rho r_rho C_sigma r_sigma : ℝ,
      0 < C_rho ∧ 0 < r_rho ∧ 0 < C_sigma ∧ 0 < r_sigma ∧
      (‖(![data.lowerIncomingNormal n, data.upperIncomingNormal n] :
            Fin 2 → ℝ)‖ < r_rho →
        |rho (n + 1) - rho n -
            sixNodeLowerRootGapWeight lam (rho n) *
              sixNodeLowerRootPrincipalCoefficient
                lam (chart.baseWeight n) (rho n) (sigma n) *
              data.lowerIncomingNormal n| ≤
          C_rho *
            ‖(![data.lowerIncomingNormal n, data.upperIncomingNormal n] :
              Fin 2 → ℝ)‖ ^ 2) ∧
      (‖(![data.lowerIncomingNormal n, data.upperIncomingNormal n] :
            Fin 2 → ℝ)‖ < r_sigma →
        |sigma (n + 1) - sigma n -
            sixNodeUpperRootGapWeight lam (sigma n) *
              sixNodeUpperRootPrincipalCoefficient
                lam (chart.baseWeight n) (rho n) (sigma n) *
              data.upperIncomingNormal n| ≤
          C_sigma *
            ‖(![data.lowerIncomingNormal n, data.upperIncomingNormal n] :
              Fin 2 → ℝ)‖ ^ 2) := by
  have hrho := (data.root0 n).2.1
  have hsigma := (data.root0 n).2.2
  have hrs : rho n < sigma n :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  obtain ⟨C_rho, r_rho, hC_rho, hr_rho, hlower⟩ :=
    exists_sixNodeActualReturnedLowerRoot_quadratic_remainder
      hord.injective (chart.base_positive n) (chart.base_sum n)
      (chart.base_fixed n) (chart.base_coprime n)
      (chart.base_quadratic n) hrs
  obtain ⟨C_sigma, r_sigma, hC_sigma, hr_sigma, hupper⟩ :=
    exists_sixNodeActualReturnedUpperRoot_quadratic_remainder
      hord.injective (chart.base_positive n) (chart.base_sum n)
      (chart.base_fixed n) (chart.base_coprime n)
      (chart.base_quadratic n) hrs
  let z : Fin 2 → ℝ :=
    ![data.lowerIncomingNormal n, data.upperIncomingNormal n]
  have hH := (sixNode_threeStepWeightEnergy_pos_of_positive
    hord.injective (chart.base_positive n)).ne'
  have hlinLower :
      (((-(2 : ℝ) / threeStepWeightEnergy lam (chart.baseWeight n)) *
          (sixNodeNodalPolynomial lam).eval (rho n) * z 0) /
        (sigma n - rho n)) =
      sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeLowerRootPrincipalCoefficient
          lam (chart.baseWeight n) (rho n) (sigma n) * z 0 := by
    rw [sixNodeLowerRootGap_mul_principalCoefficient hH hrs.ne
      (sixNodeLowerRootGapWeight_pos hrho).ne']
    ring
  have hlinUpper :
      (((-(2 : ℝ) / threeStepWeightEnergy lam (chart.baseWeight n)) *
          (sixNodeNodalPolynomial lam).eval (sigma n) * z 1) /
        (rho n - sigma n)) =
      sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeUpperRootPrincipalCoefficient
          lam (chart.baseWeight n) (rho n) (sigma n) * z 1 := by
    rw [sixNodeUpperRootGap_mul_principalCoefficient hH hrs.ne
      (sixNodeUpperRootGapWeight_pos hsigma).ne']
    ring
  refine ⟨C_rho, r_rho, C_sigma, r_sigma,
    hC_rho, hr_rho, hC_sigma, hr_sigma, ?_, ?_⟩
  · intro hz
    have h := hlower z (by simpa [z] using hz)
    rw [chart.returnedLowerRoot_eq_next hord hblock data n,
      hlinLower] at h
    simpa [z] using h
  · intro hz
    have h := hupper z (by simpa [z] using hz)
    rw [chart.returnedUpperRoot_eq_next hord hblock data n,
      hlinUpper] at h
    simpa [z] using h

/-- The precise uniform moving-base conclusion still required from the
boundary-compatible analytic charts. It is exactly.

The coefficients `coefficientRho` and `coefficientSigma` are the actual
off-fixed analytic coefficients in the root increment estimates. They are *not* identified
with the formulas away from the fixed set: the preceding derivative
lemmas identify only their fixed-set restrictions. The positive constants
`lowerRate` and `upperRate`, and the common bound on the two cross
coefficients, record the uniform conclusions of the root increment estimates. -/
structure UniformCombinedRootNormalForm
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data) where
  coefficientRho : ℕ → ℝ
  coefficientSigma : ℕ → ℝ
  crossCoeffRho : ℕ → ℝ
  crossCoeffSigma : ℕ → ℝ
  lowerRate : ℝ
  upperRate : ℝ
  bound : ℝ
  lowerRate_pos : 0 < lowerRate
  upperRate_pos : 0 < upperRate
  bound_nonneg : 0 ≤ bound
  coefficientRho_le : ∀ n, coefficientRho n ≤ -lowerRate
  coefficientSigma_ge : ∀ n, upperRate ≤ coefficientSigma n
  crossCoeff_sum_bound : ∀ n,
    |crossCoeffRho n| + |crossCoeffSigma n| ≤ bound
  lower_combined : ∀ n, data.lowerCombinedNormalContribution n =
    sixNodeLowerRootGapWeight lam (rho n) *
          coefficientRho n *
          data.lowerIncomingNormal n +
      sixNodeLowerRootGapWeight lam (rho n) *
          sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * crossCoeffRho n
  upper_combined : ∀ n, data.upperCombinedNormalContribution n =
    sixNodeUpperRootGapWeight lam (sigma n) *
          coefficientSigma n *
          data.upperIncomingNormal n +
      sixNodeUpperRootGapWeight lam (sigma n) *
          sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * crossCoeffSigma n

/-- Once the exact uniform package exists, the already
formalized chord budget proves convergence criterion and hence convergence. In particular,
this theorem derives all combined-normal-form hypotheses without any
phasewise summability assumption. -/
theorem roots_tendsto_of_uniformCombinedRootNormalForm_and_chordCoercive
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (normalForm : UniformCombinedRootNormalForm hord data chart)
    {multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma :
      ℕ → ℝ}
    {c : ℝ}
    (hc : 0 < c)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n)
    (hcoercive : ∀ n,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
        (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
          threeStepSameParityChordSq
            (fun k ↦ y (2 * shift + k)) (2 * n)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  apply data.roots_tendsto_of_positive_rootNormalForm_and_chordCoercive
      hblock
      (multiplierRho := multiplierRho)
      (multiplierSigma := multiplierSigma)
      (forcingCoeffRho := forcingCoeffRho)
      (forcingCoeffSigma := forcingCoeffSigma)
      (coefficientRho := normalForm.coefficientRho)
      (coefficientSigma := normalForm.coefficientSigma)
      (crossCoeffRho := normalForm.crossCoeffRho)
      (crossCoeffSigma := normalForm.crossCoeffSigma)
      (c := c)
      (C := max
        ((lam 2 - lam 1) ^ 2 * normalForm.bound)
        ((lam 4 - lam 3) ^ 2 * normalForm.bound))
  · exact hc
  · exact (mul_nonneg (sq_nonneg _) normalForm.bound_nonneg).trans
      (le_max_left _ _)
  · exact hMultiplierRho
  · exact hMultiplierSigma
  · exact hForcingCoeffRho
  · exact hForcingCoeffSigma
  · exact hrecRho
  · exact hrecSigma
  · intro n
    exact (normalForm.coefficientRho_le n).trans
      (neg_nonpos.mpr normalForm.lowerRate_pos.le)
  · intro n
    exact normalForm.upperRate_pos.le.trans
      (normalForm.coefficientSigma_ge n)
  · intro n
    have hrho := (data.root0 n).2.1
    have hleft : 0 ≤ rho n - lam 1 := (sub_pos.mpr hrho.1).le
    have hright : 0 ≤ lam 2 - rho n := (sub_pos.mpr hrho.2).le
    have hwidth : 0 ≤ lam 2 - lam 1 :=
      (sub_pos.mpr (hrho.1.trans hrho.2)).le
    have hgap : sixNodeLowerRootGapWeight lam (rho n) ≤
        (lam 2 - lam 1) ^ 2 := by
      unfold sixNodeLowerRootGapWeight
      calc
        (rho n - lam 1) * (lam 2 - rho n) ≤
            (lam 2 - lam 1) * (lam 2 - lam 1) := by
          exact mul_le_mul
            (sub_le_sub_right hrho.2.le (lam 1))
            (sub_le_sub_left hrho.1.le (lam 2))
            hright hwidth
        _ = (lam 2 - lam 1) ^ 2 := by ring
    have hB : |normalForm.crossCoeffRho n| ≤ normalForm.bound :=
      (le_add_of_nonneg_right
        (abs_nonneg (normalForm.crossCoeffSigma n))).trans
          (normalForm.crossCoeff_sum_bound n)
    rw [abs_mul, abs_of_nonneg
      (sixNodeLowerRootGapWeight_nonneg ⟨hrho.1.le, hrho.2.le⟩)]
    exact (mul_le_mul hgap hB (abs_nonneg _) (sq_nonneg _)).trans
      (le_max_left _ _)
  · intro n
    have hsigma := (data.root0 n).2.2
    have hleft : 0 ≤ sigma n - lam 3 := (sub_pos.mpr hsigma.1).le
    have hright : 0 ≤ lam 4 - sigma n := (sub_pos.mpr hsigma.2).le
    have hwidth : 0 ≤ lam 4 - lam 3 :=
      (sub_pos.mpr (hsigma.1.trans hsigma.2)).le
    have hgap : sixNodeUpperRootGapWeight lam (sigma n) ≤
        (lam 4 - lam 3) ^ 2 := by
      unfold sixNodeUpperRootGapWeight
      calc
        (sigma n - lam 3) * (lam 4 - sigma n) ≤
            (lam 4 - lam 3) * (lam 4 - lam 3) := by
          exact mul_le_mul
            (sub_le_sub_right hsigma.2.le (lam 3))
            (sub_le_sub_left hsigma.1.le (lam 4))
            hright hwidth
        _ = (lam 4 - lam 3) ^ 2 := by ring
    have hB : |normalForm.crossCoeffSigma n| ≤ normalForm.bound :=
      (le_add_of_nonneg_left
        (abs_nonneg (normalForm.crossCoeffRho n))).trans
          (normalForm.crossCoeff_sum_bound n)
    rw [abs_mul, abs_of_nonneg
      (sixNodeUpperRootGapWeight_nonneg ⟨hsigma.1.le, hsigma.2.le⟩)]
    exact (mul_le_mul hgap hB (abs_nonneg _) (sq_nonneg _)).trans
      (le_max_right _ _)
  · exact normalForm.lower_combined
  · exact normalForm.upper_combined
  · exact hcoercive

end SixNodeOrbitMovingBaseChartData

end

end ProofProject
