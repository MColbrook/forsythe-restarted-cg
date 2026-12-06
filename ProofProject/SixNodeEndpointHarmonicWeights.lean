module

public import ProofProject.SixNodeOneFaceRootIncrement
public import ProofProject.SixNodeExactChordEndpointAlgebra

@[expose] public section


/-!
# Endpoint harmonic weights for the six-node chord

At either labelled root interval, the two endpoint weights have a common
root-gap factor.  This module combines the exact recovery identities with
the sharp two-point variance inequality.  If compactness supplies positive
lower bounds for the two recovery units, their harmonic coefficient has the
sharp corresponding lower bound; no upper bound for either unit is needed.
-/

namespace ProofProject

noncomputable section

open Set

/-! ## Scalar harmonic-coefficient algebra -/

/-- Pulling a common positive gap out of two weights pulls exactly one copy
of that gap out of their harmonic coefficient. -/
theorem commonGap_harmonicWeightCoefficient
    {d u v : ℝ} (hd : d ≠ 0) (huv : u + v ≠ 0) :
    (d * u) * (d * v) / (d * u + d * v) =
      d * (u * v / (u + v)) := by
  rw [show d * u + d * v = d * (u + v) by ring]
  field_simp [hd, huv]

/-- The harmonic coefficient is monotone in each positive argument.  With
only the two displayed lower bounds, the constant on the left is optimal. -/
theorem harmonicWeightCoefficient_mono_of_pos
    {uMin vMin u v : ℝ}
    (huMin : 0 < uMin) (hvMin : 0 < vMin)
    (hu : uMin ≤ u) (hv : vMin ≤ v) :
    uMin * vMin / (uMin + vMin) ≤ u * v / (u + v) := by
  have hupos : 0 < u := huMin.trans_le hu
  have hvpos : 0 < v := hvMin.trans_le hv
  apply (div_le_div_iff₀ (add_pos huMin hvMin) (add_pos hupos hvpos)).2
  have hfirst : 0 ≤ uMin * u * (v - vMin) :=
    mul_nonneg (mul_nonneg huMin.le hupos.le) (sub_nonneg.mpr hv)
  have hsecond : 0 ≤ vMin * v * (u - uMin) :=
    mul_nonneg (mul_nonneg hvMin.le hvpos.le) (sub_nonneg.mpr hu)
  have hdiff :
      0 ≤ u * v * (uMin + vMin) -
        uMin * vMin * (u + v) := by
    rw [show u * v * (uMin + vMin) -
        uMin * vMin * (u + v) =
      uMin * u * (v - vMin) +
        vMin * v * (u - uMin) by ring]
    exact add_nonneg hfirst hsecond
  exact sub_nonneg.mp hdiff

/-- Sharp common-gap lower bound.  Separate unit lower bounds are retained,
since compactness may naturally produce different constants at the two
ends. -/
theorem commonGap_harmonicWeightCoefficient_lowerBound
    {d uMin vMin u v : ℝ}
    (hd : 0 < d)
    (huMin : 0 < uMin) (hvMin : 0 < vMin)
    (hu : uMin ≤ u) (hv : vMin ≤ v) :
    (uMin * vMin / (uMin + vMin)) * d ≤
      (d * u) * (d * v) / (d * u + d * v) := by
  have hupos : 0 < u := huMin.trans_le hu
  have hvpos : 0 < v := hvMin.trans_le hv
  rw [commonGap_harmonicWeightCoefficient hd.ne'
    (add_pos hupos hvpos).ne']
  have hmono := harmonicWeightCoefficient_mono_of_pos
    huMin hvMin hu hv
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hmono hd.le

/-- If both recovery units have the same lower bound `unitMin`, the sharp
coefficient simplifies to `unitMin / 2`. -/
theorem commonGap_harmonicWeightCoefficient_lowerBound_of_commonUnit
    {d unitMin u v : ℝ}
    (hd : 0 < d) (hunitMin : 0 < unitMin)
    (hu : unitMin ≤ u) (hv : unitMin ≤ v) :
    unitMin / 2 * d ≤
      (d * u) * (d * v) / (d * u + d * v) := by
  have h := commonGap_harmonicWeightCoefficient_lowerBound
    hd hunitMin hunitMin hu hv
  have heq : unitMin * unitMin / (unitMin + unitMin) =
      unitMin / 2 := by
    field_simp [hunitMin.ne']
    norm_num
  rw [heq] at h
  exact h

/-! ## Upper-root endpoint recovery units -/

/-- Recovery unit at the left endpoint of the upper root interval. -/
def sixNodeUpperLeftEndpointRecoveryUnit
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    (rho sigma : ℝ) : ℝ :=
  phase.energy * sixNodeNodalWeight lam 3 * (rho - lam 3) /
    (phase.cubic.eval (lam 3) * (lam 4 - sigma))

/-- Recovery unit at the right endpoint of the upper root interval. -/
def sixNodeUpperRightEndpointRecoveryUnit
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    (rho sigma : ℝ) : ℝ :=
  phase.energy * sixNodeNodalWeight lam 4 * (lam 4 - rho) /
    (phase.cubic.eval (lam 4) * (sigma - lam 3))

theorem SixNodeFactorPhase.weight_three_eq_upperGap_mul_leftEndpointUnit
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubic : phase.cubic.eval (lam 3) ≠ 0)
    (hsigmaRight : sigma ≠ lam 4) :
    phase.weight 3 =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma := by
  have hrec := phase.recovery 3
  rw [hfactor] at hrec
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hrec
  calc
    phase.weight 3 =
        phase.energy * sixNodeNodalWeight lam 3 *
          ((lam 3 - rho) * (lam 3 - sigma)) /
            phase.cubic.eval (lam 3) := (eq_div_iff hcubic).2 hrec
    _ = sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma := by
      unfold sixNodeUpperRootGapWeight
        sixNodeUpperLeftEndpointRecoveryUnit
      field_simp [hcubic, sub_ne_zero.mpr hsigmaRight.symm]
      ring

theorem SixNodeFactorPhase.weight_four_eq_upperGap_mul_rightEndpointUnit
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubic : phase.cubic.eval (lam 4) ≠ 0)
    (hsigmaLeft : sigma ≠ lam 3) :
    phase.weight 4 =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperRightEndpointRecoveryUnit phase rho sigma := by
  have hrec := phase.recovery 4
  rw [hfactor] at hrec
  simp only [Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hrec
  calc
    phase.weight 4 =
        phase.energy * sixNodeNodalWeight lam 4 *
          ((lam 4 - rho) * (lam 4 - sigma)) /
            phase.cubic.eval (lam 4) := (eq_div_iff hcubic).2 hrec
    _ = sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperRightEndpointRecoveryUnit phase rho sigma := by
      unfold sixNodeUpperRootGapWeight
        sixNodeUpperRightEndpointRecoveryUnit
      field_simp [hcubic, sub_ne_zero.mpr hsigmaLeft]

/-! ## Exact endpoint harmonic identities -/

theorem SixNodeFactorPhase.lowerEndpoint_harmonicWeight_eq
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubicOne : phase.cubic.eval (lam 1) ≠ 0)
    (hcubicTwo : phase.cubic.eval (lam 2) ≠ 0)
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hleft : 0 < sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma)
    (hright : 0 < sixNodeLowerRightEndpointRecoveryUnit phase rho sigma) :
    phase.weight 1 * phase.weight 2 /
        (phase.weight 1 + phase.weight 2) =
      sixNodeLowerRootGapWeight lam rho *
        (sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma *
          sixNodeLowerRightEndpointRecoveryUnit phase rho sigma /
          (sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma +
            sixNodeLowerRightEndpointRecoveryUnit phase rho sigma)) := by
  rw [phase.weight_one_eq_lowerGap_mul_leftEndpointUnit
      hfactor hcubicOne hrho.2.ne,
    phase.weight_two_eq_lowerGap_mul_rightEndpointUnit
      hfactor hcubicTwo hrho.1.ne']
  exact commonGap_harmonicWeightCoefficient
    (mul_pos (sub_pos.mpr hrho.1) (sub_pos.mpr hrho.2)).ne'
    (add_pos hleft hright).ne'

theorem SixNodeFactorPhase.upperEndpoint_harmonicWeight_eq
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubicThree : phase.cubic.eval (lam 3) ≠ 0)
    (hcubicFour : phase.cubic.eval (lam 4) ≠ 0)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hleft : 0 < sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma)
    (hright : 0 < sixNodeUpperRightEndpointRecoveryUnit phase rho sigma) :
    phase.weight 3 * phase.weight 4 /
        (phase.weight 3 + phase.weight 4) =
      sixNodeUpperRootGapWeight lam sigma *
        (sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma *
          sixNodeUpperRightEndpointRecoveryUnit phase rho sigma /
          (sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma +
            sixNodeUpperRightEndpointRecoveryUnit phase rho sigma)) := by
  rw [phase.weight_three_eq_upperGap_mul_leftEndpointUnit
      hfactor hcubicThree hsigma.2.ne,
    phase.weight_four_eq_upperGap_mul_rightEndpointUnit
      hfactor hcubicFour hsigma.1.ne']
  exact commonGap_harmonicWeightCoefficient
    (mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2)).ne'
    (add_pos hleft hright).ne'

/-! ## Compactness-ready endpoint lower bounds -/

/-- Strongest lower-root harmonic bound obtained from separate positive
lower bounds for the two recovery units. -/
theorem SixNodeFactorPhase.lowerEndpoint_harmonicWeight_lowerBound
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma unitOneMin unitTwoMin : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubicOne : phase.cubic.eval (lam 1) ≠ 0)
    (hcubicTwo : phase.cubic.eval (lam 2) ≠ 0)
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hunitOneMin : 0 < unitOneMin) (hunitTwoMin : 0 < unitTwoMin)
    (hunitOne : unitOneMin ≤
      sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma)
    (hunitTwo : unitTwoMin ≤
      sixNodeLowerRightEndpointRecoveryUnit phase rho sigma) :
    (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
        sixNodeLowerRootGapWeight lam rho ≤
      phase.weight 1 * phase.weight 2 /
        (phase.weight 1 + phase.weight 2) := by
  rw [phase.weight_one_eq_lowerGap_mul_leftEndpointUnit
      hfactor hcubicOne hrho.2.ne,
    phase.weight_two_eq_lowerGap_mul_rightEndpointUnit
      hfactor hcubicTwo hrho.1.ne']
  exact commonGap_harmonicWeightCoefficient_lowerBound
    (mul_pos (sub_pos.mpr hrho.1) (sub_pos.mpr hrho.2))
    hunitOneMin hunitTwoMin hunitOne hunitTwo

/-- Symmetric upper-root endpoint bound. -/
theorem SixNodeFactorPhase.upperEndpoint_harmonicWeight_lowerBound
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma unitThreeMin unitFourMin : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubicThree : phase.cubic.eval (lam 3) ≠ 0)
    (hcubicFour : phase.cubic.eval (lam 4) ≠ 0)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hunitThreeMin : 0 < unitThreeMin) (hunitFourMin : 0 < unitFourMin)
    (hunitThree : unitThreeMin ≤
      sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma)
    (hunitFour : unitFourMin ≤
      sixNodeUpperRightEndpointRecoveryUnit phase rho sigma) :
    (unitThreeMin * unitFourMin /
        (unitThreeMin + unitFourMin)) *
        sixNodeUpperRootGapWeight lam sigma ≤
      phase.weight 3 * phase.weight 4 /
        (phase.weight 3 + phase.weight 4) := by
  rw [phase.weight_three_eq_upperGap_mul_leftEndpointUnit
      hfactor hcubicThree hsigma.2.ne,
    phase.weight_four_eq_upperGap_mul_rightEndpointUnit
      hfactor hcubicFour hsigma.1.ne']
  exact commonGap_harmonicWeightCoefficient_lowerBound
    (mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2))
    hunitThreeMin hunitFourMin hunitThree hunitFour

/-! ## Direct chord consequences -/

/-- The endpoint pair in the exact weight chord controls the lower root gap
times the squared difference of the two endpoint multipliers. -/
theorem SixNodeFactorPhase.lowerEndpoint_weightedVariance_lowerBound
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma unitOneMin unitTwoMin c A B : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubicOne : phase.cubic.eval (lam 1) ≠ 0)
    (hcubicTwo : phase.cubic.eval (lam 2) ≠ 0)
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hunitOneMin : 0 < unitOneMin) (hunitTwoMin : 0 < unitTwoMin)
    (hunitOne : unitOneMin ≤
      sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma)
    (hunitTwo : unitTwoMin ≤
      sixNodeLowerRightEndpointRecoveryUnit phase rho sigma) :
    (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
          sixNodeLowerRootGapWeight lam rho * (A - B) ^ 2 ≤
      phase.weight 1 * (c - A) ^ 2 +
        phase.weight 2 * (c - B) ^ 2 := by
  have hharmonic := phase.lowerEndpoint_harmonicWeight_lowerBound
    hfactor hcubicOne hcubicTwo hrho
    hunitOneMin hunitTwoMin hunitOne hunitTwo
  have hleftPos : 0 < sixNodeLowerLeftEndpointRecoveryUnit
      phase rho sigma := hunitOneMin.trans_le hunitOne
  have hrightPos : 0 < sixNodeLowerRightEndpointRecoveryUnit
      phase rho sigma := hunitTwoMin.trans_le hunitTwo
  have hgap : 0 < sixNodeLowerRootGapWeight lam rho :=
    mul_pos (sub_pos.mpr hrho.1) (sub_pos.mpr hrho.2)
  have hweightOne : 0 < phase.weight 1 := by
    rw [phase.weight_one_eq_lowerGap_mul_leftEndpointUnit
      hfactor hcubicOne hrho.2.ne]
    positivity
  have hweightTwo : 0 < phase.weight 2 := by
    rw [phase.weight_two_eq_lowerGap_mul_rightEndpointUnit
      hfactor hcubicTwo hrho.1.ne']
    positivity
  calc
    (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
          sixNodeLowerRootGapWeight lam rho * (A - B) ^ 2 ≤
        (phase.weight 1 * phase.weight 2 /
          (phase.weight 1 + phase.weight 2)) * (A - B) ^ 2 :=
      mul_le_mul_of_nonneg_right hharmonic (sq_nonneg _)
    _ ≤ phase.weight 1 * (c - A) ^ 2 +
        phase.weight 2 * (c - B) ^ 2 :=
      weightedTwoPointVariance_lowerBound hweightOne hweightTwo

/-- Upper-root counterpart of the direct endpoint chord bound. -/
theorem SixNodeFactorPhase.upperEndpoint_weightedVariance_lowerBound
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma unitThreeMin unitFourMin c A B : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubicThree : phase.cubic.eval (lam 3) ≠ 0)
    (hcubicFour : phase.cubic.eval (lam 4) ≠ 0)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hunitThreeMin : 0 < unitThreeMin) (hunitFourMin : 0 < unitFourMin)
    (hunitThree : unitThreeMin ≤
      sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma)
    (hunitFour : unitFourMin ≤
      sixNodeUpperRightEndpointRecoveryUnit phase rho sigma) :
    (unitThreeMin * unitFourMin /
        (unitThreeMin + unitFourMin)) *
          sixNodeUpperRootGapWeight lam sigma * (A - B) ^ 2 ≤
      phase.weight 3 * (c - A) ^ 2 +
        phase.weight 4 * (c - B) ^ 2 := by
  have hharmonic := phase.upperEndpoint_harmonicWeight_lowerBound
    hfactor hcubicThree hcubicFour hsigma
    hunitThreeMin hunitFourMin hunitThree hunitFour
  have hleftPos : 0 < sixNodeUpperLeftEndpointRecoveryUnit
      phase rho sigma := hunitThreeMin.trans_le hunitThree
  have hrightPos : 0 < sixNodeUpperRightEndpointRecoveryUnit
      phase rho sigma := hunitFourMin.trans_le hunitFour
  have hgap : 0 < sixNodeUpperRootGapWeight lam sigma :=
    mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2)
  have hweightThree : 0 < phase.weight 3 := by
    rw [phase.weight_three_eq_upperGap_mul_leftEndpointUnit
      hfactor hcubicThree hsigma.2.ne]
    positivity
  have hweightFour : 0 < phase.weight 4 := by
    rw [phase.weight_four_eq_upperGap_mul_rightEndpointUnit
      hfactor hcubicFour hsigma.1.ne']
    positivity
  calc
    (unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)) *
          sixNodeUpperRootGapWeight lam sigma * (A - B) ^ 2 ≤
        (phase.weight 3 * phase.weight 4 /
          (phase.weight 3 + phase.weight 4)) * (A - B) ^ 2 :=
      mul_le_mul_of_nonneg_right hharmonic (sq_nonneg _)
    _ ≤ phase.weight 3 * (c - A) ^ 2 +
        phase.weight 4 * (c - B) ^ 2 :=
      weightedTwoPointVariance_lowerBound hweightThree hweightFour

end

end ProofProject
