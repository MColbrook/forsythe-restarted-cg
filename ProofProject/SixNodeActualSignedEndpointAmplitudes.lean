module

public import ProofProject.SixNodeEndpointHarmonicWeights
public import ProofProject.SixNodeSignedFaceCompactCoefficientBounds

@[expose] public section


/-!
# Signed endpoint amplitudes and analytic division data

The recovery equations construct the algebraic part of the signed endpoint
chart without any inverse-function theorem: the square of each omitted
amplitude is its endpoint weight, hence a positive unit times the appropriate
root-gap product.

A parameterized analytic chart through the zero-amplitude face requires
additional division data. The final structures specify the Hadamard/colon
division in coordinates `(x,y,zRho,zSigma)` needed for the root increment estimates.
Their existence is a separate hypothesis.
-/

namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 800000

/-- The four endpoint amplitudes attached to one actual recovered phase.
Their signs are free chart; this canonical realization chooses
the nonnegative square roots. -/
structure SixNodeActualSignedEndpointAmplitudes
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    (rho sigma : ℝ) where
  lowerLeft : ℝ
  lowerRight : ℝ
  upperLeft : ℝ
  upperRight : ℝ
  lowerLeft_nonneg : 0 ≤ lowerLeft
  lowerRight_nonneg : 0 ≤ lowerRight
  upperLeft_nonneg : 0 ≤ upperLeft
  upperRight_nonneg : 0 ≤ upperRight
  lowerLeft_sq : lowerLeft ^ 2 =
    sixNodeLowerRootGapWeight lam rho *
      sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma
  lowerRight_sq : lowerRight ^ 2 =
    sixNodeLowerRootGapWeight lam rho *
      sixNodeLowerRightEndpointRecoveryUnit phase rho sigma
  upperLeft_sq : upperLeft ^ 2 =
    sixNodeUpperRootGapWeight lam sigma *
      sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma
  upperRight_sq : upperRight ^ 2 =
    sixNodeUpperRootGapWeight lam sigma *
      sixNodeUpperRightEndpointRecoveryUnit phase rho sigma
  lowerLeft_unit_pos :
    0 < sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma
  lowerRight_unit_pos :
    0 < sixNodeLowerRightEndpointRecoveryUnit phase rho sigma
  upperLeft_unit_pos :
    0 < sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma
  upperRight_unit_pos :
    0 < sixNodeUpperRightEndpointRecoveryUnit phase rho sigma

/-- Direct construction of all four squared-amplitude recovery identities.
This is the exact algebraic core of boundary estimates and remains independent of
any chosen local inverse. -/
theorem nonempty_sixNodeActualSignedEndpointAmplitudes
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hcubic : ∀ i : Fin 6, phase.cubic.eval (lam i) ≠ 0)
    (hweight : ∀ i : Fin 6, 0 < phase.weight i)
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    Nonempty (SixNodeActualSignedEndpointAmplitudes phase rho sigma) := by
  have hLLunit : 0 <
      sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma :=
    sixNodeLowerLeftEndpointRecoveryUnit_pos
      phase hfactor (hcubic 1) (hweight 1) hrho
  have hLRunit : 0 <
      sixNodeLowerRightEndpointRecoveryUnit phase rho sigma :=
    sixNodeLowerRightEndpointRecoveryUnit_pos
      phase hfactor (hcubic 2) (hweight 2) hrho
  have hULunit : 0 <
      sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma := by
    have hgap : 0 < sixNodeUpperRootGapWeight lam sigma :=
      mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2)
    have heq := phase.weight_three_eq_upperGap_mul_leftEndpointUnit
      hfactor (hcubic 3) hsigma.2.ne
    have hw3 := hweight 3
    rw [heq] at hw3
    exact pos_of_mul_pos_right hw3 hgap.le
  have hURunit : 0 <
      sixNodeUpperRightEndpointRecoveryUnit phase rho sigma := by
    have hgap : 0 < sixNodeUpperRootGapWeight lam sigma :=
      mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2)
    have heq := phase.weight_four_eq_upperGap_mul_rightEndpointUnit
      hfactor (hcubic 4) hsigma.1.ne'
    have hw4 := hweight 4
    rw [heq] at hw4
    exact pos_of_mul_pos_right hw4 hgap.le
  let xL := Real.sqrt (phase.weight 1)
  let xR := Real.sqrt (phase.weight 2)
  let yL := Real.sqrt (phase.weight 3)
  let yR := Real.sqrt (phase.weight 4)
  have hxL : xL ^ 2 = phase.weight 1 := by
    exact Real.sq_sqrt (hweight 1).le
  have hxR : xR ^ 2 = phase.weight 2 := by
    exact Real.sq_sqrt (hweight 2).le
  have hyL : yL ^ 2 = phase.weight 3 := by
    exact Real.sq_sqrt (hweight 3).le
  have hyR : yR ^ 2 = phase.weight 4 := by
    exact Real.sq_sqrt (hweight 4).le
  refine ⟨{
    lowerLeft := xL
    lowerRight := xR
    upperLeft := yL
    upperRight := yR
    lowerLeft_nonneg := Real.sqrt_nonneg _
    lowerRight_nonneg := Real.sqrt_nonneg _
    upperLeft_nonneg := Real.sqrt_nonneg _
    upperRight_nonneg := Real.sqrt_nonneg _
    lowerLeft_sq := ?_
    lowerRight_sq := ?_
    upperLeft_sq := ?_
    upperRight_sq := ?_
    lowerLeft_unit_pos := hLLunit
    lowerRight_unit_pos := hLRunit
    upperLeft_unit_pos := hULunit
    upperRight_unit_pos := hURunit }⟩
  · rw [hxL, phase.weight_one_eq_lowerGap_mul_leftEndpointUnit
      hfactor (hcubic 1) hrho.2.ne]
  · rw [hxR, phase.weight_two_eq_lowerGap_mul_rightEndpointUnit
      hfactor (hcubic 2) hrho.1.ne']
  · rw [hyL, phase.weight_three_eq_upperGap_mul_leftEndpointUnit
      hfactor (hcubic 3) hsigma.2.ne]
  · rw [hyR, phase.weight_four_eq_upperGap_mul_rightEndpointUnit
      hfactor (hcubic 4) hsigma.1.ne']

/-! ## Exact missing source-coordinate division theorem -/

/-- Source-coordinate data at a signed two-face chart. The root gaps and
root normals are recorded independently of the signed amplitudes, while the
two displayed identities are exactly.

`rhoIncrement` and `sigmaIncrement` are intended to be the labelled
two-block root increments obtained from `threeStepWeightReturn`; keeping them
as fields lets the same division theorem be reused for any chart
construction. -/
structure SixNodeSignedEndpointSourceCoordinates
    (S : Type*) where
  x : S → ℝ
  y : S → ℝ
  uRho : S → ℝ
  uSigma : S → ℝ
  dRho : S → ℝ
  dSigma : S → ℝ
  zRho : S → ℝ
  zSigma : S → ℝ
  rhoIncrement : S → ℝ
  sigmaIncrement : S → ℝ
  lowerPrincipal : S → ℝ
  upperPrincipal : S → ℝ
  x_sq : ∀ p, x p ^ 2 = uRho p * dRho p
  y_sq : ∀ p, y p ^ 2 = uSigma p * dSigma p

/-- Exact output of signed-amplitude Hadamard division and
the collision colon identity. The four coefficient functions must be
continuous on the retained compact source tube; the first two equations are
the source's divided return formulas, including the opposite gap and square
of the transverse root normal.

The zero-normal fields identify the diagonal coefficients with the checked
first jet. This is the weakest precise interface that both yields the
promotion consumer and makes compact coefficient bounds legitimate. -/
structure SixNodeSignedEndpointHadamardColonDivision
    {S : Type*} [TopologicalSpace S]
    (coord : SixNodeSignedEndpointSourceCoordinates S)
    (K : Set S) where
  lowerA : S → ℝ
  lowerB : S → ℝ
  upperA : S → ℝ
  upperB : S → ℝ
  lowerA_continuousOn : ContinuousOn lowerA K
  lowerB_continuousOn : ContinuousOn lowerB K
  upperA_continuousOn : ContinuousOn upperA K
  upperB_continuousOn : ContinuousOn upperB K
  lower_divided_return : ∀ p ∈ K,
    coord.rhoIncrement p = coord.dRho p *
      (coord.zRho p * lowerA p +
        coord.dSigma p * coord.zSigma p ^ 2 * lowerB p)
  upper_divided_return : ∀ p ∈ K,
    coord.sigmaIncrement p = coord.dSigma p *
      (coord.zSigma p * upperA p +
        coord.dRho p * coord.zRho p ^ 2 * upperB p)
  lowerA_fixed_jet : ∀ p ∈ K,
    coord.zRho p = 0 → coord.zSigma p = 0 →
      lowerA p = coord.lowerPrincipal p
  upperA_fixed_jet : ∀ p ∈ K,
    coord.zRho p = 0 → coord.zSigma p = 0 →
      upperA p = coord.upperPrincipal p

/-- Existence of a Hadamard colon division for the signed endpoint
coordinates on the set `K`. -/
def HasSixNodeSignedEndpointHadamardColonDivision
    {S : Type*} [TopologicalSpace S]
    (coord : SixNodeSignedEndpointSourceCoordinates S)
    (K : Set S) : Prop :=
  Nonempty (SixNodeSignedEndpointHadamardColonDivision coord K)

/-- Once the division functions exist, compactness supplies one
common bound for all four coefficients. -/
theorem SixNodeSignedEndpointHadamardColonDivision.exists_common_bound
    {S : Type*} [TopologicalSpace S]
    {coord : SixNodeSignedEndpointSourceCoordinates S}
    {K : Set S} (division :
      SixNodeSignedEndpointHadamardColonDivision coord K)
    (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ p ∈ K, |division.lowerA p| ≤ B) ∧
      (∀ p ∈ K, |division.lowerB p| ≤ B) ∧
      (∀ p ∈ K, |division.upperA p| ≤ B) ∧
      ∀ p ∈ K, |division.upperB p| ≤ B := by
  exact exists_common_abs_bound_four_continuousOn_of_isCompact hK
    division.lowerA_continuousOn division.lowerB_continuousOn
    division.upperA_continuousOn division.upperB_continuousOn

end

end ProofProject
