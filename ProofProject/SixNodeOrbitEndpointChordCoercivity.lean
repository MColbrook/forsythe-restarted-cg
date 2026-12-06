module

public import ProofProject.SixNodeEndpointRecoveryUnitBounds
public import ProofProject.SixNodeOrbitEndpointDifferenceMatrix
public import ProofProject.SixNodeEndpointDifferenceUniformCoercivity
public import ProofProject.SixNodeOrbitDividedRootIncrement

@[expose] public section


/-!
# Eventual endpoint-unit and exact-chord coercivity on a six-node orbit

This module supplies the orbit-level compact constants needed by the exact
endpoint-pair variance argument.  It first obtains four simultaneous positive
lower bounds for the endpoint recovery units.  It then combines those bounds
with the gap-weighted endpoint matrix and the uniform orbit energy bound.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

/-- Positivity of the upper-left endpoint unit, parallel to the existing
lower-root unit positivity lemmas. -/
theorem sixNodeUpperLeftEndpointRecoveryUnit_pos
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (X - C rho) * (X - C sigma))
    (hcubic : phase.cubic.eval (lam 3) ≠ 0)
    (hweight : 0 < phase.weight 3)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma := by
  have hgap : 0 < sixNodeUpperRootGapWeight lam sigma :=
    mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2)
  have heq := phase.weight_three_eq_upperGap_mul_leftEndpointUnit
    hfactor hcubic hsigma.2.ne
  rw [heq] at hweight
  exact pos_of_mul_pos_right hweight hgap.le

/-- Positivity of the upper-right endpoint unit. -/
theorem sixNodeUpperRightEndpointRecoveryUnit_pos
    {lam : Fin 6 → ℝ} (phase : SixNodeFactorPhase lam)
    {rho sigma : ℝ}
    (hfactor : phase.secondKind =
      (X - C rho) * (X - C sigma))
    (hcubic : phase.cubic.eval (lam 4) ≠ 0)
    (hweight : 0 < phase.weight 4)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeUpperRightEndpointRecoveryUnit phase rho sigma := by
  have hgap : 0 < sixNodeUpperRootGapWeight lam sigma :=
    mul_pos (sub_pos.mpr hsigma.1) (sub_pos.mpr hsigma.2)
  have heq := phase.weight_four_eq_upperGap_mul_rightEndpointUnit
    hfactor hcubic hsigma.1.ne'
  rw [heq] at hweight
  exact pos_of_mul_pos_right hweight hgap.le

/-! ## Uniform gap-weighted matrix coercivity -/

theorem continuousOn_sixNodeEndpointLowerCoreCoupling
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointLowerCoreCoupling lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  intro p hp
  have hsigma : p.2 ∈ Icc (lam 3) (lam 4) := hp.2
  have hden : (p.2 - lam 1) * (p.2 - lam 2) ≠ 0 := by
    apply mul_ne_zero
    · exact (sub_pos.mpr
        ((hord.2.1.trans hord.2.2.1).trans_le hsigma.1)).ne'
    · exact (sub_pos.mpr (hord.2.2.1.trans_le hsigma.1)).ne'
  have hquot : Continuous (fun q : ℝ × ℝ ↦
      sixNodeUpperNodalGapQuotient lam q.2) :=
    (continuous_sixNodeUpperNodalGapQuotient lam).comp continuous_snd
  have hdenContinuous : Continuous (fun q : ℝ × ℝ ↦
      (q.2 - lam 1) * (q.2 - lam 2)) := by
    fun_prop
  change ContinuousWithinAt
    (fun q : ℝ × ℝ ↦
      sixNodeUpperNodalGapQuotient lam q.2 /
        ((q.2 - lam 1) * (q.2 - lam 2)))
    (sixNodeClosedRootParameterRectangle lam) p
  exact (hquot.continuousAt.div hdenContinuous.continuousAt hden).continuousWithinAt

theorem continuousOn_sixNodeEndpointUpperCoreCoupling
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointUpperCoreCoupling lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  intro p hp
  have hrho : p.1 ∈ Icc (lam 1) (lam 2) := hp.1
  have hden : (lam 3 - p.1) * (lam 4 - p.1) ≠ 0 := by
    apply mul_ne_zero
    · exact (sub_pos.mpr (hrho.2.trans_lt hord.2.2.1)).ne'
    · exact (sub_pos.mpr
        (hrho.2.trans_lt (hord.2.2.1.trans hord.2.2.2.1))).ne'
  have hquot : Continuous (fun q : ℝ × ℝ ↦
      sixNodeLowerNodalGapQuotient lam q.1) :=
    (continuous_sixNodeLowerNodalGapQuotient lam).comp continuous_fst
  have hdenContinuous : Continuous (fun q : ℝ × ℝ ↦
      (lam 3 - q.1) * (lam 4 - q.1)) := by
    fun_prop
  change ContinuousWithinAt
    (fun q : ℝ × ℝ ↦
      sixNodeLowerNodalGapQuotient lam q.1 /
        ((lam 3 - q.1) * (lam 4 - q.1)))
    (sixNodeClosedRootParameterRectangle lam) p
  exact (hquot.continuousAt.div hdenContinuous.continuousAt hden).continuousWithinAt

theorem continuousOn_sixNodeEndpointGapWeightedDifferenceFrobeniusSq
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointGapWeightedDifferenceFrobeniusSq lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  have hdRho : ContinuousOn
      (fun p : ℝ × ℝ ↦ sixNodeLowerRootGapWeight lam p.1)
      (sixNodeClosedRootParameterRectangle lam) :=
    ((continuous_sixNodeLowerRootGapWeight lam).comp continuous_fst).continuousOn
  have hdSigma : ContinuousOn
      (fun p : ℝ × ℝ ↦ sixNodeUpperRootGapWeight lam p.2)
      (sixNodeClosedRootParameterRectangle lam) :=
    ((continuous_sixNodeUpperRootGapWeight lam).comp continuous_snd).continuousOn
  have hLower : ContinuousOn
      (fun p : ℝ × ℝ ↦ sixNodeLowerNodalGapQuotient lam p.1)
      (sixNodeClosedRootParameterRectangle lam) :=
    ((continuous_sixNodeLowerNodalGapQuotient lam).comp continuous_fst).continuousOn
  have hUpper : ContinuousOn
      (fun p : ℝ × ℝ ↦ sixNodeUpperNodalGapQuotient lam p.2)
      (sixNodeClosedRootParameterRectangle lam) :=
    ((continuous_sixNodeUpperNodalGapQuotient lam).comp continuous_snd).continuousOn
  have hLowerCore := continuousOn_sixNodeEndpointLowerCoreCoupling hord
  have hUpperCore := continuousOn_sixNodeEndpointUpperCoreCoupling hord
  unfold sixNodeEndpointGapWeightedDifferenceFrobeniusSq
    twoByTwoGapWeightedFrobeniusSq
  have hcontinuous := (((hLower.pow 2).add
      ((hdRho.mul hdSigma).mul (hLowerCore.pow 2))).add
      ((hdRho.mul hdSigma).mul (hUpperCore.pow 2))).add (hUpper.pow 2)
  convert hcontinuous using 1 <;> ext p <;> rfl

theorem sixNodeEndpointGapWeightedDifferenceFrobeniusSq_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeEndpointGapWeightedDifferenceFrobeniusSq lam rho sigma := by
  unfold sixNodeEndpointGapWeightedDifferenceFrobeniusSq
    twoByTwoGapWeightedFrobeniusSq
  have hL := sixNodeLowerNodalGapQuotient_pos hord hrho
  have hdprod : 0 ≤ sixNodeLowerRootGapWeight lam rho *
      sixNodeUpperRootGapWeight lam sigma :=
    mul_nonneg (sixNodeLowerRootGapWeight_nonneg hrho)
      (sixNodeUpperRootGapWeight_nonneg hsigma)
  have hb : 0 ≤ sixNodeLowerRootGapWeight lam rho *
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeEndpointLowerCoreCoupling lam rho sigma ^ 2 :=
    mul_nonneg hdprod (sq_nonneg _)
  have hc : 0 ≤ sixNodeLowerRootGapWeight lam rho *
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeEndpointUpperCoreCoupling lam rho sigma ^ 2 :=
    mul_nonneg hdprod (sq_nonneg _)
  nlinarith [sq_pos_of_pos hL,
    sq_nonneg (sixNodeUpperNodalGapQuotient lam sigma)]

def sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient
    (lam : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  sixNodeEndpointDifferenceDet lam rho sigma ^ 2 /
    sixNodeEndpointGapWeightedDifferenceFrobeniusSq lam rho sigma

theorem continuousOn_sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient
          lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  apply (continuousOn_sixNodeEndpointDifferenceDet hord).pow 2 |>.div
    (continuousOn_sixNodeEndpointGapWeightedDifferenceFrobeniusSq hord)
  intro p hp
  exact (sixNodeEndpointGapWeightedDifferenceFrobeniusSq_pos
    hord hp.1 hp.2).ne'

theorem sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient
      lam rho sigma := by
  unfold sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient
    sixNodeEndpointDifferenceDet
  exact div_pos
    (sq_pos_of_pos
      (sixNodeEndpointDifferenceMatrix_det_pos hord hrho hsigma))
    (sixNodeEndpointGapWeightedDifferenceFrobeniusSq_pos hord hrho hsigma)

/-- One positive gap-weighted coercivity constant works on the entire
closed root rectangle, including all four corners. -/
theorem exists_sixNodeEndpointGapWeightedDifference_uniform_coercivity
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {rho sigma : ℝ},
        rho ∈ Icc (lam 1) (lam 2) →
        sigma ∈ Icc (lam 3) (lam 4) →
        ∀ zRho zSigma : ℝ,
          c * (sixNodeLowerRootGapWeight lam rho * zRho ^ 2 +
              sixNodeUpperRootGapWeight lam sigma * zSigma ^ 2) ≤
            sixNodeEndpointGapWeightedDifferenceImageSq
              lam rho sigma zRho zSigma := by
  let rectangle := sixNodeClosedRootParameterRectangle lam
  let coefficient : ℝ × ℝ → ℝ := fun p ↦
    sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient lam p.1 p.2
  have hcompact : IsCompact rectangle :=
    isCompact_sixNodeClosedRootParameterRectangle lam
  have hcontinuous : ContinuousOn coefficient rectangle := by
    simpa [rectangle, coefficient] using
      continuousOn_sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient
        hord
  have hpositive : ∀ p ∈ rectangle, 0 < coefficient p := by
    intro p hp
    exact sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient_pos
      hord hp.1 hp.2
  obtain ⟨c, hc, hcLower⟩ :=
    hcompact.exists_forall_le' hcontinuous hpositive
  refine ⟨c, hc, ?_⟩
  intro rho sigma hrho hsigma zRho zSigma
  have hcoefficient : c ≤
      sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient
        lam rho sigma :=
    hcLower (rho, sigma) ⟨hrho, hsigma⟩
  have hnorm : 0 ≤ sixNodeLowerRootGapWeight lam rho * zRho ^ 2 +
      sixNodeUpperRootGapWeight lam sigma * zSigma ^ 2 :=
    add_nonneg
      (mul_nonneg (sixNodeLowerRootGapWeight_nonneg hrho) (sq_nonneg _))
      (mul_nonneg (sixNodeUpperRootGapWeight_nonneg hsigma) (sq_nonneg _))
  have hlower := mul_le_mul_of_nonneg_right hcoefficient hnorm
  have hpoint := sixNodeEndpointGapWeightedDifferenceMatrix_coercive
    hord hrho hsigma (zRho := zRho) (zSigma := zSigma)
  apply hlower.trans
  simpa [sixNodeEndpointGapWeightedDifferenceCoercivityCoefficient,
    sixNodeEndpointDifferenceDet,
    sixNodeEndpointDifferenceMatrix_det hord hrho hsigma] using hpoint

/-! ## Uniform row-factor and chord bookkeeping -/

/-- A fixed lower bound for both endpoint row factors. -/
def sixNodeEndpointRowFactorLowerBound
    (lam : Fin 6 → ℝ) : ℝ :=
  min ((lam 2 - lam 1) / (lam 4 - lam 1))
    ((lam 4 - lam 3) / (lam 4 - lam 1))

theorem sixNodeEndpointRowFactorLowerBound_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeEndpointRowFactorLowerBound lam := by
  unfold sixNodeEndpointRowFactorLowerBound
  rw [lt_min_iff]
  exact ⟨div_pos (sub_pos.mpr hord.2.1)
      (sub_pos.mpr (hord.2.1.trans
        (hord.2.2.1.trans hord.2.2.2.1))),
    div_pos (sub_pos.mpr hord.2.2.2.1)
      (sub_pos.mpr (hord.2.1.trans
        (hord.2.2.1.trans hord.2.2.2.1)))⟩

theorem sixNodeEndpointRowFactorLowerBound_le
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    sixNodeEndpointRowFactorLowerBound lam ≤
        (lam 2 - lam 1) / (sigma - rho) ∧
      sixNodeEndpointRowFactorLowerBound lam ≤
        (lam 4 - lam 3) / (sigma - rho) := by
  have hden : 0 < sigma - rho :=
    sub_pos.mpr (hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1))
  have hdenUpper : sigma - rho ≤ lam 4 - lam 1 :=
    sub_le_sub hsigma.2 hrho.1
  have hlower : (lam 2 - lam 1) / (lam 4 - lam 1) ≤
      (lam 2 - lam 1) / (sigma - rho) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hord.2.1.le)
      hden hdenUpper
  have hupper : (lam 4 - lam 3) / (lam 4 - lam 1) ≤
      (lam 4 - lam 3) / (sigma - rho) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hord.2.2.2.1.le)
      hden hdenUpper
  exact ⟨(min_le_left _ _).trans hlower, (min_le_right _ _).trans hupper⟩

/-- The four endpoint coordinates form a nonnegative sub-sum of the full
six-coordinate same-parity chord. -/
theorem sixNode_middleFourChordSq_le_sameParityChordSq
    (y : ℕ → Fin 6 → ℝ) (k : ℕ) :
    (y (k + 2) 1 - y k 1) ^ 2 +
        (y (k + 2) 2 - y k 2) ^ 2 +
      ((y (k + 2) 3 - y k 3) ^ 2 +
        (y (k + 2) 4 - y k 4) ^ 2) ≤
      threeStepSameParityChordSq y k := by
  simp [threeStepSameParityChordSq, Fin.sum_univ_succ]
  nlinarith [sq_nonneg (y (k + 2) 0 - y k 0),
    sq_nonneg (y (k + 2) 5 - y k 5)]

namespace SixNodeOrbitNormalSequenceData

/-- Four simultaneous positive endpoint-unit lower bounds on an orbit tail. -/
structure EndpointRecoveryUnitTailBounds
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma) where
  unitOneMin : ℝ
  unitTwoMin : ℝ
  unitThreeMin : ℝ
  unitFourMin : ℝ
  unitOneMin_pos : 0 < unitOneMin
  unitTwoMin_pos : 0 < unitTwoMin
  unitThreeMin_pos : 0 < unitThreeMin
  unitFourMin_pos : 0 < unitFourMin
  eventually_bounds : ∀ᶠ n in atTop,
    unitOneMin ≤ sixNodeLowerLeftEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n) ∧
      unitTwoMin ≤ sixNodeLowerRightEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n) ∧
      unitThreeMin ≤ sixNodeUpperLeftEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n) ∧
      unitFourMin ≤ sixNodeUpperRightEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n)

/-- Pointwise composition of the endpoint matrix estimate with the two
weighted pair-variance estimates.  Keeping all constants explicit makes
the later eventual argument purely order-theoretic. -/
theorem phaseZero_weightedRootNormalSq_le_energy_mul_chord
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ)
    {unitOneMin unitTwoMin unitThreeMin unitFourMin : ℝ}
    (hunitOneMin : 0 < unitOneMin)
    (hunitTwoMin : 0 < unitTwoMin)
    (hunitThreeMin : 0 < unitThreeMin)
    (hunitFourMin : 0 < unitFourMin)
    (hunitOne : unitOneMin ≤
      sixNodeLowerLeftEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n))
    (hunitTwo : unitTwoMin ≤
      sixNodeLowerRightEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n))
    (hunitThree : unitThreeMin ≤
      sixNodeUpperLeftEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n))
    (hunitFour : unitFourMin ≤
      sixNodeUpperRightEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n))
    {rowMin matrixC harmonicMin : ℝ}
    (hrowMin : 0 ≤ rowMin)
    (hrowLower : rowMin ≤
      (lam 2 - lam 1) / (sigma n - rho n))
    (hrowUpper : rowMin ≤
      (lam 4 - lam 3) / (sigma n - rho n))
    (hharmonic : 0 ≤ harmonicMin)
    (hharmonicLower : harmonicMin ≤
      unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin))
    (hharmonicUpper : harmonicMin ≤
      unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin))
    (hmatrix : matrixC * sixNodeWeightedRootNormalSq
        lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
      sixNodeEndpointGapWeightedDifferenceImageSq
        lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n)) :
    (harmonicMin * rowMin ^ 2 * matrixC) *
        sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
      (data.phase0 n).energy * (data.phase1 n).energy *
        threeStepSameParityChordSq
          (fun k ↦ y (2 * shift + k)) (2 * n) := by
  let dRho := sixNodeLowerRootGapWeight lam (rho n)
  let dSigma := sixNodeUpperRootGapWeight lam (sigma n)
  let qLower := data.phaseZeroChordQuotient n 1 -
    data.phaseZeroChordQuotient n 2
  let qUpper := data.phaseZeroChordQuotient n 3 -
    data.phaseZeroChordQuotient n 4
  let lowerHarmonic :=
    unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)
  let upperHarmonic :=
    unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)
  let energyProduct := (data.phase0 n).energy * (data.phase1 n).energy
  let lowerChord :=
    (y (2 * shift + 2 * n + 2) 1 - y (2 * shift + 2 * n) 1) ^ 2 +
      (y (2 * shift + 2 * n + 2) 2 - y (2 * shift + 2 * n) 2) ^ 2
  let upperChord :=
    (y (2 * shift + 2 * n + 2) 3 - y (2 * shift + 2 * n) 3) ^ 2 +
      (y (2 * shift + 2 * n + 2) 4 - y (2 * shift + 2 * n) 4) ^ 2
  have hrho : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hdRho : 0 ≤ dRho := sixNodeLowerRootGapWeight_nonneg hrho
  have hdSigma : 0 ≤ dSigma := sixNodeUpperRootGapWeight_nonneg hsigma
  have hrows :=
    data.phaseZero_endpoint_quotientDifferences_gapWeighted_sq_lower_of_rowFactor
      hord n hrowMin hrowLower hrowUpper
  have hnormalToQuotients :
      rowMin ^ 2 * matrixC *
          sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
            (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
        dRho * qLower ^ 2 + dSigma * qUpper ^ 2 := by
    calc
      rowMin ^ 2 * matrixC *
            sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
              (data.lowerIncomingNormal n) (data.upperIncomingNormal n) =
          rowMin ^ 2 *
            (matrixC * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
              (data.lowerIncomingNormal n) (data.upperIncomingNormal n)) := by ring
      _ ≤ rowMin ^ 2 *
          sixNodeEndpointGapWeightedDifferenceImageSq
            lam (rho n) (sigma n)
              (data.lowerIncomingNormal n) (data.upperIncomingNormal n) :=
        mul_le_mul_of_nonneg_left hmatrix (sq_nonneg rowMin)
      _ ≤ dRho * qLower ^ 2 + dSigma * qUpper ^ 2 := by
        simpa [dRho, dSigma, qLower, qUpper] using hrows
  have hlowerPair := data.phaseZero_lowerEndpoint_pairVariance
    hord hblock hnonzero n hunitOneMin hunitTwoMin hunitOne hunitTwo
  have hupperPair := data.phaseZero_upperEndpoint_pairVariance
    hord hblock hnonzero n hunitThreeMin hunitFourMin hunitThree hunitFour
  have hlowerScaled : harmonicMin * (dRho * qLower ^ 2) ≤
      lowerHarmonic * (dRho * qLower ^ 2) :=
    mul_le_mul_of_nonneg_right hharmonicLower
      (mul_nonneg hdRho (sq_nonneg qLower))
  have hupperScaled : harmonicMin * (dSigma * qUpper ^ 2) ≤
      upperHarmonic * (dSigma * qUpper ^ 2) :=
    mul_le_mul_of_nonneg_right hharmonicUpper
      (mul_nonneg hdSigma (sq_nonneg qUpper))
  have hpairs : harmonicMin *
        (dRho * qLower ^ 2 + dSigma * qUpper ^ 2) ≤
      energyProduct * (lowerChord + upperChord) := by
    calc
      harmonicMin * (dRho * qLower ^ 2 + dSigma * qUpper ^ 2) =
          harmonicMin * (dRho * qLower ^ 2) +
            harmonicMin * (dSigma * qUpper ^ 2) := by ring
      _ ≤ lowerHarmonic * (dRho * qLower ^ 2) +
          upperHarmonic * (dSigma * qUpper ^ 2) :=
        add_le_add hlowerScaled hupperScaled
      _ ≤ energyProduct * lowerChord + energyProduct * upperChord := by
        exact add_le_add
          (by
            dsimp [lowerHarmonic, energyProduct, lowerChord, dRho, qLower]
            calc
              _ = (unitOneMin * unitTwoMin /
                    (unitOneMin + unitTwoMin)) *
                  sixNodeLowerRootGapWeight lam (rho n) *
                    (data.phaseZeroChordQuotient n 1 -
                      data.phaseZeroChordQuotient n 2) ^ 2 := by ring
              _ ≤ _ := hlowerPair)
          (by
            dsimp [upperHarmonic, energyProduct, upperChord, dSigma, qUpper]
            calc
              _ = (unitThreeMin * unitFourMin /
                    (unitThreeMin + unitFourMin)) *
                  sixNodeUpperRootGapWeight lam (sigma n) *
                    (data.phaseZeroChordQuotient n 3 -
                      data.phaseZeroChordQuotient n 4) ^ 2 := by ring
              _ ≤ _ := hupperPair)
      _ = energyProduct * (lowerChord + upperChord) := by ring
  have henergy0 : 0 < (data.phase0 n).energy := by
    rw [(data.phase0_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    exact isThreeStepSpectralBlock_energy_pos
      (hblock (2 * shift + 2 * n))
  have henergy1 : 0 < (data.phase1 n).energy := by
    rw [(data.phase1_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    exact isThreeStepSpectralBlock_energy_pos
      (hblock (2 * shift + 2 * n + 1))
  have hpartial : lowerChord + upperChord ≤
      threeStepSameParityChordSq
        (fun k ↦ y (2 * shift + k)) (2 * n) := by
    simpa [lowerChord, upperChord, Nat.add_assoc] using
      sixNode_middleFourChordSq_le_sameParityChordSq
        (fun k ↦ y (2 * shift + k)) (2 * n)
  calc
    (harmonicMin * rowMin ^ 2 * matrixC) *
          sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
            (data.lowerIncomingNormal n) (data.upperIncomingNormal n) =
        harmonicMin *
          (rowMin ^ 2 * matrixC *
            sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
              (data.lowerIncomingNormal n) (data.upperIncomingNormal n)) := by ring
    _ ≤ harmonicMin * (dRho * qLower ^ 2 + dSigma * qUpper ^ 2) :=
      mul_le_mul_of_nonneg_left hnormalToQuotients hharmonic
    _ ≤ energyProduct * (lowerChord + upperChord) := hpairs
    _ ≤ energyProduct * threeStepSameParityChordSq
          (fun k ↦ y (2 * shift + k)) (2 * n) :=
      mul_le_mul_of_nonneg_left hpartial (mul_pos henergy0 henergy1).le
    _ = _ := rfl

/-- Determinant compactness, evaluation compactness, and the monotone energy
floor supply one tail on which all four endpoint recovery units have fixed
positive lower bounds. -/
theorem exists_endpointRecoveryUnitTailBounds
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma) :
    Nonempty (EndpointRecoveryUnitTailBounds data) := by
  obtain ⟨delta, hdelta, hdetLate⟩ :=
    threeStepOrbit_eventually_det_ge hblock
  have hunit (k : ℕ) : ∑ i, y k i ^ 2 = 1 :=
    isThreeStepSpectralBlock_source_unit (hblock k)
  obtain ⟨evalMax, hevalMax, hevalLate⟩ :=
    threeStepOrbit_eventually_evaluation_bound_of_det_ge
      hunit hdelta hdetLate
  let energyMin := threeStepOrbitEnergy lam y 0
  have henergyMin : 0 < energyMin := threeStepOrbit_energy_pos hblock 0
  let unitOneMin :=
    energyMin * sixNodeNodalWeight lam 1 * (lam 3 - lam 1) /
      (evalMax * (lam 2 - lam 1))
  let unitTwoMin :=
    energyMin * (-sixNodeNodalWeight lam 2) * (lam 3 - lam 2) /
      (evalMax * (lam 2 - lam 1))
  let unitThreeMin :=
    energyMin * sixNodeNodalWeight lam 3 * (lam 3 - lam 2) /
      (evalMax * (lam 4 - lam 3))
  let unitFourMin :=
    energyMin * (-sixNodeNodalWeight lam 4) * (lam 4 - lam 2) /
      (evalMax * (lam 4 - lam 3))
  have hu1 : 0 < unitOneMin := by
    dsimp [unitOneMin]
    exact div_pos
      (mul_pos
        (mul_pos henergyMin (sixNodeNodalWeight_one_pos hord))
        (sub_pos.mpr (hord.2.1.trans hord.2.2.1)))
      (mul_pos hevalMax (sub_pos.mpr hord.2.1))
  have hu2 : 0 < unitTwoMin := by
    dsimp [unitTwoMin]
    exact div_pos
      (mul_pos
        (mul_pos henergyMin (neg_pos.mpr (sixNodeNodalWeight_two_neg hord)))
        (sub_pos.mpr hord.2.2.1))
      (mul_pos hevalMax (sub_pos.mpr hord.2.1))
  have hu3 : 0 < unitThreeMin := by
    dsimp [unitThreeMin]
    exact div_pos
      (mul_pos
        (mul_pos henergyMin (sixNodeNodalWeight_three_pos hord))
        (sub_pos.mpr hord.2.2.1))
      (mul_pos hevalMax (sub_pos.mpr hord.2.2.2.1))
  have hu4 : 0 < unitFourMin := by
    dsimp [unitFourMin]
    exact div_pos
      (mul_pos
        (mul_pos henergyMin (neg_pos.mpr (sixNodeNodalWeight_four_neg hord)))
        (sub_pos.mpr (hord.2.2.1.trans hord.2.2.2.1)))
      (mul_pos hevalMax (sub_pos.mpr hord.2.2.2.1))
  refine ⟨{
    unitOneMin := unitOneMin
    unitTwoMin := unitTwoMin
    unitThreeMin := unitThreeMin
    unitFourMin := unitFourMin
    unitOneMin_pos := hu1
    unitTwoMin_pos := hu2
    unitThreeMin_pos := hu3
    unitFourMin_pos := hu4
    eventually_bounds := ?_ }⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevalLate
  filter_upwards [eventually_ge_atTop N] with n hn
  let k := 2 * shift + 2 * n
  let phase := data.phase0 n
  have hkN : N ≤ k := by dsimp [k]; omega
  have hevalBound : threeStepEvaluationBoundFunctional lam (y k) ≤ evalMax :=
    hN k hkN
  have hcubicBound (i : Fin 6) :
      |phase.cubic.eval (lam i)| ≤ evalMax := by
    have hi := (abs_threeStepEval_mul_pow_le_evaluationBoundFunctional
      lam (y k) i (0 : Fin 3)).trans hevalBound
    rw [(data.phase0_canonical n).cubic_eq,
      sixNodeCanonicalCubic_eval, threeStepWeightEval_spectralWeight]
    simpa [k] using hi
  have hphaseEnergy : energyMin ≤ phase.energy := by
    rw [(data.phase0_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    simpa [energyMin, k, threeStepOrbitEnergy] using
      threeStepOrbit_energy_mono hblock (Nat.zero_le k)
  have hfactor : phase.secondKind =
      (X - C (rho n)) * (X - C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      phase.secondKind_monic (data.root0 n).1
  have hcubic (i : Fin 6) : phase.cubic.eval (lam i) ≠ 0 := by
    rw [(data.phase0_canonical n).cubic_eq,
      sixNodeCanonicalCubic_eval, threeStepWeightEval_spectralWeight]
    exact threeStepEval_ne_zero_of_orbit_nonzero hblock hnonzero k i
  have hphaseWeight (i : Fin 6) : 0 < phase.weight i := by
    rw [congrFun (data.phase0_canonical n).weight_eq i]
    exact sq_pos_of_ne_zero (hnonzero k i)
  have hunitOnePos : 0 <
      sixNodeLowerLeftEndpointRecoveryUnit phase (rho n) (sigma n) :=
    sixNodeLowerLeftEndpointRecoveryUnit_pos phase hfactor (hcubic 1)
      (hphaseWeight 1) (data.root0 n).2.1
  have hunitTwoPos : 0 <
      sixNodeLowerRightEndpointRecoveryUnit phase (rho n) (sigma n) :=
    sixNodeLowerRightEndpointRecoveryUnit_pos phase hfactor (hcubic 2)
      (hphaseWeight 2) (data.root0 n).2.1
  have hunitThreePos : 0 <
      sixNodeUpperLeftEndpointRecoveryUnit phase (rho n) (sigma n) :=
    sixNodeUpperLeftEndpointRecoveryUnit_pos phase hfactor (hcubic 3)
      (hphaseWeight 3) (data.root0 n).2.2
  have hunitFourPos : 0 <
      sixNodeUpperRightEndpointRecoveryUnit phase (rho n) (sigma n) :=
    sixNodeUpperRightEndpointRecoveryUnit_pos phase hfactor (hcubic 4)
      (hphaseWeight 4) (data.root0 n).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sixNodeLowerLeftEndpointRecoveryUnit_lowerBound hord phase
      (data.root0 n).2.1 (data.root0 n).2.2 henergyMin hphaseEnergy
      hevalMax (hcubicBound 1) hunitOnePos
  · exact sixNodeLowerRightEndpointRecoveryUnit_lowerBound hord phase
      (data.root0 n).2.1 (data.root0 n).2.2 henergyMin hphaseEnergy
      hevalMax (hcubicBound 2) hunitTwoPos
  · exact sixNodeUpperLeftEndpointRecoveryUnit_lowerBound hord phase
      (data.root0 n).2.1 (data.root0 n).2.2 henergyMin hphaseEnergy
      hevalMax (hcubicBound 3) hunitThreePos
  · exact sixNodeUpperRightEndpointRecoveryUnit_lowerBound hord phase
      (data.root0 n).2.1 (data.root0 n).2.2 henergyMin hphaseEnergy
      hevalMax (hcubicBound 4) hunitFourPos

/-- Exact chord estimate-type chord coercivity on an orbit tail. The coefficient
is independent of the orbit index; only the four recovery-unit estimates
require discarding a finite prefix. -/
theorem exists_eventually_rootNormalChordCoercive
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
        threeStepSameParityChordSq
          (fun k ↦ y (2 * shift + k)) (2 * n) := by
  obtain ⟨bounds⟩ := data.exists_endpointRecoveryUnitTailBounds
    hord hblock hnonzero
  obtain ⟨matrixC, hmatrixC, hmatrix⟩ :=
    exists_sixNodeEndpointGapWeightedDifference_uniform_coercivity hord
  let rowMin := sixNodeEndpointRowFactorLowerBound lam
  have hrowMin : 0 < rowMin :=
    sixNodeEndpointRowFactorLowerBound_pos hord
  let lowerHarmonic := bounds.unitOneMin * bounds.unitTwoMin /
    (bounds.unitOneMin + bounds.unitTwoMin)
  let upperHarmonic := bounds.unitThreeMin * bounds.unitFourMin /
    (bounds.unitThreeMin + bounds.unitFourMin)
  let harmonicMin := min lowerHarmonic upperHarmonic
  have hlowerHarmonic : 0 < lowerHarmonic := by
    dsimp [lowerHarmonic]
    exact div_pos
      (mul_pos bounds.unitOneMin_pos bounds.unitTwoMin_pos)
      (add_pos bounds.unitOneMin_pos bounds.unitTwoMin_pos)
  have hupperHarmonic : 0 < upperHarmonic := by
    dsimp [upperHarmonic]
    exact div_pos
      (mul_pos bounds.unitThreeMin_pos bounds.unitFourMin_pos)
      (add_pos bounds.unitThreeMin_pos bounds.unitFourMin_pos)
  have hharmonicMin : 0 < harmonicMin := by
    dsimp [harmonicMin]
    exact lt_min hlowerHarmonic hupperHarmonic
  let energyMax : ℝ := ∑ i : Fin 6, |lam i| ^ 6
  have henergyMax : 0 < energyMax := by
    have henergy0 := isThreeStepSpectralBlock_energy_pos (hblock 0)
    have hupper0 := threeStepEnergy_uniform_upper (hblock 0)
    exact henergy0.trans_le hupper0
  let numerator := harmonicMin * rowMin ^ 2 * matrixC
  have hnumerator : 0 < numerator := by
    dsimp [numerator]
    exact mul_pos (mul_pos hharmonicMin (sq_pos_of_pos hrowMin)) hmatrixC
  refine ⟨numerator / energyMax ^ 2,
    div_pos hnumerator (sq_pos_of_pos henergyMax), ?_⟩
  filter_upwards [bounds.eventually_bounds] with n hn
  have hrho : rho n ∈ Icc (lam 1) (lam 2) :=
    ⟨(data.root0 n).2.1.1.le, (data.root0 n).2.1.2.le⟩
  have hsigma : sigma n ∈ Icc (lam 3) (lam 4) :=
    ⟨(data.root0 n).2.2.1.le, (data.root0 n).2.2.2.le⟩
  have hrow := sixNodeEndpointRowFactorLowerBound_le
    hord hrho hsigma
  have hpoint := data.phaseZero_weightedRootNormalSq_le_energy_mul_chord
    hord hblock hnonzero n
    bounds.unitOneMin_pos bounds.unitTwoMin_pos
    bounds.unitThreeMin_pos bounds.unitFourMin_pos
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    hrowMin.le hrow.1 hrow.2 hharmonicMin.le
    (min_le_left lowerHarmonic upperHarmonic)
    (min_le_right lowerHarmonic upperHarmonic)
    (hmatrix hrho hsigma
      (data.lowerIncomingNormal n) (data.upperIncomingNormal n))
  have hphase0Upper : (data.phase0 n).energy ≤ energyMax := by
    rw [(data.phase0_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    exact threeStepEnergy_uniform_upper (hblock (2 * shift + 2 * n))
  have hphase1Upper : (data.phase1 n).energy ≤ energyMax := by
    rw [(data.phase1_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    exact threeStepEnergy_uniform_upper (hblock (2 * shift + 2 * n + 1))
  have hphase1Nonneg : 0 ≤ (data.phase1 n).energy :=
    by
      rw [(data.phase1_canonical n).energy_eq,
        threeStepWeightEnergy_spectralWeight]
      exact (isThreeStepSpectralBlock_energy_pos
        (hblock (2 * shift + 2 * n + 1))).le
  have henergyProduct :
      (data.phase0 n).energy * (data.phase1 n).energy ≤
        energyMax ^ 2 := by
    calc
      (data.phase0 n).energy * (data.phase1 n).energy ≤
          energyMax * energyMax :=
        mul_le_mul hphase0Upper hphase1Upper
          hphase1Nonneg henergyMax.le
      _ = energyMax ^ 2 := by ring
  have hchord : 0 ≤ threeStepSameParityChordSq
      (fun k ↦ y (2 * shift + k)) (2 * n) := by
    unfold threeStepSameParityChordSq
    exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hbounded : numerator *
        sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
          (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
      energyMax ^ 2 * threeStepSameParityChordSq
        (fun k ↦ y (2 * shift + k)) (2 * n) := by
    calc
      numerator * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
            (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
          (data.phase0 n).energy * (data.phase1 n).energy *
            threeStepSameParityChordSq
              (fun k ↦ y (2 * shift + k)) (2 * n) := by
        simpa [numerator, harmonicMin, rowMin] using hpoint
      _ ≤ energyMax ^ 2 * threeStepSameParityChordSq
            (fun k ↦ y (2 * shift + k)) (2 * n) :=
        mul_le_mul_of_nonneg_right henergyProduct hchord
  calc
    (numerator / energyMax ^ 2) *
          sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
            (data.lowerIncomingNormal n) (data.upperIncomingNormal n) =
        (numerator * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
            (data.lowerIncomingNormal n) (data.upperIncomingNormal n)) /
          energyMax ^ 2 := by ring
    _ ≤ threeStepSameParityChordSq
          (fun k ↦ y (2 * shift + k)) (2 * n) := by
      rw [div_le_iff₀ (sq_pos_of_pos henergyMax)]
      simpa [mul_comm] using hbounded

end SixNodeOrbitNormalSequenceData

end

end ProofProject
