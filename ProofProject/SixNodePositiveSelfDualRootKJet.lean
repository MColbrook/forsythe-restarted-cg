module

public import ProofProject.SixNodeCubicGcdPositiveWeightChart

@[expose] public section


/-!
# Positive self-dual jets in the cubic-gcd `(q,K)` chart

The signed Morse roots and the collision-safe positive `(P,K)` inverse
combine to give an local coordinate chart at a fully tied cubic.
In these coordinates the two returned-minus-current moving-normal
increments have zero value and zero complete first derivative. This is the
pointwise jet input preceding the ordinary-square promotion in the ideal-membership criterion.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The first jet of the positive root/`K` tangent chart, packaged as a
continuous linear equivalence. -/
noncomputable def positiveRootKProbabilityTangentLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeCubicGcdPositiveRootKSource ≃L[ℝ]
      SixNodeProbabilityTangent :=
  (d.positiveRootKStateLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂).trans
    (sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
      hlam hbasePos hbaseSum hbaseFixed).symm

/-- The positive root/`K` tangent chart has the displayed invertible first
jet. -/
theorem hasFDerivAt_positiveRootKProbabilityTangentChart_equiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed)
      (d.positiveRootKProbabilityTangentLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂
          hlam hbasePos hbaseSum hbaseFixed :
        SixNodeCubicGcdPositiveRootKSource →L[ℝ]
          SixNodeProbabilityTangent) 0 := by
  have hinverse := hasFDerivAt_sixNodePositivePKCoordinateInverse
    hlam hbasePos hbaseSum hbaseFixed
  have hinverse' : HasFDerivAt
      (sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
        hlam hbasePos hbaseSum hbaseFixed)
      ((sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
        hlam hbasePos hbaseSum hbaseFixed).symm :
          SixNodePositivePKCoordinateSpace →L[ℝ]
            SixNodeProbabilityTangent)
      (d.positiveRootKStateMap 0) := by
    simpa only [d.positiveRootKStateMap_zero] using hinverse
  have hstate := d.hasFDerivAt_positiveRootKStateMap
    hr₀r₁ hr₀r₂ hr₁r₂
  have hcomp := hinverse'.comp (f := d.positiveRootKStateMap) 0 hstate
  change HasFDerivAt
    (fun p ↦ sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
      hlam hbasePos hbaseSum hbaseFixed (d.positiveRootKStateMap p))
    (d.positiveRootKProbabilityTangentLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hlam hbasePos hbaseSum hbaseFixed :
      SixNodeCubicGcdPositiveRootKSource →L[ℝ]
        SixNodeProbabilityTangent) 0
  convert hcomp using 1 <;> rfl

/-- Lower returned-minus-current moving-normal increment pulled back to the
positive cubic-root/`K` weight chart. -/
def positiveRootKLowerMovingNormalIncrement
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicGcdPositiveRootKSource) : ℝ :=
  sixNodeActualWeightMovingLowerRootNormalReturn lam
        (d.positiveRootKWeightChart
          hlam hbasePos hbaseSum hbaseFixed p) -
    sixNodeCleanFactorCoordinateCurrentLowerNormal
      (sixNodeExplicitFactorCoordinates lam
        (d.positiveRootKWeightChart
          hlam hbasePos hbaseSum hbaseFixed p))

/-- Upper returned-minus-current moving-normal increment pulled back to the
positive cubic-root/`K` weight chart. -/
def positiveRootKUpperMovingNormalIncrement
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicGcdPositiveRootKSource) : ℝ :=
  sixNodeActualWeightMovingUpperRootNormalReturn lam
        (d.positiveRootKWeightChart
          hlam hbasePos hbaseSum hbaseFixed p) -
    sixNodeCleanFactorCoordinateCurrentUpperNormal
      (sixNodeExplicitFactorCoordinates lam
        (d.positiveRootKWeightChart
          hlam hbasePos hbaseSum hbaseFixed p))

/-- In the positive `(q,K)` chart, both moving-normal
increments have zero value and zero full first derivative at a positive
fixed-sheet base. -/
theorem positiveRootK_movingNormalIncrement_zeroJets
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    (d.positiveRootKLowerMovingNormalIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed 0 = 0 ∧
        HasFDerivAt
          (d.positiveRootKLowerMovingNormalIncrement
            lam base hlam hbasePos hbaseSum hbaseFixed)
          (0 : SixNodeCubicGcdPositiveRootKSource →L[ℝ] ℝ) 0) ∧
      (d.positiveRootKUpperMovingNormalIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed 0 = 0 ∧
        HasFDerivAt
          (d.positiveRootKUpperMovingNormalIncrement
            lam base hlam hbasePos hbaseSum hbaseFixed)
          (0 : SixNodeCubicGcdPositiveRootKSource →L[ℝ] ℝ) 0) := by
  let W := d.positiveRootKWeightChart
    hlam hbasePos hbaseSum hbaseFixed
  have hW : DifferentiableAt ℝ W 0 :=
    (d.positiveRootKWeightChart_contDiffAt_twelve
      hlam hbasePos hbaseSum hbaseFixed).differentiableAt (by norm_num)
  have hWbase : W 0 = base := by
    exact d.positiveRootKWeightChart_zero
      hlam hbasePos hbaseSum hbaseFixed
  have hWsum : (fun p ↦ ∑ i : Fin 6, W p i) =ᶠ[nhds 0]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [] with p
    exact d.sum_positiveRootKWeightChart
      hlam hbasePos hbaseSum hbaseFixed p
  let a := sixNodeExplicitFactorCoordinates lam base
  have ha0 : a.2.1 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam base).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have ha1 : a.2.1 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant a.2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant a.2.1 =
        (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, ha0, ha1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hjets := parameterized_positiveWeight_movingNormal_increment_zeroJets
    (W := W) (x := (0 : SixNodeCubicGcdPositiveRootKSource))
      hlam hbasePos hbaseSum hbaseFixed hdisc hW hWbase hWsum
  unfold positiveRootKLowerMovingNormalIncrement
    positiveRootKUpperMovingNormalIncrement
  simpa only [W] using hjets

end SixNodeCubicGcdSplitRootData

end

end ProofProject
