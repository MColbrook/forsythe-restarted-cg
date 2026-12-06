module

public import ProofProject.SixNodeQuadraticGcdCrossedCubicChartInverse
public import ProofProject.SixNodePositivePKStateChartInverse

@[expose] public section


/-!
# A positive crossed-root weight chart at a quadratic-gcd collision

The crossed Morse-root parameters give collision-safe coordinates for the
incoming cubic. Adjoining the two recovered-quadratic coefficients and
composing with the positive `(P,K)` inverse gives an five-dimensional
chart on the affine probability tangent, without any coprimality hypothesis.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- Three crossed incoming-cubic parameters followed by the two free
recovered-quadratic coefficients. -/
abbrev SixNodeQuadraticGcdPositiveCrossedKSource :=
  SixNodeQuadraticGcdCrossedCubicParameter × (Fin 2 → ℝ)

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- Centered crossed incoming-cubic coefficients together with unchanged
recovered-quadratic coefficients. -/
def positiveCrossedKStateMap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    SixNodeQuadraticGcdPositiveCrossedKSource →
      SixNodePositivePKCoordinateSpace :=
  fun p ↦
    (fun j ↦ d.crossedIncomingCoefficients p.1 j -
      d.crossedIncomingCoefficients 0 j, p.2)

@[simp] theorem positiveCrossedKStateMap_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.positiveCrossedKStateMap 0 = 0 := by
  ext j <;> simp [positiveCrossedKStateMap]

/-- The block-diagonal first jet of the crossed `(P,K)` state map. -/
noncomputable def positiveCrossedKStateLinearEquiv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    SixNodeQuadraticGcdPositiveCrossedKSource ≃L[ℝ]
      SixNodePositivePKCoordinateSpace :=
  (d.crossedIncomingCoefficientsLinearEquiv hr₀r₁ hr₀a hr₁a).prodCongr
    (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ))

theorem hasFDerivAt_positiveCrossedKStateMap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    HasFDerivAt d.positiveCrossedKStateMap
      (d.positiveCrossedKStateLinearEquiv hr₀r₁ hr₀a hr₁a :
        SixNodeQuadraticGcdPositiveCrossedKSource →L[ℝ]
          SixNodePositivePKCoordinateSpace) 0 := by
  have hcubic : HasFDerivAt
      (fun p : SixNodeQuadraticGcdPositiveCrossedKSource ↦
        d.crossedIncomingCoefficients p.1 -
          d.crossedIncomingCoefficients 0)
      (d.crossedIncomingCoefficientsFDeriv.comp
        (ContinuousLinearMap.fst ℝ
          SixNodeQuadraticGcdCrossedCubicParameter (Fin 2 → ℝ))) 0 := by
    exact (d.hasFDerivAt_crossedIncomingCoefficients.comp
      (f := fun p : SixNodeQuadraticGcdPositiveCrossedKSource ↦ p.1) 0
      (ContinuousLinearMap.fst ℝ
        SixNodeQuadraticGcdCrossedCubicParameter
          (Fin 2 → ℝ)).hasFDerivAt).sub_const _
  have hquadratic : HasFDerivAt
      (fun p : SixNodeQuadraticGcdPositiveCrossedKSource ↦ p.2)
      (ContinuousLinearMap.snd ℝ
        SixNodeQuadraticGcdCrossedCubicParameter (Fin 2 → ℝ)) 0 :=
    (ContinuousLinearMap.snd ℝ
      SixNodeQuadraticGcdCrossedCubicParameter
        (Fin 2 → ℝ)).hasFDerivAt
  have hpair := hcubic.prodMk hquadratic
  have hlinear :
      (d.positiveCrossedKStateLinearEquiv hr₀r₁ hr₀a hr₁a :
          SixNodeQuadraticGcdPositiveCrossedKSource →L[ℝ]
            SixNodePositivePKCoordinateSpace) =
        (d.crossedIncomingCoefficientsFDeriv.comp
            (ContinuousLinearMap.fst ℝ
              SixNodeQuadraticGcdCrossedCubicParameter
                (Fin 2 → ℝ))).prod
          (ContinuousLinearMap.snd ℝ
            SixNodeQuadraticGcdCrossedCubicParameter (Fin 2 → ℝ)) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · change
        (d.crossedIncomingCoefficientsLinearEquiv hr₀r₁ hr₀a hr₁a :
          SixNodeQuadraticGcdCrossedCubicParameter →L[ℝ]
            (Fin 3 → ℝ)) p.1 = d.crossedIncomingCoefficientsFDeriv p.1
      rw [d.crossedIncomingCoefficientsLinearEquiv_coe]
    · rfl
  change HasFDerivAt
    (fun p : SixNodeQuadraticGcdPositiveCrossedKSource ↦
      (d.crossedIncomingCoefficients p.1 -
        d.crossedIncomingCoefficients 0, p.2)) _ 0
  rw [hlinear]
  exact hpair

theorem positiveCrossedKStateMap_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    ContDiffAt ℝ ⊤ d.positiveCrossedKStateMap 0 := by
  have hcubic : ContDiffAt ℝ ⊤
      (fun p : SixNodeQuadraticGcdPositiveCrossedKSource ↦
        d.crossedIncomingCoefficients p.1 -
          d.crossedIncomingCoefficients 0) 0 := by
    exact (d.crossedIncomingCoefficients_contDiffAt.comp
      (f := fun p : SixNodeQuadraticGcdPositiveCrossedKSource ↦ p.1) 0
      (by fun_prop)).sub contDiffAt_const
  exact hcubic.prodMk (by fun_prop)

/-- The crossed `(P,K)` parameters expressed in the affine probability
tangent via the collision-safe positive `(P,K)` inverse. -/
noncomputable def positiveCrossedKProbabilityTangentChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeQuadraticGcdPositiveCrossedKSource →
      SixNodeProbabilityTangent :=
  fun p ↦ sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
    hlam hbasePos hbaseSum hbaseFixed (d.positiveCrossedKStateMap p)

@[simp] theorem positiveCrossedKProbabilityTangentChart_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    d.positiveCrossedKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed 0 = 0 := by
  simp [positiveCrossedKProbabilityTangentChart]

/-- The first jet of the positive crossed-root tangent chart. -/
noncomputable def positiveCrossedKProbabilityTangentLinearEquiv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeQuadraticGcdPositiveCrossedKSource ≃L[ℝ]
      SixNodeProbabilityTangent :=
  (d.positiveCrossedKStateLinearEquiv hr₀r₁ hr₀a hr₁a).trans
    (sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
      hlam hbasePos hbaseSum hbaseFixed).symm

theorem hasFDerivAt_positiveCrossedKProbabilityTangentChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (d.positiveCrossedKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed)
      (d.positiveCrossedKProbabilityTangentLinearEquiv
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed :
          SixNodeQuadraticGcdPositiveCrossedKSource →L[ℝ]
            SixNodeProbabilityTangent) 0 := by
  have hout := hasFDerivAt_sixNodePositivePKCoordinateInverse
    hlam hbasePos hbaseSum hbaseFixed
  have hout' : HasFDerivAt
      (sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
        hlam hbasePos hbaseSum hbaseFixed)
      ((sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
        hlam hbasePos hbaseSum hbaseFixed).symm :
          SixNodePositivePKCoordinateSpace →L[ℝ]
            SixNodeProbabilityTangent)
      (d.positiveCrossedKStateMap 0) := by
    simpa only [d.positiveCrossedKStateMap_zero] using hout
  have hcomp := hout'.comp 0
    (d.hasFDerivAt_positiveCrossedKStateMap hr₀r₁ hr₀a hr₁a)
  change HasFDerivAt
    (sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
        hlam hbasePos hbaseSum hbaseFixed ∘
      d.positiveCrossedKStateMap)
    (((sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
        hlam hbasePos hbaseSum hbaseFixed).symm :
          SixNodePositivePKCoordinateSpace →L[ℝ]
            SixNodeProbabilityTangent).comp
      (d.positiveCrossedKStateLinearEquiv hr₀r₁ hr₀a hr₁a :
        SixNodeQuadraticGcdPositiveCrossedKSource →L[ℝ]
          SixNodePositivePKCoordinateSpace)) 0
  exact hcomp

theorem positiveCrossedKProbabilityTangentChart_contDiffAt_twelve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.positiveCrossedKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have hout := contDiffAt_sixNodePositivePKCoordinateInverse_twelve
    hlam hbasePos hbaseSum hbaseFixed
  have hout' : ContDiffAt ℝ 12
      (sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
        hlam hbasePos hbaseSum hbaseFixed)
      (d.positiveCrossedKStateMap 0) := by
    simpa only [d.positiveCrossedKStateMap_zero] using hout
  exact hout'.comp 0 (d.positiveCrossedKStateMap_contDiffAt.of_le (by norm_num))

/-- Reading centered `(P,K)` coordinates from the crossed tangent chart
recovers the prescribed state near the origin. -/
theorem eventually_positivePKCoordinateMap_positiveCrossedKProbabilityTangentChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeQuadraticGcdPositiveCrossedKSource in nhds 0,
      sixNodePositivePKCoordinateMap lam base
          (d.positiveCrossedKProbabilityTangentChart
            hlam hbasePos hbaseSum hbaseFixed p) =
        d.positiveCrossedKStateMap p := by
  have hright := eventually_sixNodePositivePKCoordinateMap_inverse
    hlam hbasePos hbaseSum hbaseFixed
  have ht : Tendsto d.positiveCrossedKStateMap (nhds 0) (nhds 0) := by
    simpa only [d.positiveCrossedKStateMap_zero] using
      d.positiveCrossedKStateMap_contDiffAt.continuousAt.tendsto
  simpa only [positiveCrossedKProbabilityTangentChart] using
    ht.eventually hright

/-- The corresponding actual probability weight. -/
noncomputable def positiveCrossedKWeightChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeQuadraticGcdPositiveCrossedKSource) : Fin 6 → ℝ :=
  sixNodeProbabilityAffineChart base
    (d.positiveCrossedKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed p)

@[simp] theorem positiveCrossedKWeightChart_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    d.positiveCrossedKWeightChart
      hlam hbasePos hbaseSum hbaseFixed 0 = base := by
  simp [positiveCrossedKWeightChart]

theorem positiveCrossedKWeightChart_contDiffAt_twelve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.positiveCrossedKWeightChart
        hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have haff : ContDiffAt ℝ 12
      (sixNodeProbabilityAffineChart base)
      (d.positiveCrossedKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed 0) := by
    have hconst : ContDiffAt ℝ 12
        (fun _ : SixNodeProbabilityTangent ↦ base)
        (d.positiveCrossedKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed 0) := contDiffAt_const
    have hsub : ContDiffAt ℝ 12
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ))
        (d.positiveCrossedKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed 0) :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ 12
      (fun z : SixNodeProbabilityTangent ↦ base + z.1) _
    exact hconst.add hsub
  exact haff.comp 0
    (d.positiveCrossedKProbabilityTangentChart_contDiffAt_twelve
      hlam hbasePos hbaseSum hbaseFixed)

theorem sum_positiveCrossedKWeightChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeQuadraticGcdPositiveCrossedKSource) :
    ∑ i : Fin 6,
      d.positiveCrossedKWeightChart
        hlam hbasePos hbaseSum hbaseFixed p i = 1 := by
  have hz : ∑ i : Fin 6,
      (d.positiveCrossedKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed p).1 i = 0 :=
    (d.positiveCrossedKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed p).property
  simp only [positiveCrossedKWeightChart, sixNodeProbabilityAffineChart,
    Pi.add_apply, Finset.sum_add_distrib, hbaseSum, hz, add_zero]

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
