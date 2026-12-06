module

public import ProofProject.SixNodePositiveQuadraticGcdWeightChart
public import ProofProject.PrimaryNormalStraightening

@[expose] public section


/-!
# Positive quadratic-gcd preliminary horizontal chart

The positive crossed-root chart is naturally ordered as
`(((u,v),z), k)`, where `k` is the pair of centered recovered-quadratic
coefficients. The generic normal-crossing constructor uses the order
`((((k₀,k₁),u),v),z)`. This module gives the linear reordering and packages
the crossed-root tangent chart as a local inverse in those coordinates.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Reorder the positive crossed `(P,K)` source into the generic
normal-crossing coordinate convention. -/
noncomputable def sixNodePositiveQuadraticGcdHorizontalCoordEquiv :
    SixNodeQuadraticGcdPositiveCrossedKSource ≃L[ℝ]
      HorizontalNormalCrossingCoord ℝ :=
  ({
    toFun := fun p ↦
      ((((p.2 0, p.2 1), p.1.1.1), p.1.1.2), p.1.2)
    invFun := fun q ↦
      (((q.1.1.2, q.1.2), q.2), ![q.1.1.1.1, q.1.1.1.2])
    left_inv := by
      intro p
      rcases p with ⟨⟨⟨u, v⟩, z⟩, k⟩
      apply Prod.ext
      · rfl
      · funext j
        fin_cases j <;> rfl
    right_inv := by
      intro q
      rcases q with ⟨⟨⟨⟨k₀, k₁⟩, u⟩, v⟩, z⟩
      rfl
    map_add' := by
      intro p q
      ext <;> simp
    map_smul' := by
      intro c p
      ext <;> simp
  } : SixNodeQuadraticGcdPositiveCrossedKSource ≃ₗ[ℝ]
      HorizontalNormalCrossingCoord ℝ).toContinuousLinearEquiv

@[simp] theorem sixNodePositiveQuadraticGcdHorizontalCoordEquiv_apply
    (p : SixNodeQuadraticGcdPositiveCrossedKSource) :
    sixNodePositiveQuadraticGcdHorizontalCoordEquiv p =
      ((((p.2 0, p.2 1), p.1.1.1), p.1.1.2), p.1.2) := rfl

@[simp] theorem sixNodePositiveQuadraticGcdHorizontalCoordEquiv_symm_apply
    (q : HorizontalNormalCrossingCoord ℝ) :
    sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q =
      (((q.1.1.2, q.1.2), q.2), ![q.1.1.1.1, q.1.1.1.2]) := rfl

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- The positive crossed-root parametrization, reordered as the inverse of
the generic preliminary normal-crossing chart. -/
noncomputable def positiveHorizontalPreInverse
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    HorizontalNormalCrossingCoord ℝ → SixNodeProbabilityTangent :=
  fun q ↦ d.positiveCrossedKProbabilityTangentChart
    hlam hbasePos hbaseSum hbaseFixed
      (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q)

@[simp] theorem positiveHorizontalPreInverse_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    d.positiveHorizontalPreInverse
      hlam hbasePos hbaseSum hbaseFixed 0 = 0 := by
  change d.positiveCrossedKProbabilityTangentChart
    hlam hbasePos hbaseSum hbaseFixed
      (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm 0) = 0
  rw [map_zero]
  exact d.positiveCrossedKProbabilityTangentChart_zero
    hlam hbasePos hbaseSum hbaseFixed

/-- Invertible first jet of the reordered inverse chart. -/
noncomputable def positiveHorizontalPreInverseLinearEquiv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    HorizontalNormalCrossingCoord ℝ ≃L[ℝ] SixNodeProbabilityTangent :=
  sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm.trans
    (d.positiveCrossedKProbabilityTangentLinearEquiv
      hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed)

theorem hasFDerivAt_positiveHorizontalPreInverse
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
      (d.positiveHorizontalPreInverse
        hlam hbasePos hbaseSum hbaseFixed)
      (d.positiveHorizontalPreInverseLinearEquiv
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed :
          HorizontalNormalCrossingCoord ℝ →L[ℝ]
            SixNodeProbabilityTangent) 0 := by
  have hinner : HasFDerivAt
      (fun q : HorizontalNormalCrossingCoord ℝ ↦
        sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q)
      (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm :
        HorizontalNormalCrossingCoord ℝ →L[ℝ]
          SixNodeQuadraticGcdPositiveCrossedKSource) 0 :=
    sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm.hasFDerivAt
  have houter := d.hasFDerivAt_positiveCrossedKProbabilityTangentChart
    hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed
  have houter' : HasFDerivAt
      (d.positiveCrossedKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed)
      (d.positiveCrossedKProbabilityTangentLinearEquiv
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed :
          SixNodeQuadraticGcdPositiveCrossedKSource →L[ℝ]
            SixNodeProbabilityTangent)
      (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm 0) := by
    simpa only [map_zero] using houter
  have hcomp := houter'.comp
    (f := fun q : HorizontalNormalCrossingCoord ℝ ↦
      sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q) 0 hinner
  change HasFDerivAt
    (fun q ↦ d.positiveCrossedKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed
        (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q)) _ 0
  exact hcomp

theorem positiveHorizontalPreInverse_contDiffAt_twelve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.positiveHorizontalPreInverse
        hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have houter : ContDiffAt ℝ 12
      (d.positiveCrossedKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed)
      (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm 0) := by
    simpa only [map_zero] using
      (d.positiveCrossedKProbabilityTangentChart_contDiffAt_twelve
        hlam hbasePos hbaseSum hbaseFixed)
  exact houter.comp
    (f := fun q : HorizontalNormalCrossingCoord ℝ ↦
      sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q) 0
    sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm.contDiff.contDiffAt

/-- The chosen total local inverse of the positive crossed-root
parametrization. -/
noncomputable def positiveHorizontalPreChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeProbabilityTangent → HorizontalNormalCrossingCoord ℝ :=
  (d.positiveHorizontalPreInverse_contDiffAt_twelve
      hlam hbasePos hbaseSum hbaseFixed).localInverse
    (d.hasFDerivAt_positiveHorizontalPreInverse
      hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed) (by norm_num)

@[simp] theorem positiveHorizontalPreChart_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
      hlam hbasePos hbaseSum hbaseFixed 0 = 0 := by
  have h := (d.positiveHorizontalPreInverse_contDiffAt_twelve
    hlam hbasePos hbaseSum hbaseFixed).localInverse_apply_image
      (d.hasFDerivAt_positiveHorizontalPreInverse
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed) (by norm_num)
  simpa only [positiveHorizontalPreChart,
    d.positiveHorizontalPreInverse_zero hlam hbasePos hbaseSum hbaseFixed]
      using h

theorem positiveHorizontalPreChart_contDiffAt_eight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 8
      (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have h := (d.positiveHorizontalPreInverse_contDiffAt_twelve
    hlam hbasePos hbaseSum hbaseFixed).to_localInverse
      (d.hasFDerivAt_positiveHorizontalPreInverse
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed) (by norm_num)
  have h8 := h.of_le (by norm_num : (8 : WithTop ℕ∞) ≤ 12)
  simpa only [positiveHorizontalPreChart,
    d.positiveHorizontalPreInverse_zero hlam hbasePos hbaseSum hbaseFixed]
      using h8

theorem hasFDerivAt_positiveHorizontalPreChart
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
      (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hbasePos hbaseSum hbaseFixed)
      ((d.positiveHorizontalPreInverseLinearEquiv
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed).symm :
          SixNodeProbabilityTangent →L[ℝ]
            HorizontalNormalCrossingCoord ℝ) 0 := by
  have hstrict := (d.positiveHorizontalPreInverse_contDiffAt_twelve
    hlam hbasePos hbaseSum hbaseFixed).hasStrictFDerivAt'
      (d.hasFDerivAt_positiveHorizontalPreInverse
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed) (by norm_num)
  have hinv := hstrict.to_localInverse.hasFDerivAt
  change HasFDerivAt
    (hstrict.localInverse
      (d.positiveHorizontalPreInverse
        hlam hbasePos hbaseSum hbaseFixed)
      (d.positiveHorizontalPreInverseLinearEquiv
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed) 0)
    ((d.positiveHorizontalPreInverseLinearEquiv
      hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed).symm :
        SixNodeProbabilityTangent →L[ℝ]
          HorizontalNormalCrossingCoord ℝ) 0
  simpa only [d.positiveHorizontalPreInverse_zero
    hlam hbasePos hbaseSum hbaseFixed] using hinv

theorem eventually_positiveHorizontalPreChart_preInverse
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ q : HorizontalNormalCrossingCoord ℝ in nhds 0,
      d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
          hlam hbasePos hbaseSum hbaseFixed
          (d.positiveHorizontalPreInverse
            hlam hbasePos hbaseSum hbaseFixed q) = q := by
  have hstrict := (d.positiveHorizontalPreInverse_contDiffAt_twelve
    hlam hbasePos hbaseSum hbaseFixed).hasStrictFDerivAt'
      (d.hasFDerivAt_positiveHorizontalPreInverse
        hr₀r₁ hr₀a hr₁a hlam hbasePos hbaseSum hbaseFixed) (by norm_num)
  simpa only [positiveHorizontalPreChart, ContDiffAt.localInverse] using
    hstrict.eventually_left_inverse

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
