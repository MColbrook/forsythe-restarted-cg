module

public import ProofProject.SixNodeCubicGcdPositiveRootChart
public import ProofProject.SixNodePositivePKStateChartInverse
public import ProofProject.SixNodePositiveWeightMovingNormalJets

@[expose] public section


/-!
# Positive `(K,q)` weight chart at a cubic-gcd collision

The three signed Morse-root parameters determine the incoming cubic, while
the two recovered-quadratic coefficients remain free. Their product map
has an invertible first jet. Composing it with the collision-safe `(P,K)`
inverse produces an five-dimensional probability-weight chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Three positive signed roots followed by the two free monic-quadratic
coefficients. -/
abbrev SixNodeCubicGcdPositiveRootKSource :=
  (Fin 3 → ℝ) × (Fin 2 → ℝ)

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Centered incoming-cubic coefficients together with the unchanged free
quadratic coefficients. -/
def positiveRootKStateMap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    SixNodeCubicGcdPositiveRootKSource →
      SixNodePositivePKCoordinateSpace :=
  fun p ↦ (d.positiveCubicCoefficientMap p.1, p.2)

@[simp]
theorem positiveRootKStateMap_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.positiveRootKStateMap 0 = 0 := by
  simp [positiveRootKStateMap]

/-- The block-diagonal first jet of the `(q,K)` coefficient map. -/
noncomputable def positiveRootKStateLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    SixNodeCubicGcdPositiveRootKSource ≃L[ℝ]
      SixNodePositivePKCoordinateSpace :=
  (d.positiveCubicCoefficientLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂).prodCongr
    (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ))

theorem hasFDerivAt_positiveRootKStateMap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    HasFDerivAt d.positiveRootKStateMap
      (d.positiveRootKStateLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
        SixNodeCubicGcdPositiveRootKSource →L[ℝ]
          SixNodePositivePKCoordinateSpace) 0 := by
  have hq : HasFDerivAt
      (fun p : SixNodeCubicGcdPositiveRootKSource ↦
        d.positiveCubicCoefficientMap p.1)
      (d.positiveCubicCoefficientFDeriv.comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) 0 :=
    d.hasFDerivAt_positiveCubicCoefficientMap.comp
      (f := fun p : SixNodeCubicGcdPositiveRootKSource ↦ p.1) 0
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).hasFDerivAt
  have hk : HasFDerivAt
      (fun p : SixNodeCubicGcdPositiveRootKSource ↦ p.2)
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)) 0 :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).hasFDerivAt
  have hpair := hq.prodMk hk
  have hlinear :
      (d.positiveRootKStateLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
          SixNodeCubicGcdPositiveRootKSource →L[ℝ]
            SixNodePositivePKCoordinateSpace) =
        (d.positiveCubicCoefficientFDeriv.comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).prod
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · change
        (d.positiveCubicCoefficientLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
          (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) p.1 =
            d.positiveCubicCoefficientFDeriv p.1
      rw [d.positiveCubicCoefficientLinearEquiv_coe]
    · rfl
  change HasFDerivAt
    (fun p : SixNodeCubicGcdPositiveRootKSource ↦
      (d.positiveCubicCoefficientMap p.1, p.2)) _ 0
  rw [hlinear]
  exact hpair

theorem positiveRootKStateMap_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ContDiffAt ℝ ⊤ d.positiveRootKStateMap 0 := by
  have hq : ContDiffAt ℝ ⊤
      (fun p : SixNodeCubicGcdPositiveRootKSource ↦
        d.positiveCubicCoefficientMap p.1) 0 :=
    d.positiveCubicCoefficientMap_contDiffAt.comp
      (f := fun p : SixNodeCubicGcdPositiveRootKSource ↦ p.1) 0 (by fun_prop)
  have hk : ContDiffAt ℝ ⊤
      (fun p : SixNodeCubicGcdPositiveRootKSource ↦ p.2) 0 := by
    fun_prop
  exact hq.prodMk hk

/-- The `(q,K)` parameters expressed in the affine probability tangent via
the collision-safe `(P,K)` inverse. -/
noncomputable def positiveRootKProbabilityTangentChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicGcdPositiveRootKSource) :
    SixNodeProbabilityTangent :=
  sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
    hlam hbasePos hbaseSum hbaseFixed (d.positiveRootKStateMap p)

@[simp]
theorem positiveRootKProbabilityTangentChart_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed 0 = 0 := by
  simp [positiveRootKProbabilityTangentChart]

theorem positiveRootKProbabilityTangentChart_contDiffAt_twelve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have hout := contDiffAt_sixNodePositivePKCoordinateInverse_twelve
    hlam hbasePos hbaseSum hbaseFixed
  have hout' : ContDiffAt ℝ 12
      (sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
        hlam hbasePos hbaseSum hbaseFixed)
      (d.positiveRootKStateMap 0) := by
    simpa only [d.positiveRootKStateMap_zero] using hout
  have hcomp := hout'.comp (f := d.positiveRootKStateMap) 0
    (d.positiveRootKStateMap_contDiffAt.of_le (by norm_num))
  change ContDiffAt ℝ 12
    (fun p ↦ sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
      hlam hbasePos hbaseSum hbaseFixed (d.positiveRootKStateMap p)) 0
  exact hcomp

/-- Reading centered `(P,K)` coordinates from the `(q,K)` tangent chart
recovers the prescribed state near the origin. -/
theorem eventually_positivePKCoordinateMap_positiveRootKProbabilityTangentChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeCubicGcdPositiveRootKSource in nhds 0,
      sixNodePositivePKCoordinateMap lam base
          (d.positiveRootKProbabilityTangentChart
            hlam hbasePos hbaseSum hbaseFixed p) =
        d.positiveRootKStateMap p := by
  have hright := eventually_sixNodePositivePKCoordinateMap_inverse
    hlam hbasePos hbaseSum hbaseFixed
  have htendsto : Tendsto d.positiveRootKStateMap (nhds 0) (nhds 0) := by
    simpa only [d.positiveRootKStateMap_zero] using
      d.positiveRootKStateMap_contDiffAt.continuousAt.tendsto
  simpa only [positiveRootKProbabilityTangentChart] using
    htendsto.eventually hright

/-- The corresponding actual probability weight. -/
noncomputable def positiveRootKWeightChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicGcdPositiveRootKSource) : Fin 6 → ℝ :=
  sixNodeProbabilityAffineChart base
    (d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed p)

@[simp]
theorem positiveRootKWeightChart_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    d.positiveRootKWeightChart
      hlam hbasePos hbaseSum hbaseFixed 0 = base := by
  simp [positiveRootKWeightChart]

theorem positiveRootKWeightChart_contDiffAt_twelve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.positiveRootKWeightChart
        hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have haff : ContDiffAt ℝ 12
      (sixNodeProbabilityAffineChart base)
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed 0) := by
    have hconst : ContDiffAt ℝ 12
        (fun _ : SixNodeProbabilityTangent ↦ base)
        (d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed 0) := contDiffAt_const
    have hsub : ContDiffAt ℝ 12
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ))
        (d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed 0) :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ 12
      (fun z : SixNodeProbabilityTangent ↦ base + z.1) _
    exact hconst.add hsub
  exact haff.comp 0
    (d.positiveRootKProbabilityTangentChart_contDiffAt_twelve
      hlam hbasePos hbaseSum hbaseFixed)

theorem sum_positiveRootKWeightChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicGcdPositiveRootKSource) :
    ∑ i : Fin 6,
      d.positiveRootKWeightChart
        hlam hbasePos hbaseSum hbaseFixed p i = 1 := by
  have hzsum : ∑ i : Fin 6,
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed p).1 i = 0 :=
    (d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed p).property
  simp only [positiveRootKWeightChart, sixNodeProbabilityAffineChart,
    Pi.add_apply, Finset.sum_add_distrib, hbaseSum, hzsum, add_zero]

end SixNodeCubicGcdSplitRootData

end

end ProofProject
