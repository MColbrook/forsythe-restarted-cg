module

public import ProofProject.SixNodeCompletionJointSignedFaceControl
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section


/-!
# Compact bounds for promoted six-node signed-face coefficients

This module contains only the compactness half of the signed-face argument.
It does not choose polynomial quotients pointwise: a quotient
family must first be supplied as an continuous function on the common
compact tube. Compactness then gives one bound for all of its lower and
upper evaluations.

The separation is important for the actual six-node chart. Polynomial
division proves existence at each parameter, but continuity of a
`Classical.choose` family does not follow from that existence. The theorem
below therefore takes continuous quotient evaluations, which is exactly the
output an analytic signed-amplitude realization has to provide.
-/

namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 800000

/-- Four continuous scalar functions on a compact set admit one common
absolute bound.  The conclusion is arranged so that lower/upper primary and
transverse signed-face coefficients can share the same constant. -/
theorem exists_common_abs_bound_four_continuousOn_of_isCompact
    {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {f₁ f₂ f₃ f₄ : X → ℝ}
    (hf₁ : ContinuousOn f₁ K) (hf₂ : ContinuousOn f₂ K)
    (hf₃ : ContinuousOn f₃ K) (hf₄ : ContinuousOn f₄ K) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ x ∈ K, |f₁ x| ≤ B) ∧
      (∀ x ∈ K, |f₂ x| ≤ B) ∧
      (∀ x ∈ K, |f₃ x| ≤ B) ∧
      ∀ x ∈ K, |f₄ x| ≤ B := by
  let total : X → ℝ := fun x ↦
    |f₁ x| + |f₂ x| + |f₃ x| + |f₄ x|
  have htotal : ContinuousOn total K :=
    ((hf₁.abs.add hf₂.abs).add hf₃.abs).add hf₄.abs
  obtain ⟨M, hM⟩ := hK.bddAbove_image htotal
  refine ⟨max 0 M, le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have htop : total x ≤ M := hM (mem_image_of_mem total hx)
    have hsingle : |f₁ x| ≤ total x := by
      dsimp only [total]
      linarith [abs_nonneg (f₂ x), abs_nonneg (f₃ x), abs_nonneg (f₄ x)]
    exact hsingle.trans (htop.trans (le_max_right _ _))
  · intro x hx
    have htop : total x ≤ M := hM (mem_image_of_mem total hx)
    have hsingle : |f₂ x| ≤ total x := by
      dsimp only [total]
      linarith [abs_nonneg (f₁ x), abs_nonneg (f₃ x), abs_nonneg (f₄ x)]
    exact hsingle.trans (htop.trans (le_max_right _ _))
  · intro x hx
    have htop : total x ≤ M := hM (mem_image_of_mem total hx)
    have hsingle : |f₃ x| ≤ total x := by
      dsimp only [total]
      linarith [abs_nonneg (f₁ x), abs_nonneg (f₂ x), abs_nonneg (f₄ x)]
    exact hsingle.trans (htop.trans (le_max_right _ _))
  · intro x hx
    have htop : total x ≤ M := hM (mem_image_of_mem total hx)
    have hsingle : |f₄ x| ≤ total x := by
      dsimp only [total]
      linarith [abs_nonneg (f₁ x), abs_nonneg (f₂ x), abs_nonneg (f₃ x)]
    exact hsingle.trans (htop.trans (le_max_right _ _))

/-- Two continuous transverse quotient coefficients on a compact set admit
the common bound used by the lower and upper signed-face remainders. -/
theorem exists_common_abs_bound_two_continuousOn_of_isCompact
    {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {f g : X → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ x ∈ K, |f x| ≤ B) ∧
      ∀ x ∈ K, |g x| ≤ B := by
  obtain ⟨B, hB, hfB, hgB, -, -⟩ :=
    exists_common_abs_bound_four_continuousOn_of_isCompact hK
      hf hg
      (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℝ)) K)
      (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : ℝ)) K)
  exact ⟨B, hB, hfB, hgB⟩

/-- A compact base times a closed tangent ball is compact in a proper
finite-dimensional tangent space. -/
theorem isCompact_prod_closedBall
    {B E : Type*} [TopologicalSpace B] [PseudoMetricSpace E]
    [ProperSpace E]
    {K : Set B} (hK : IsCompact K) (z₀ : E) (r : ℝ) :
    IsCompact (K ×ˢ Metric.closedBall z₀ r) :=
  hK.prod (isCompact_closedBall z₀ r)

/-- Compact-tube specialization of the common four-function bound. -/
theorem exists_common_abs_bound_four_on_closedBall_of_isCompact
    {B E : Type*} [TopologicalSpace B] [PseudoMetricSpace E]
    [ProperSpace E]
    {K : Set B} (hK : IsCompact K) (z₀ : E) (r : ℝ)
    {f₁ f₂ f₃ f₄ : B × E → ℝ}
    (hf₁ : ContinuousOn f₁ (K ×ˢ Metric.closedBall z₀ r))
    (hf₂ : ContinuousOn f₂ (K ×ˢ Metric.closedBall z₀ r))
    (hf₃ : ContinuousOn f₃ (K ×ˢ Metric.closedBall z₀ r))
    (hf₄ : ContinuousOn f₄ (K ×ˢ Metric.closedBall z₀ r)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ b ∈ K, ∀ z ∈ Metric.closedBall z₀ r, |f₁ (b, z)| ≤ C) ∧
      (∀ b ∈ K, ∀ z ∈ Metric.closedBall z₀ r, |f₂ (b, z)| ≤ C) ∧
      (∀ b ∈ K, ∀ z ∈ Metric.closedBall z₀ r, |f₃ (b, z)| ≤ C) ∧
      ∀ b ∈ K, ∀ z ∈ Metric.closedBall z₀ r, |f₄ (b, z)| ≤ C := by
  obtain ⟨C, hC, h₁, h₂, h₃, h₄⟩ :=
    exists_common_abs_bound_four_continuousOn_of_isCompact
      (isCompact_prod_closedBall hK z₀ r) hf₁ hf₂ hf₃ hf₄
  exact ⟨C, hC,
    fun b hb z hz ↦ h₁ (b, z) ⟨hb, hz⟩,
    fun b hb z hz ↦ h₂ (b, z) ⟨hb, hz⟩,
    fun b hb z hz ↦ h₃ (b, z) ⟨hb, hz⟩,
    fun b hb z hz ↦ h₄ (b, z) ⟨hb, hz⟩⟩

namespace SixNodePseudoOrbitFactorSequenceData
namespace JointSignedFacePolynomialPresentation

/-- Turn continuous lower/upper transverse quotient functions on a
compact parameter set into the exact `UniformCoefficientBounds` consumed by
the signed-face promotion theorem. Primary-coefficient persistence is kept
separate: it is a zero-section first-jet/continuity statement, whereas the
common transverse bound is pure compactness.

The two identification hypotheses prevent the unsound shortcut of bounding
an arbitrary pointwise choice of polynomial quotient. -/
theorem uniformCoefficientBounds_of_compact_continuousTransverse
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    {presentation : JointSignedFacePolynomialPresentation}
    (promoted : PromotedFactors presentation)
    {K : Set X} (hK : IsCompact K) (point : ℕ → X)
    (hpoint : ∀ n, point n ∈ K)
    (lowerQ upperQ : X → ℝ)
    (hlowerQ : ContinuousOn lowerQ K)
    (hupperQ : ContinuousOn upperQ K)
    (hlowerIdentify : ∀ n,
      lowerTransverseEval data promoted n = lowerQ (point n))
    (hupperIdentify : ∀ n,
      upperTransverseEval data promoted n = upperQ (point n))
    (hlowerClose : ∀ n,
      |lowerPrimaryEval data promoted n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2)
    (hupperClose : ∀ n,
      |upperPrimaryEval data promoted n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) :
    UniformCoefficientBounds data base presentation promoted := by
  obtain ⟨B, hB, hlowerBound, hupperBound⟩ :=
    exists_common_abs_bound_two_continuousOn_of_isCompact
      hK hlowerQ hupperQ
  refine ⟨B, hB, ?_, ?_, hlowerClose, hupperClose⟩
  · intro n
    rw [hlowerIdentify n]
    exact hlowerBound (point n) (hpoint n)
  · intro n
    rw [hupperIdentify n]
    exact hupperBound (point n) (hpoint n)

end JointSignedFacePolynomialPresentation
end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
