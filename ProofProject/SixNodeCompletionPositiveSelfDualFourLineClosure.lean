module

public import ProofProject.SixNodePositiveCubicGcdFixedForwardConditional
public import ProofProject.SixNodeCompletionSelfDualFixedForward

@[expose] public section


/-!
# Completion positive self-dual closure

This module gives the exact local residual left by the positive
cubic-gcd four-line construction and proves that this residual implies the
existing completion-level positive self-dual fixed-forward provider.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- The narrow positive-support residual after the explicit cubic-gcd
split and four-line ordinary-square construction. It asks only for a local
change from the two four-line generators to the current moving
normals and for positivity of the two transformed opposite coefficients. -/
def SixNodePositiveSelfDualCubicGcdFourLineClosureProvider : Prop :=
  ∀ {lam base : Fin 6 → ℝ},
    ∀ (hord : SixNodeStrictOrder lam),
    ∀ (hbasePos : ∀ i, 0 < base i),
    ∀ (hbaseSum : ∑ i : Fin 6, base i = 1),
    ∀ (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)),
    ∀ (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base),
    ∀ {rho sigma : ℝ},
    ∀ (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)),
    ∀ (hrs : rho < sigma),
    ∀ {r₀ r₁ r₂ : ℝ},
    ∀ (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂),
    ∀ (hr₀r₁ : r₀ ≠ r₁),
    ∀ (hr₀r₂ : r₀ ≠ r₂),
    ∀ (hr₁r₂ : r₁ ≠ r₂),
    ∀ (hPzero : split.positiveCubic 0 =
      sixNodeCanonicalCubic lam base),
    ∃ change : split.PositiveFourLineCurrentNormalGeneratorChangeData
        lam base hord.injective hbasePos hbaseSum hbaseFixed,
      change.HasPositiveOppositeCoefficients

/-- The narrow four-line closure supplies the completion-wide positive
self-dual fixed-forward provider.  Root separation, the cubic-gcd split,
the recovered-quadratic factorization, and pseudo-orbit simplex sums are all
obtained from the existing positive completion cluster data. -/
theorem
    sixNodeCompletionPositiveSelfDualFixedForwardProvider_of_cubicGcdFourLineClosure
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hclosure : SixNodePositiveSelfDualCubicGcdFourLineClosureProvider) :
    SixNodeCompletionPositiveSelfDualFixedForwardProvider
      hlam completion hcard := by
  intro N rhoSeq sigmaSeq rhoReturn sigmaReturn factorData base _hw
    cluster hbasePos hlimitSelf m hm
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by omega) (N + n)
  have hcubicSelf :
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) =
        sixNodeCanonicalCubic mu base := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hlimitSelf.symm
  have hPsign : SixNodeFixedSheetCubicSigns mu
      (sixNodeCanonicalCubic mu base) :=
    (sixNodeCanonicalFixedSheet_cubicSigns
      hord hbasePos cluster.fixedSheet).1
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, hPzero⟩ :=
    exists_sixNodeCubicGcdSplitRootData_of_positiveSelfDualFixedSheet
      hord hbasePos cluster.fixedSheet hcubicSelf hPsign
  have hr₀r₁lt : r₀ < r₁ :=
    hr₀.2.trans (hord.2.1.trans hr₁.1)
  have hr₁r₂lt : r₁ < r₂ :=
    hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
  have hr₀r₁ : r₀ ≠ r₁ := ne_of_lt hr₀r₁lt
  have hr₁r₂ : r₁ ≠ r₂ := ne_of_lt hr₁r₂lt
  have hr₀r₂ : r₀ ≠ r₂ := ne_of_lt (hr₀r₁lt.trans hr₁r₂lt)
  have hrs : cluster.lowerRoot < cluster.upperRoot :=
    cluster.lowerRoot_mem.2.trans_lt
      ((hmono (by decide)).trans_le cluster.upperRoot_mem.1)
  obtain ⟨change, hcurvature⟩ := hclosure hord hbasePos
    cluster.weight_sum cluster.fixedSheet hcubicSelf cluster.recovered_eq hrs
      split hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  exact
    SixNodeClusterSubsequenceFixedForwardData.nonempty_of_positiveSelfDualCubicGcd_of_fourLineClosure
      hord factorData (fun n ↦ (hwSimplex n).2) hbasePos
        cluster.weight_sum cluster.fixedSheet hcubicSelf
          cluster.recovered_eq hrs split hr₀r₁ hr₀r₂ hr₁r₂ hPzero
            change hcurvature hm

end

end ProofProject
