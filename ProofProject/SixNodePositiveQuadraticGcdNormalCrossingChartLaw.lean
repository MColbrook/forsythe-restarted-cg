module

public import ProofProject.SixNodePositiveQuadraticGcdNormalCrossingCharts
public import ProofProject.SixNodePositiveQuadraticGcdSplitDistinct
public import ProofProject.SixNodePositiveProperCollisionAssembly

@[expose] public section


/-!
# Root-choice-free positive quadratic-gcd normal-crossing law

The strengthened split-root existence theorem supplies the distinctness
hypotheses needed by the two explicit charts.  This closes the sole geometric
input of the positive quadratic-gcd fixed-forward adapter.
-/

namespace ProofProject

noncomputable section

open Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 6000000

/-- The positive quadratic-gcd stratum has both horizontal normal-crossing
charts, with no roots included in its public hypotheses. -/
theorem proved_sixNodePositiveQuadraticGcdNormalCrossingChartLaw :
    SixNodePositiveQuadraticGcdNormalCrossingChartLaw := by
  intro lam base hord hbase hsum hfixed rho sigma hK hrho hsigma
    G A B hG hA hB hPA hQB hcoprime
  obtain ⟨r₀, r₁, a, b, split, hr₀r₁, hr₀a, hr₁a, hPzero, hQzero⟩ :=
    exists_sixNodeQuadraticGcdSplitRootData_of_positiveQuadraticGcd_distinct
      hord hbase hfixed hG hA hB hPA hQB hcoprime
  exact split.nonempty_positiveQuadraticGcd_horizontalNormalCrossingCharts
    hr₀r₁ hr₀a hr₁a hord hbase hsum hfixed hPzero hQzero hK hrho hsigma
      hG hA hB hPA hQB hcoprime

/-- The completed positive quadratic-gcd normal-crossing construction gives
the sequence fixed-forward law. -/
theorem proved_sixNodePositiveQuadraticGcdFixedForwardLaw :
    SixNodePositiveQuadraticGcdFixedForwardLaw :=
  sixNodePositiveQuadraticGcdFixedForwardLaw_of_normalCrossingCharts
    proved_sixNodePositiveQuadraticGcdNormalCrossingChartLaw

/-- The checked positive quadratic-GCD law, together with the already
completed linear-GCD branch, supplies the completion proper-collision
provider with no remaining local premise. -/
theorem proved_sixNodeCompletionPositiveProperCollisionFixedForwardProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionPositiveProperCollisionFixedForwardProvider
      hlam completion hcard :=
  sixNodeCompletionPositiveProperCollisionFixedForwardProvider_of_quadraticGcdLaw
    hlam hnonzero completion hcard
      proved_sixNodePositiveQuadraticGcdFixedForwardLaw

end

end ProofProject
