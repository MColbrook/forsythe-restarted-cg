module

public import ProofProject.SixNodeCompletionExceptionalCocycleRaw
public import ProofProject.SixNodeNeutralCocycleLobes

@[expose] public section


/-!
# Canonical coefficients for the two exceptional-face cocycles

At the upper face the fifth ordered completion node is omitted; at the
reflected lower face the second node is omitted. On every retained node we
use the ordinary six-node Lagrange cardinal, and the omitted cardinal is
replaced by its finite moving-gap logarithm. This is exactly the distinct
five-node reduction in the exceptional-face estimates, expressed without a new reindexing layer.

The coefficient signs, endpoint conventions and continuity reduce each case to
eventual nonnegativity of the corresponding two-block multiplier.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2000000

private theorem sixNodeStrictOrder_strictMono_exceptional
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu) : StrictMono mu := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · simpa using hord.1
  · simpa using hord.2.1
  · simpa using hord.2.2.1
  · simpa using hord.2.2.2.1
  · simpa using hord.2.2.2.2

theorem sixNodeStrictOrder_of_strictMono_exceptional
    {mu : Fin 6 → ℝ} (hmu : StrictMono mu) : SixNodeStrictOrder mu :=
  ⟨hmu (by decide), hmu (by decide), hmu (by decide),
    hmu (by decide), hmu (by decide)⟩

/-- Retained upper-face Lagrange coefficients; ordered node `4` is the
deleted upper root. -/
def sixNodeUpperExceptionalBeta
    (mu : Fin 6 → ℝ) (h : ℝ) (i : Fin 6) : ℝ :=
  if i = 4 then 0 else sixNodeLagrangeCoeff mu h i

/-- The deleted upper-face coefficient, retained only in the bounded
moving-gap correction. -/
def sixNodeUpperExceptionalBetaAlpha
    (mu : Fin 6 → ℝ) (h : ℝ) : ℝ :=
  sixNodeLagrangeCoeff mu h 4

/-- Finite correction after deleting the upper root `mu 4`. -/
def sixNodeUpperExceptionalCorrection
    (mu : Fin 6 → ℝ) (h t : ℝ) : ℝ :=
  sixNodeUpperExceptionalBetaAlpha mu h * Real.log |mu 4 - t|

/-- Retained lower-face coefficients; ordered node `1` is deleted. -/
def sixNodeLowerExceptionalBeta
    (mu : Fin 6 → ℝ) (h : ℝ) (i : Fin 6) : ℝ :=
  if i = 1 then 0 else sixNodeLagrangeCoeff mu h i

/-- Deleted lower-face coefficient. -/
def sixNodeLowerExceptionalBetaAlpha
    (mu : Fin 6 → ℝ) (h : ℝ) : ℝ :=
  sixNodeLagrangeCoeff mu h 1

/-- Reflected finite moving-gap correction. -/
def sixNodeLowerExceptionalCorrection
    (mu : Fin 6 → ℝ) (h t : ℝ) : ℝ :=
  sixNodeLowerExceptionalBetaAlpha mu h * Real.log |mu 1 - t|

@[simp] theorem sixNodeUpperExceptionalBeta_omitted
    (mu : Fin 6 → ℝ) (h : ℝ) :
    sixNodeUpperExceptionalBeta mu h 4 = 0 := by
  simp [sixNodeUpperExceptionalBeta]

@[simp] theorem sixNodeLowerExceptionalBeta_omitted
    (mu : Fin 6 → ℝ) (h : ℝ) :
    sixNodeLowerExceptionalBeta mu h 1 = 0 := by
  simp [sixNodeLowerExceptionalBeta]

/-- The sole possible nonselected lower-root zero has positive coefficient
for a left-lobe neutral node. -/
theorem sixNodeUpperExceptionalBeta_pos_at_nonselected_lower_zero
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {h : ℝ} (hh : h ∈ Ioo (mu 0) (mu 1)) :
    ∀ i : Fin 6,
      mu i ∈ Icc (mu 1) (mu 2) → mu i ≠ mu 2 →
        0 < sixNodeUpperExceptionalBeta mu h i := by
  have hmono : StrictMono mu :=
    sixNodeStrictOrder_strictMono_exceptional hord
  have hbetaOne : 0 < sixNodeLagrangeCoeff mu h 1 := by
    have hD := sixNodeNodalPolynomial_neg_on_leftLobe hord hh
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 1 (ne_of_lt hh.2)]
    have hc := sixNodeNodalWeight_one_pos hord
    have hx : (h - mu 1)⁻¹ < 0 :=
      inv_lt_zero.mpr (sub_neg.mpr hh.2)
    exact mul_pos_of_neg_of_neg hD (mul_neg_of_pos_of_neg hc hx)
  intro i hi hne
  have hlo : (1 : Fin 6) ≤ i := by
    apply le_of_not_gt
    intro hil
    exact (not_lt_of_ge hi.1) (hmono hil)
  have hhi : i ≤ (2 : Fin 6) := by
    apply le_of_not_gt
    intro hli
    exact (not_lt_of_ge hi.2) (hmono hli)
  have hneTwo : i ≠ (2 : Fin 6) := by
    intro hieq
    exact hne (by rw [hieq])
  have hi : i = (1 : Fin 6) := by omega
  subst i
  simpa [sixNodeUpperExceptionalBeta] using hbetaOne

/-- Reflected coefficient sign at the only nonselected upper-root zero. -/
theorem sixNodeLowerExceptionalBeta_pos_at_nonselected_upper_zero
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {h : ℝ} (hh : h ∈ Ioo (mu 4) (mu 5)) :
    ∀ i : Fin 6,
      mu i ∈ Icc (mu 3) (mu 4) → mu i ≠ mu 3 →
        0 < sixNodeLowerExceptionalBeta mu h i := by
  have hmono : StrictMono mu :=
    sixNodeStrictOrder_strictMono_exceptional hord
  have hbetaFour : 0 < sixNodeLagrangeCoeff mu h 4 := by
    have hD := sixNodeNodalPolynomial_neg_on_rightLobe hord hh
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 4 (ne_of_gt hh.1)]
    have hc := sixNodeNodalWeight_four_neg hord
    have hx : 0 < (h - mu 4)⁻¹ :=
      inv_pos.mpr (sub_pos.mpr hh.1)
    exact mul_pos_of_neg_of_neg hD (mul_neg_of_neg_of_pos hc hx)
  intro i hi hne
  have hlo : (3 : Fin 6) ≤ i := by
    apply le_of_not_gt
    intro hil
    exact (not_lt_of_ge hi.1) (hmono hil)
  have hhi : i ≤ (4 : Fin 6) := by
    apply le_of_not_gt
    intro hli
    exact (not_lt_of_ge hi.2) (hmono hli)
  have hneThree : i ≠ (3 : Fin 6) := by
    intro hieq
    exact hne (by rw [hieq])
  have hi : i = (4 : Fin 6) := by omega
  subst i
  simpa [sixNodeLowerExceptionalBeta] using hbetaFour

theorem continuousAt_sixNodeUpperExceptionalCorrection
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu) (h t : ℝ)
    (ht : t ∈ Icc (mu 1) (mu 2)) :
    ContinuousAt (sixNodeUpperExceptionalCorrection mu h) t := by
  have hne : mu 4 - t ≠ 0 := by
    have ht4 : t < mu 4 :=
      ht.2.trans_lt
        (sixNodeStrictOrder_strictMono_exceptional hord
          (show (2 : Fin 6) < 4 by decide))
    exact sub_ne_zero.mpr ht4.ne'
  unfold sixNodeUpperExceptionalCorrection
  exact continuousAt_const.mul
    ((continuousAt_const.sub continuousAt_id).abs.log
      (abs_ne_zero.mpr hne))

theorem continuousAt_sixNodeLowerExceptionalCorrection
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu) (h t : ℝ)
    (ht : t ∈ Icc (mu 3) (mu 4)) :
    ContinuousAt (sixNodeLowerExceptionalCorrection mu h) t := by
  have hne : mu 1 - t ≠ 0 := by
    have h1t : mu 1 < t :=
      (sixNodeStrictOrder_strictMono_exceptional hord
        (show (1 : Fin 6) < 3 by decide)).trans_le ht.1
    exact sub_ne_zero.mpr h1t.ne
  unfold sixNodeLowerExceptionalCorrection
  exact continuousAt_const.mul
    ((continuousAt_const.sub continuousAt_id).abs.log
      (abs_ne_zero.mpr hne))

/-- The exact remaining upper-face analytic assertion. -/
def SixNodeUpperExceptionalRawMultiplierNonnegative
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeUpperExceptionalBeta mu (lam external)
  let correction := sixNodeUpperExceptionalCorrection mu (lam external)
  ∀ᶠ n in atTop,
    0 ≤
      2 * Real.log
        |threeStepTwoBlockMultiplier lam
          (y (2 * (N + n))) (y (2 * (N + n) + 1)) (lam external)| +
      2 * ∑ i : Fin 6, beta i * Real.log
        |threeStepTwoBlockMultiplier lam
          (y (2 * (N + n))) (y (2 * (N + n) + 1))
          (lam (orderedSpectralIndexEquiv
            lam hlam data.completion hcard i))| +
      (correction (rho (n + 1)) - correction (rho n))

/-- Reflected exact analytic assertion. -/
def SixNodeLowerExceptionalRawMultiplierNonnegative
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeLowerExceptionalBeta mu (lam external)
  let correction := sixNodeLowerExceptionalCorrection mu (lam external)
  ∀ᶠ n in atTop,
    0 ≤
      2 * Real.log
        |threeStepTwoBlockMultiplier lam
          (y (2 * (N + n))) (y (2 * (N + n) + 1)) (lam external)| +
      2 * ∑ i : Fin 6, beta i * Real.log
        |threeStepTwoBlockMultiplier lam
          (y (2 * (N + n))) (y (2 * (N + n) + 1))
          (lam (orderedSpectralIndexEquiv
            lam hlam data.completion hcard i))| +
      (correction (sigma (n + 1)) - correction (sigma n))

/-- Canonical upper exceptional witness from a raw multiplier lower bound
with an arbitrary summable error. This is the natural interface:
summable completion/retraction or chart-comparison errors need not be forced
to vanish pointwise. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_canonicalRawLowerBound
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (rawError : ℕ → ℝ) (hrawError : Summable rawError)
    (hraw :
      let mu := orderedCompletionSpectrum hlam data hcard
      let beta := sixNodeUpperExceptionalBeta mu (lam external)
      let correction := sixNodeUpperExceptionalCorrection mu (lam external)
      ∀ᶠ n in atTop,
        -rawError n ≤
          2 * Real.log
            |threeStepTwoBlockMultiplier lam
              (y (2 * (N + n))) (y (2 * (N + n) + 1)) (lam external)| +
          2 * ∑ i : Fin 6, beta i * Real.log
            |threeStepTwoBlockMultiplier lam
              (y (2 * (N + n))) (y (2 * (N + n) + 1))
              (lam (orderedSpectralIndexEquiv
                lam hlam data.completion hcard i))| +
          (correction (rho (n + 1)) - correction (rho n))) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeUpperExceptionalBeta mu (lam external)
  let correction := sixNodeUpperExceptionalCorrection mu (lam external)
  have hord : SixNodeStrictOrder mu := by
    exact sixNodeStrictOrder_of_strictMono_exceptional
      (orderedCompletionSpectrum_strictMono hlam data hcard)
  refine sixNodeUpperExceptionalSummableCocycleWitness_of_rawMultiplier
    hlam hblock hnonzero data hcard N rho external beta
      (sixNodeUpperExceptionalBeta_omitted mu (lam external)) rho ?_
      correction ?_ ?_ rawError hrawError ?_
  · simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  · intro t ht
    exact continuousAt_sixNodeUpperExceptionalCorrection
      hord (lam external) t ht
  · exact sixNodeUpperExceptionalBeta_pos_at_nonselected_lower_zero
      hord hexternal
  · simpa [mu, beta, correction] using hraw

/-- Reflected canonical lower witness with an arbitrary summable raw error. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_canonicalRawLowerBound
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    (rawError : ℕ → ℝ) (hrawError : Summable rawError)
    (hraw :
      let mu := orderedCompletionSpectrum hlam data hcard
      let beta := sixNodeLowerExceptionalBeta mu (lam external)
      let correction := sixNodeLowerExceptionalCorrection mu (lam external)
      ∀ᶠ n in atTop,
        -rawError n ≤
          2 * Real.log
            |threeStepTwoBlockMultiplier lam
              (y (2 * (N + n))) (y (2 * (N + n) + 1)) (lam external)| +
          2 * ∑ i : Fin 6, beta i * Real.log
            |threeStepTwoBlockMultiplier lam
              (y (2 * (N + n))) (y (2 * (N + n) + 1))
              (lam (orderedSpectralIndexEquiv
                lam hlam data.completion hcard i))| +
          (correction (sigma (n + 1)) - correction (sigma n))) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam data hcard N sigma external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeLowerExceptionalBeta mu (lam external)
  let correction := sixNodeLowerExceptionalCorrection mu (lam external)
  have hord : SixNodeStrictOrder mu := by
    exact sixNodeStrictOrder_of_strictMono_exceptional
      (orderedCompletionSpectrum_strictMono hlam data hcard)
  refine sixNodeLowerExceptionalSummableCocycleWitness_of_rawMultiplier
    hlam hblock hnonzero data hcard N sigma external beta
      (sixNodeLowerExceptionalBeta_omitted mu (lam external)) sigma ?_
      correction ?_ ?_ rawError hrawError ?_
  · simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  · intro t ht
    exact continuousAt_sixNodeLowerExceptionalCorrection
      hord (lam external) t ht
  · exact sixNodeLowerExceptionalBeta_pos_at_nonselected_upper_zero
      hord hexternal
  · simpa [mu, beta, correction] using hraw

/-- Canonical upper witness: after this theorem the whole face is
reduced to `SixNodeUpperExceptionalRawMultiplierNonnegative`. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_canonicalRawMultiplier
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (hraw : SixNodeUpperExceptionalRawMultiplierNonnegative
      hlam data hcard N rho external) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeUpperExceptionalBeta mu (lam external)
  let correction := sixNodeUpperExceptionalCorrection mu (lam external)
  have hord : SixNodeStrictOrder mu := by
    exact sixNodeStrictOrder_of_strictMono_exceptional
      (orderedCompletionSpectrum_strictMono hlam data hcard)
  refine sixNodeUpperExceptionalSummableCocycleWitness_of_rawMultiplier
    hlam hblock hnonzero data hcard N rho external beta
      (sixNodeUpperExceptionalBeta_omitted mu (lam external)) rho ?_
      correction ?_ ?_ (fun _ ↦ 0) summable_zero ?_
  · simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  · intro t ht
    exact continuousAt_sixNodeUpperExceptionalCorrection
      hord (lam external) t ht
  · exact sixNodeUpperExceptionalBeta_pos_at_nonselected_lower_zero
      hord hexternal
  · simpa [SixNodeUpperExceptionalRawMultiplierNonnegative,
      mu, beta, correction] using hraw

/-- Canonical reflected witness. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_canonicalRawMultiplier
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    (hraw : SixNodeLowerExceptionalRawMultiplierNonnegative
      hlam data hcard N sigma external) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam data hcard N sigma external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeLowerExceptionalBeta mu (lam external)
  let correction := sixNodeLowerExceptionalCorrection mu (lam external)
  have hord : SixNodeStrictOrder mu := by
    exact sixNodeStrictOrder_of_strictMono_exceptional
      (orderedCompletionSpectrum_strictMono hlam data hcard)
  refine sixNodeLowerExceptionalSummableCocycleWitness_of_rawMultiplier
    hlam hblock hnonzero data hcard N sigma external beta
      (sixNodeLowerExceptionalBeta_omitted mu (lam external)) sigma ?_
      correction ?_ ?_ (fun _ ↦ 0) summable_zero ?_
  · simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  · intro t ht
    exact continuousAt_sixNodeLowerExceptionalCorrection
      hord (lam external) t ht
  · exact sixNodeLowerExceptionalBeta_pos_at_nonselected_upper_zero
      hord hexternal
  · simpa [SixNodeLowerExceptionalRawMultiplierNonnegative,
      mu, beta, correction] using hraw

end

end ProofProject
