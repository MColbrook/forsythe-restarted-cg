module

public import ProofProject.FiveNodeCompletionIndividualCocycleCluster
public import ProofProject.FiveNodePairedNeutralCocycle

@[expose] public section


/-!
# Reduced analytic target for the individual five-node cocycle

The exact multiplier identity reduces multiplier expansion to finitely many
one-dimensional logarithms plus the moving-gap correction. This module
checks the logarithmic Taylor bookkeeping and the final domination.

The remaining restart-specific input is consequently the smallest useful
uniform assertion: on the selected compact pivot gap, the full increment
differs from

`-4 * x / H + 2 * D * e / H`

by at most `K * X^2`, while `c * X ≤ -x` and `0 ≤ D * e`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Exact normalized pre-Taylor identities -/

/-- One external log weight together with normalized retained-core log
weights. -/
def threeStepWeightedNormalizedLogCocycle
    (w : ι → ℝ) (external : ι) (S : Finset ι)
    (beta : ι → ℝ) : ℝ :=
  Real.log (w external) +
    ∑ i ∈ S, beta i * Real.log (faceRetraction S w i)

/-- Exact normalized-core form of the five-node estimates. The last term is precisely the
face-mass normalization term; no Taylor estimate has yet been used. -/
theorem threeStepWeightedNormalizedLogCocycle_increment
    {lam y z u : ι → ℝ} {external : ι} {S : Finset ι}
    {beta : ι → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hwExternal : 0 < spectralWeight y external)
    (hwCore : ∀ i ∈ S, 0 < spectralWeight y i)
    (hMExternal : threeStepTwoBlockMultiplier lam y z (lam external) ≠ 0)
    (hMCore : ∀ i ∈ S,
      threeStepTwoBlockMultiplier lam y z (lam i) ≠ 0)
    (hmassY : faceMass S (spectralWeight y) ≠ 0)
    (hmassU : faceMass S (spectralWeight u) ≠ 0) :
    threeStepWeightedNormalizedLogCocycle
          (spectralWeight u) external S beta -
        threeStepWeightedNormalizedLogCocycle
          (spectralWeight y) external S beta =
      2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, beta i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| +
        (∑ i ∈ S, beta i) *
          (Real.log (faceMass S (spectralWeight y)) -
            Real.log (faceMass S (spectralWeight u))) := by
  have hwCoreU (i : ι) (hi : i ∈ S) : 0 < spectralWeight u i := by
    rw [threeStep_twoBlock_spectralWeight_eq hyz hzu i]
    exact mul_pos (sq_pos_of_ne_zero (hMCore i hi)) (hwCore i hi)
  have hnormalizedY :
      threeStepWeightedNormalizedLogCocycle
          (spectralWeight y) external S beta =
        threeStepWeightedLogCocycle
            (spectralWeight y) external S beta -
          (∑ i ∈ S, beta i) *
            Real.log (faceMass S (spectralWeight y)) := by
    unfold threeStepWeightedNormalizedLogCocycle
      threeStepWeightedLogCocycle
    have hsum :
        (∑ i ∈ S,
            beta i * Real.log (faceRetraction S (spectralWeight y) i)) =
          (∑ i ∈ S, beta i * Real.log (spectralWeight y i)) -
            (∑ i ∈ S, beta i) *
              Real.log (faceMass S (spectralWeight y)) := by
      calc
        _ = ∑ i ∈ S, beta i *
            (Real.log (spectralWeight y i) -
              Real.log (faceMass S (spectralWeight y))) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [faceRetraction, if_pos hi,
            Real.log_div (hwCore i hi).ne' hmassY]
        _ = ∑ i ∈ S,
            (beta i * Real.log (spectralWeight y i) -
              beta i * Real.log (faceMass S (spectralWeight y))) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum]
    ring
  have hnormalizedU :
      threeStepWeightedNormalizedLogCocycle
          (spectralWeight u) external S beta =
        threeStepWeightedLogCocycle
            (spectralWeight u) external S beta -
          (∑ i ∈ S, beta i) *
            Real.log (faceMass S (spectralWeight u)) := by
    unfold threeStepWeightedNormalizedLogCocycle
      threeStepWeightedLogCocycle
    have hsum :
        (∑ i ∈ S,
            beta i * Real.log (faceRetraction S (spectralWeight u) i)) =
          (∑ i ∈ S, beta i * Real.log (spectralWeight u i)) -
            (∑ i ∈ S, beta i) *
              Real.log (faceMass S (spectralWeight u)) := by
      calc
        _ = ∑ i ∈ S, beta i *
            (Real.log (spectralWeight u i) -
              Real.log (faceMass S (spectralWeight u))) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [faceRetraction, if_pos hi,
            Real.log_div (hwCoreU i hi).ne' hmassU]
        _ = ∑ i ∈ S,
            (beta i * Real.log (spectralWeight u i) -
              beta i * Real.log (faceMass S (spectralWeight u))) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum]
    ring
  have hfull := threeStepWeightedLogCocycle_increment
    (S := S) (beta := beta)
    hyz hzu hwExternal hwCore hMExternal hMCore
  rw [hnormalizedU, hnormalizedY]
  calc
    _ = (threeStepWeightedLogCocycle
            (spectralWeight u) external S beta -
          threeStepWeightedLogCocycle
            (spectralWeight y) external S beta) +
        (∑ i ∈ S, beta i) *
          (Real.log (faceMass S (spectralWeight y)) -
            Real.log (faceMass S (spectralWeight u))) := by ring
    _ = _ := by rw [hfull]

/-- The distinct-root normalized cocycle, including its moving-gap
correction. -/
def fiveNodeDistinctNormalizedLogCocycle
    (w : ι → ℝ) (external : ι) (S : Finset ι) (beta : ι → ℝ)
    (betaAlpha alpha theta : ℝ) : ℝ :=
  threeStepWeightedNormalizedLogCocycle w external S beta +
    betaAlpha * Real.log |alpha - theta|

/-- Exact normalized distinct-root increment before Taylor expansion. -/
theorem fiveNodeDistinctNormalizedLogCocycle_increment
    {lam y z u : ι → ℝ} {external : ι} {S : Finset ι}
    {beta : ι → ℝ} {betaAlpha alpha theta thetaPlus : ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hwExternal : 0 < spectralWeight y external)
    (hwCore : ∀ i ∈ S, 0 < spectralWeight y i)
    (hMExternal : threeStepTwoBlockMultiplier lam y z (lam external) ≠ 0)
    (hMCore : ∀ i ∈ S,
      threeStepTwoBlockMultiplier lam y z (lam i) ≠ 0)
    (hmassY : faceMass S (spectralWeight y) ≠ 0)
    (hmassU : faceMass S (spectralWeight u) ≠ 0) :
    fiveNodeDistinctNormalizedLogCocycle (spectralWeight u) external S beta
          betaAlpha alpha thetaPlus -
        fiveNodeDistinctNormalizedLogCocycle (spectralWeight y) external S beta
          betaAlpha alpha theta =
      2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, beta i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| +
        (∑ i ∈ S, beta i) *
          (Real.log (faceMass S (spectralWeight y)) -
            Real.log (faceMass S (spectralWeight u))) +
        betaAlpha *
          (Real.log |alpha - thetaPlus| -
            Real.log |alpha - theta|) := by
  have hbase := threeStepWeightedNormalizedLogCocycle_increment
    (S := S) (beta := beta)
    hyz hzu hwExternal hwCore hMExternal hMCore hmassY hmassU
  unfold fiveNodeDistinctNormalizedLogCocycle
  calc
    _ = (threeStepWeightedNormalizedLogCocycle
            (spectralWeight u) external S beta -
          threeStepWeightedNormalizedLogCocycle
            (spectralWeight y) external S beta) +
        betaAlpha *
          (Real.log |alpha - thetaPlus| -
            Real.log |alpha - theta|) := by ring
    _ = _ := by rw [hbase]

/-- The confluent normalized cocycle, with its Hermite rational correction. -/
def fiveNodeConfluentNormalizedLogCocycle
    (w : ι → ℝ) (external : ι) (S : Finset ι) (beta : ι → ℝ)
    (kappa c theta : ℝ) : ℝ :=
  threeStepWeightedNormalizedLogCocycle w external S beta +
    kappa / (c - theta)

/-- Exact normalized confluent increment before Taylor expansion. -/
theorem fiveNodeConfluentNormalizedLogCocycle_increment
    {lam y z u : ι → ℝ} {external : ι} {S : Finset ι}
    {beta : ι → ℝ} {kappa c theta thetaPlus : ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzu : IsThreeStepSpectralBlock lam z u)
    (hwExternal : 0 < spectralWeight y external)
    (hwCore : ∀ i ∈ S, 0 < spectralWeight y i)
    (hMExternal : threeStepTwoBlockMultiplier lam y z (lam external) ≠ 0)
    (hMCore : ∀ i ∈ S,
      threeStepTwoBlockMultiplier lam y z (lam i) ≠ 0)
    (hmassY : faceMass S (spectralWeight y) ≠ 0)
    (hmassU : faceMass S (spectralWeight u) ≠ 0) :
    fiveNodeConfluentNormalizedLogCocycle (spectralWeight u) external S beta
          kappa c thetaPlus -
        fiveNodeConfluentNormalizedLogCocycle (spectralWeight y) external S beta
          kappa c theta =
      2 * Real.log
          |threeStepTwoBlockMultiplier lam y z (lam external)| +
        2 * ∑ i ∈ S, beta i *
          Real.log |threeStepTwoBlockMultiplier lam y z (lam i)| +
        (∑ i ∈ S, beta i) *
          (Real.log (faceMass S (spectralWeight y)) -
            Real.log (faceMass S (spectralWeight u))) +
        (kappa / (c - thetaPlus) - kappa / (c - theta)) := by
  have hbase := threeStepWeightedNormalizedLogCocycle_increment
    (S := S) (beta := beta)
    hyz hzu hwExternal hwCore hMExternal hMCore hmassY hmassU
  unfold fiveNodeConfluentNormalizedLogCocycle
  calc
    _ = (threeStepWeightedNormalizedLogCocycle
            (spectralWeight u) external S beta -
          threeStepWeightedNormalizedLogCocycle
            (spectralWeight y) external S beta) +
        (kappa / (c - thetaPlus) -
          kappa / (c - theta)) := by ring
    _ = _ := by rw [hbase]

/-- One-external-coordinate logarithmic Taylor estimate.  The correction
is separated because it is the distinct-root gap logarithm or the confluent
Hermite rational term.  This is proved from the same scalar `log(1+u)`
bounds used by the paired cocycle. -/
theorem fiveNode_individual_log_linear_remainder_bound
    {S : Finset ι} {beta u : ι → ℝ}
    {uExternal correction correctionLinear correctionError linear : ℝ}
    (hsmallExternal : |uExternal| ≤ 1 / 2)
    (hsmallCore : ∀ i ∈ S, |u i| ≤ 1 / 2)
    (hlinear : -uExternal + ∑ i ∈ S, beta i * u i = linear)
    (hcorrection : |correction - correctionLinear| ≤ correctionError) :
    |(Real.log (1 - uExternal) +
          ∑ i ∈ S, beta i * Real.log (1 + u i) + correction) -
        (linear + correctionLinear)| ≤
      2 * (uExternal ^ 2 +
        ∑ i ∈ S, |beta i| * (u i) ^ 2) + correctionError := by
  have hlinear' :
      -(1 / 2 : ℝ) * uExternal - (1 / 2 : ℝ) * uExternal +
          ∑ i ∈ S, beta i * u i = linear := by
    linarith
  have hbase := fiveNode_paired_log_linear_remainder_bound
    (S := S) (gamma := beta) (u := u)
    (qMinus := (1 / 2 : ℝ)) (qPlus := (1 / 2 : ℝ))
    (uMinus := uExternal) (uPlus := uExternal) (linear := linear)
    hsmallExternal hsmallExternal hsmallCore hlinear'
  have hbase' :
      |(Real.log (1 - uExternal) +
          ∑ i ∈ S, beta i * Real.log (1 + u i)) - linear| ≤
        2 * (uExternal ^ 2 +
          ∑ i ∈ S, |beta i| * (u i) ^ 2) := by
    convert hbase using 1 <;> norm_num <;> ring
  have hsplit :
      (Real.log (1 - uExternal) +
          ∑ i ∈ S, beta i * Real.log (1 + u i) + correction) -
        (linear + correctionLinear) =
      ((Real.log (1 - uExternal) +
          ∑ i ∈ S, beta i * Real.log (1 + u i)) - linear) +
        (correction - correctionLinear) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hbase' hcorrection)

/-- Coefficient-free conclusion of the reduced Taylor estimate: if the
linear main term dominates the explicit logarithmic and correction error,
the exact normalized increment is nonnegative. -/
theorem fiveNode_individual_normalized_log_nonneg_of_error_le_main
    {S : Finset ι} {beta u : ι → ℝ}
    {uExternal correction correctionLinear correctionError linear : ℝ}
    (hsmallExternal : |uExternal| ≤ 1 / 2)
    (hsmallCore : ∀ i ∈ S, |u i| ≤ 1 / 2)
    (hlinear : -uExternal + ∑ i ∈ S, beta i * u i = linear)
    (hcorrection : |correction - correctionLinear| ≤ correctionError)
    (hdom :
      2 * (uExternal ^ 2 +
          ∑ i ∈ S, |beta i| * (u i) ^ 2) + correctionError ≤
        linear + correctionLinear) :
    0 ≤ Real.log (1 - uExternal) +
      ∑ i ∈ S, beta i * Real.log (1 + u i) + correction := by
  have hrem := fiveNode_individual_log_linear_remainder_bound
    hsmallExternal hsmallCore hlinear hcorrection
  have hlower := neg_abs_le
    ((Real.log (1 - uExternal) +
        ∑ i ∈ S, beta i * Real.log (1 + u i) + correction) -
      (linear + correctionLinear))
  linarith

/-- The aggressively reduced domination lemma.

`X` is the single nonnegative tail defect after all chart coordinates and
external masses have been bounded by it. The full distinct/confluent
remainder is `O(X^2)`, the radial energy defect gives `c X ≤ -x`, and the
one-sided normal law gives `0 ≤ D e`. -/
theorem fiveNode_individual_increment_nonneg_of_B858
    {H D c K X x e increment : ℝ}
    (hH : 0 < H) (hc : 0 < c) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hradial : c * X ≤ -x)
    (hfavorable : 0 ≤ D * e)
    (hremainder :
      |increment - (-4 * x / H + 2 * D * e / H)| ≤ K * X ^ 2)
    (hsmall : K * X ≤ 4 * c / H) :
    0 ≤ increment := by
  let main := -4 * x / H + 2 * D * e / H
  have hmain : 4 * c / H * X ≤ main := by
    dsimp [main]
    have hHnonneg : 0 ≤ H := hH.le
    have htransverse : 0 ≤ 2 * D * e / H := by
      have hnum : 0 ≤ 2 * D * e := by nlinarith
      exact div_nonneg hnum hH.le
    have hradial' : 4 * c / H * X ≤ -4 * x / H := by
      calc
        4 * c / H * X = (4 * (c * X)) / H := by ring
        _ ≤ (4 * (-x)) / H :=
          (div_le_div_iff_of_pos_right hH).2 (by nlinarith)
        _ = -4 * x / H := by ring
    linarith
  have herror : K * X ^ 2 ≤ 4 * c / H * X := by
    nlinarith
  have hlower := neg_abs_le (increment - main)
  have hrem : |increment - main| ≤ K * X ^ 2 := by
    simpa [main] using hremainder
  linarith

/-- Constructor for the exact cocycle witness from the uniform
expansion and the domination estimate. This statement records the smallest
remaining orbit-level analytic target without assuming monotonicity itself.
-/
def fiveNodeCompletionIndividualCocycleWitness_of_uniformExpansion
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (ell r desired : ℝ)
    (beta : Fin 5 → ℝ) (theta : ℕ → ℝ) (correction : ℝ → ℝ)
    (hthetaTracks :
      Tendsto
        (fun n ↦ theta n -
          fiveNodeCompletionRecoveryPivot hlam data hcard
            (orderedCompletionRetraction hlam data hcard n))
        atTop (nhds 0))
    (hcorrectionContinuous :
      ∀ t ∈ Icc ell r, ContinuousAt correction t)
    (hbetaPos : ∀ i : Fin 5,
      orderedCompletionSpectrum hlam data hcard i ∈ Icc ell r →
      orderedCompletionSpectrum hlam data hcard i ≠ desired →
      0 < beta i)
    {H D c K : ℝ} {X x e : ℕ → ℝ}
    (hH : 0 < H) (hc : 0 < c) (hK : 0 ≤ K)
    (hXzero : Tendsto X atTop (nhds 0))
    (hXnonneg : ∀ᶠ n in atTop, 0 ≤ X n)
    (hradial : ∀ᶠ n in atTop, c * X n ≤ -x n)
    (hfavorable : ∀ᶠ n in atTop, 0 ≤ D * e n)
    (hremainder : ∀ᶠ n in atTop,
      let increment :=
        fiveNodeCompletionIndividualLogCocycle
            hlam data hcard external beta theta correction (n + 1) -
          fiveNodeCompletionIndividualLogCocycle
            hlam data hcard external beta theta correction n
      |increment - (-4 * x n / H + 2 * D * e n / H)| ≤
        K * X n ^ 2) :
    FiveNodeCompletionIndividualCocycleWitness
      hlam data hcard external ell r desired := by
  have hsmall : ∀ᶠ n in atTop, K * X n ≤ 4 * c / H := by
    have hright : 0 < 4 * c / H := by positivity
    have ht : Tendsto (fun n ↦ K * X n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hXzero :
        Tendsto (fun n ↦ K * X n) atTop (nhds (K * 0)))
    exact (ht.eventually (eventually_lt_nhds hright)).mono fun _ h ↦ h.le
  refine
    { beta := beta
      theta := theta
      correction := correction
      theta_tracks := hthetaTracks
      correction_continuous := hcorrectionContinuous
      beta_pos_at_possible_zero := hbetaPos
      eventually_nonneg_increment := ?_ }
  filter_upwards [hXnonneg, hradial, hfavorable, hremainder, hsmall] with n
      hXn hradialN hfavorableN hremN hsmallN
  exact fiveNode_individual_increment_nonneg_of_B858
    hH hc hK hXn hradialN hfavorableN hremN hsmallN

end

end ProofProject
