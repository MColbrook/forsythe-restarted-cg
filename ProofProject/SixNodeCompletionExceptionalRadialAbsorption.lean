module

public import ProofProject.SixNodeCompletionExceptionalMultiplierExpansion
public import ProofProject.FiveNodeCompletionTransverseUnforced

@[expose] public section


/-!
# Radial absorption for the exceptional six-node cocycle

The cancelled multiplier chart has the same favorable radial term as the
five-node chart. This module gives the smallest scalar estimate needed at
either exceptional face. All geometric work is reduced to a lower bound for
one transverse term; root-matching and pseudo-orbit discrepancies may remain
as one summable error.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual exceptional raw multiplier together with its bounded moving
root correction, on a tail shifted by `N`. -/
def sixNodeCompletionExceptionalCorrectedRawIncrement
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (external : ι) (beta : Fin 6 → ℝ)
    (correction : ℝ → ℝ) (theta : ℕ → ℝ) (n : ℕ) : ℝ :=
  sixNodeCompletionRawMultiplierLogSum
      hlam data hcard external beta (N + n) +
    (correction (theta (n + 1)) - correction (theta n))

/-- The favorable radial term absorbs both a quadratic Taylor remainder and
any transverse term which is no worse than `-X/H`. This is the scalar core
of the exceptional-face estimates, stated on an arbitrary finite shift. -/
theorem eventually_exceptionalCorrectedRawIncrement_ge_neg_error_of_transverse
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) (N : ℕ)
    {K : ℝ} (_hK : 0 ≤ K)
    (transverse increment error : ℕ → ℝ)
    (htransverse : ∀ᶠ n in atTop,
      -(fiveNodeCompletionEnergyDefect data (N + n) / data.energy) ≤
        transverse n)
    (hrem : ∀ᶠ n in atTop,
      |increment n -
          (-4 *
              (fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n) -
                fiveNodeLimitMultiplierCoefficientPoint data).2 /
                data.energy + transverse n)| ≤
        K * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 + error n) :
    ∀ᶠ n in atTop, -error n ≤ increment n := by
  let X : ℕ → ℝ := fun n ↦
    fiveNodeCompletionEnergyDefect data (N + n)
  let x : ℕ → ℝ := fun n ↦
    (fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n) -
      fiveNodeLimitMultiplierCoefficientPoint data).2
  have hmono : Monotone (threeStepOrbitEnergy lam y) :=
    threeStepOrbit_energy_mono hblock
  have hXnonneg (n : ℕ) : 0 ≤ X n := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * (N + n), fun m hm ↦ hmono hm⟩
  have hXzero : Tendsto X atTop (nhds 0) := by
    have heven : Tendsto
        (fun n : ℕ ↦ threeStepOrbitEnergy lam y (2 * n))
        atTop (nhds data.energy) :=
      data.energy_tendsto.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hshift := heven.comp (tendsto_add_atTop_nat N)
    have hconst : Tendsto (fun _ : ℕ ↦ data.energy)
        atTop (nhds data.energy) := tendsto_const_nhds
    simpa [X, fiveNodeCompletionEnergyDefect, Nat.add_comm] using
      hconst.sub hshift
  have hsmall : ∀ᶠ n in atTop, K * X n ≤ 1 / data.energy := by
    have hright : 0 < 1 / data.energy := one_div_pos.mpr data.energy_pos
    have ht : Tendsto (fun n ↦ K * X n) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hXzero
    exact (ht.eventually (eventually_lt_nhds hright)).mono
      fun _ hn ↦ hn.le
  filter_upwards [htransverse, hrem, hsmall] with n htn hrn hsn
  have hradial : (1 / 2 : ℝ) * X n ≤ -x n := by
    simpa [X, x] using
      (fiveNodeCompletion_half_energyDefect_le_neg_multiplierScaleDisplacement
        (hblock := hblock) data (N + n))
  have hbase : X n / data.energy ≤
      -4 * x n / data.energy + transverse n := by
    have hH : 0 < data.energy := data.energy_pos
    have htn' : -(X n / data.energy) ≤ transverse n := by
      simpa [X] using htn
    have hradial' : 2 * X n / data.energy ≤
        -4 * x n / data.energy := by
      apply (div_le_div_iff_of_pos_right hH).2
      nlinarith
    calc
      X n / data.energy =
          2 * X n / data.energy + (-(X n / data.energy)) := by ring
      _ ≤ -4 * x n / data.energy + transverse n :=
        add_le_add hradial' htn'
  have hquad : K * X n ^ 2 ≤ X n / data.energy := by
    have hX := hXnonneg n
    calc
      K * X n ^ 2 = (K * X n) * X n := by ring
      _ ≤ (1 / data.energy) * X n :=
        mul_le_mul_of_nonneg_right hsn hX
      _ = X n / data.energy := by ring
  have hlower := neg_abs_le
    (increment n - (-4 * x n / data.energy + transverse n))
  have hrn' :
      |increment n - (-4 * x n / data.energy + transverse n)| ≤
        K * X n ^ 2 + error n := by
    simpa [X, x] using hrn
  linarith

/-- Combine the deleted-coefficient multiplier expansion with a correction
estimate.  The conclusion is already in the exact lower-bound form consumed
by the summable exceptional cocycle constructors. -/
theorem eventually_sixNodeCompletion_omittedLagrange_correctedRaw_ge_neg_error
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (alpha : Fin 6) {external : ι}
    (hexternal : ThreeStepCompletionNeutralIndex data external)
    (beta : Fin 6 → ℝ)
    (hbetaAlpha : beta alpha = 0)
    (hbetaRetained : ∀ i, i ≠ alpha →
      beta i = sixNodeLagrangeCoeff
        (orderedCompletionSpectrum hlam data hcard) (lam external) i)
    (correction : ℝ → ℝ) (theta : ℕ → ℝ)
    (transverse error : ℕ → ℝ)
    (htransverse : ∀ᶠ n in atTop,
      -(fiveNodeCompletionEnergyDefect data (N + n) / data.energy) ≤
        transverse n)
    (hcancellation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      |((-2 * sixNodeLagrangeCoeff
                (orderedCompletionSpectrum hlam data hcard)
                (lam external) alpha / data.energy * dD.eval
                  (orderedCompletionSpectrum hlam data hcard alpha)) +
            (correction (theta (n + 1)) - correction (theta n))) -
          transverse n| ≤
        K * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 + error n) :
    ∀ᶠ n in atTop,
      -error n ≤
        sixNodeCompletionExceptionalCorrectedRawIncrement
          hlam data hcard N external beta correction theta n := by
  obtain ⟨K₁, hK₁, hmult⟩ :=
    eventually_sixNodeCompletion_omittedLagrange_actualMultiplierExpansion
      hlam hblock data hcard alpha hexternal beta hbetaAlpha hbetaRetained
  obtain ⟨K₂, hK₂, hcancel⟩ := hcancellation
  have hmultShift :=
    (tendsto_add_atTop_nat N).eventually hmult
  apply eventually_exceptionalCorrectedRawIncrement_ge_neg_error_of_transverse
    hblock data N (K := K₁ + K₂) (add_nonneg hK₁.le hK₂)
      transverse
      (sixNodeCompletionExceptionalCorrectedRawIncrement
        hlam data hcard N external beta correction theta)
      error htransverse
  filter_upwards [hmultShift, hcancel] with n hmn hcn
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial
    data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
      (p - pStar).2
  let radial := -4 * (p - pStar).2 / data.energy
  let linear := -2 * sixNodeLagrangeCoeff
      (orderedCompletionSpectrum hlam data hcard)
      (lam external) alpha / data.energy * dD.eval
        (orderedCompletionSpectrum hlam data hcard alpha)
  let corr := correction (theta (n + 1)) - correction (theta n)
  have hmn' :
      |sixNodeCompletionRawMultiplierLogSum
            hlam data hcard external beta (N + n) -
          (radial + linear)| ≤
        K₁ * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 := by
    convert hmn using 1 <;>
      simp [p, pStar, dD, radial, linear, Real.norm_eq_abs,
        Nat.add_comm] <;> ring
  have hcn' :
      |(linear + corr) - transverse n| ≤
        K₂ * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 + error n := by
    simpa [p, pStar, dD, linear, corr] using hcn
  have hsplit :
      sixNodeCompletionExceptionalCorrectedRawIncrement
            hlam data hcard N external beta correction theta n -
          (radial + transverse n) =
        (sixNodeCompletionRawMultiplierLogSum
              hlam data hcard external beta (N + n) -
            (radial + linear)) +
          ((linear + corr) - transverse n) := by
    unfold sixNodeCompletionExceptionalCorrectedRawIncrement
    dsimp only [corr]
    ring
  rw [show fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n) = p by rfl,
    show fiveNodeLimitMultiplierCoefficientPoint data = pStar by rfl,
    show -4 * (p - pStar).2 / data.energy = radial by rfl,
    hsplit]
  calc
    _ ≤
        |sixNodeCompletionRawMultiplierLogSum
              hlam data hcard external beta (N + n) -
            (radial + linear)| +
          |(linear + corr) - transverse n| := abs_add_le _ _
    _ ≤ K₁ * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 +
          (K₂ * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 +
            error n) := add_le_add hmn' hcn'
    _ = (K₁ + K₂) *
          fiveNodeCompletionEnergyDefect data (N + n) ^ 2 + error n := by
      ring

/-- Construct the upper exceptional cocycle from precisely two local facts:
the corrected first variation is close to a transverse scalar, and that
scalar is bounded below by the radial scale. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_radialCertificate
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (rho : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hexternal : lam external ∈ Set.Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (transverse error : ℕ → ℝ) (herror : Summable error)
    (htransverse : ∀ᶠ n in atTop,
      -(fiveNodeCompletionEnergyDefect data (N + n) / data.energy) ≤
        transverse n)
    (hcancellation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      |((-2 * sixNodeUpperExceptionalBetaAlpha mu (lam external) /
              data.energy * dD.eval (mu 4)) +
            (sixNodeUpperExceptionalCorrection mu (lam external)
                (rho (n + 1)) -
              sixNodeUpperExceptionalCorrection mu (lam external)
                (rho n))) - transverse n| ≤
        K * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 + error n) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam data hcard N rho external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeUpperExceptionalBeta mu (lam external)
  let correction := sixNodeUpperExceptionalCorrection mu (lam external)
  have hbound :=
    eventually_sixNodeCompletion_omittedLagrange_correctedRaw_ge_neg_error
      hlam hblock data hcard N 4 hneutral beta
        (sixNodeUpperExceptionalBeta_omitted mu (lam external))
        (by
          intro i hi
          simp [beta, mu, sixNodeUpperExceptionalBeta, hi])
        correction rho transverse error htransverse (by
          simpa [mu, correction, sixNodeUpperExceptionalBetaAlpha] using
            hcancellation)
  apply sixNodeUpperExceptionalSummableCocycleWitness_of_canonicalRawLowerBound
    hlam hblock hnonzero data hcard N rho external hexternal error herror
  simpa [mu, beta, correction,
    sixNodeCompletionExceptionalCorrectedRawIncrement,
    sixNodeCompletionRawMultiplierLogSum] using hbound

/-- Reflected lower-face radial certificate constructor. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_radialCertificate
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (N : ℕ)
    (sigma : ℕ → ℝ) (external : ι)
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    (hexternal : lam external ∈ Set.Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    (transverse error : ℕ → ℝ) (herror : Summable error)
    (htransverse : ∀ᶠ n in atTop,
      -(fiveNodeCompletionEnergyDefect data (N + n) / data.energy) ≤
        transverse n)
    (hcancellation : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + n)
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      let dD := fiveNodeCoefficientProductFirstVariationPolynomial
        data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
          (p - pStar).2
      |((-2 * sixNodeLowerExceptionalBetaAlpha mu (lam external) /
              data.energy * dD.eval (mu 1)) +
            (sixNodeLowerExceptionalCorrection mu (lam external)
                (sigma (n + 1)) -
              sixNodeLowerExceptionalCorrection mu (lam external)
                (sigma n))) - transverse n| ≤
        K * fiveNodeCompletionEnergyDefect data (N + n) ^ 2 + error n) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam data hcard N sigma external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let beta := sixNodeLowerExceptionalBeta mu (lam external)
  let correction := sixNodeLowerExceptionalCorrection mu (lam external)
  have hbound :=
    eventually_sixNodeCompletion_omittedLagrange_correctedRaw_ge_neg_error
      hlam hblock data hcard N 1 hneutral beta
        (sixNodeLowerExceptionalBeta_omitted mu (lam external))
        (by
          intro i hi
          simp [beta, mu, sixNodeLowerExceptionalBeta, hi])
        correction sigma transverse error htransverse (by
          simpa [mu, correction, sixNodeLowerExceptionalBetaAlpha] using
            hcancellation)
  apply sixNodeLowerExceptionalSummableCocycleWitness_of_canonicalRawLowerBound
    hlam hblock hnonzero data hcard N sigma external hexternal error herror
  simpa [mu, beta, correction,
    sixNodeCompletionExceptionalCorrectedRawIncrement,
    sixNodeCompletionRawMultiplierLogSum] using hbound

end

end ProofProject
