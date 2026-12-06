module

public import ProofProject.TwoRestartCurrentLogWeightChart
public import ProofProject.TwoRestartAffineCoordinateReconstruction

@[expose] public section


/-!
# Exact arbitrary-restart current logarithmic rescaled return

This is the nonlinear current chart, exact two-block squared-weight
return, and logarithmic unscaling. The `B` block uses the
scaling about `criticalB(q)`.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "TwoRestartState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "TwoRestartWeight" => (fun r : ℕ ↦ (Fin (r + 4) → ℝ))

/-- The exact current two-block return in logarithmic coordinates. -/
def twoRestartCurrentExactLogRescaledReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (n : ℕ) (z : TwoRestartState r) :
    TwoRestartState r :=
  twoRestartLogUnscaleState source q (n + 1)
    (twoRestartCurrentIntrinsicLogWeightToChart source q
      (spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))))

/-- The exact vector remainder after removing the specified leading Euler
increment. -/
def twoRestartCurrentExactLogRescaledRemainder
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (q : ℝ) (n : ℕ) (z : TwoRestartState r) :
    TwoRestartState r :=
  (n : ℝ) ^ 2 •
    (twoRestartCurrentExactLogRescaledReturn
        source hcoprime q n z - z -
      (n : ℝ)⁻¹ •
        scalarHopfLeadingField source.restart_ge_two
          source.P source.Q source.C0 source.germ (q, z))

/-- Exact Euler-plus-remainder decomposition. -/
theorem twoRestartCurrentExactLogRescaledReturn_decomposition
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} {n : ℕ} (hn : 1 ≤ n) (z : TwoRestartState r) :
    twoRestartCurrentExactLogRescaledReturn
        source hcoprime q n z =
      z + (n : ℝ)⁻¹ •
          scalarHopfLeadingField source.restart_ge_two
            source.P source.Q source.C0 source.germ (q, z) +
        ((n : ℝ) ^ 2)⁻¹ •
          twoRestartCurrentExactLogRescaledRemainder
            source hcoprime q n z := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  ext i
  simp only [twoRestartCurrentExactLogRescaledRemainder,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hn0]
  ring

/-- Local exact covariance of the arbitrary-restart logarithmic rescaled
return.  Its hypotheses concern only the single returned weight and are the
ordinary regular-locus conditions of the nonlinear decoder. -/
theorem twoRestartCurrentExactLogRescaledReturn_weight_covariance
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    (hamp : ∀ g : Fin 2, 0 < source.germ.amplitude q g)
    (n : ℕ) (z : TwoRestartState r)
    (hw :
      let w := spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))
      ∑ i, w i = 1)
    (hext :
      let w := spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))
      ∀ g : Fin 2, 0 < scalarHopfStatePhi
        (twoRestartCurrentIntrinsicWeightToChart source q w) g)
    (hremaining :
      let w := spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))
      1 - ∑ g : Fin 2, twoRestartUncastExternalWeight
        (w ∘ (twoRestartWeightIndexEquiv r).symm) g ≠ 0)
    (hdet :
      let w := spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartCurrentNormalizeCoreWeight w)).det ≠ 0)
    (hscale :
      let w := spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))
      twoRestartRecoveredCoefficientScale source q
        (twoRestartCurrentNormalizeCoreWeight w)
        (canonicalMonicPolynomial r (source.germ.coreRoot q)
          (twoRestartCurrentNormalizeCoreWeight w)) ≠ 0)
    (hAeval :
      let w := spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))
      ∀ i : Fin (r + 2),
        (canonicalMonicPolynomial r (source.germ.coreRoot q)
            (twoRestartCurrentNormalizeCoreWeight w)).eval
          (source.germ.coreRoot q i) ≠ 0)
    (hc :
      let w := spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z))
      (q, twoRestartPhaseWeightToCoefficientChart source q
          (twoRestartCurrentNormalizeCoreWeight w)) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source hcoprime).source) :
    twoRestartCurrentIntrinsicLogChartToWeight source hcoprime q
        (twoRestartLogScaleState source q (n + 1)
          (twoRestartCurrentExactLogRescaledReturn
            source hcoprime q n z)) =
      spectralExactSquaredWeightReturn source q
        (twoRestartCurrentIntrinsicLogChartToWeight
          source hcoprime q
            (twoRestartLogScaleState source q n z)) := by
  let w := spectralExactSquaredWeightReturn source q
    (twoRestartCurrentIntrinsicLogChartToWeight
      source hcoprime q (twoRestartLogScaleState source q n z))
  change twoRestartCurrentIntrinsicLogChartToWeight source hcoprime q
      (twoRestartLogScaleState source q (n + 1)
        (twoRestartLogUnscaleState source q (n + 1)
          (twoRestartCurrentIntrinsicLogWeightToChart source q w))) = w
  rw [twoRestartLogScaleState_unscaleState source (by omega)]
  exact twoRestartCurrentIntrinsicLogChartToWeight_weightToChart
    source hcoprime hq hamp hw hext hremaining hdet hscale hAeval hc

end

end ProofProject
