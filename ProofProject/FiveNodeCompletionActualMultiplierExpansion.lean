module

public import ProofProject.FiveNodeMultiplierFirstJetCancellation
public import ProofProject.ThreeStepCoefficientTail

@[expose] public section


/-!
# The cancelled multiplier expansion on the actual completion tail

This file specializes the coefficient-chart Taylor theorem to the restart-three coefficient sequence. All six chart nodes and all limiting
product signs are discharged from completion data. The remaining energy
defect controls the complete coefficient-point displacement, so the smooth
Taylor remainder is quadratic in that one scalar defect.

This is the multiplier/remainder half of the multiplier expansion. The only input
needed to make the raw increment nonnegative is the transverse
sign and the exact moving-root correction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The one scalar tail defect used below. -/
def fiveNodeCompletionEnergyDefect
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (n : ℕ) : ℝ :=
  data.energy - threeStepOrbitEnergy lam y (2 * n)

/-- The complete pair of cubic coefficients and signed scale is `O` of the
remaining even energy defect. -/
theorem eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ‖fiveNodeOrbitMultiplierCoefficientPoint lam y n -
          fiveNodeLimitMultiplierCoefficientPoint data‖ ≤
        C * fiveNodeCompletionEnergyDefect data n := by
  obtain ⟨C₀, hC₀, hcoeff⟩ :=
    threeStepOrbit_eventually_coefficient_tail_bound
      hblock data.energy_tendsto data.even_coefficients data.odd_coefficients
  let C : ℝ := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmono := threeStepOrbit_energy_mono hblock
  have henergyLe (k : ℕ) :
      threeStepOrbitEnergy lam y k ≤ data.energy := by
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨k, fun m hm ↦ hmono hm⟩
  have hC₀C : C₀ ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcoeff] with n hn
  let E₀ := threeStepOrbitEnergy lam y (2 * n)
  let E₁ := threeStepOrbitEnergy lam y (2 * n + 1)
  let d := fiveNodeCompletionEnergyDefect data n
  let scale := Real.sqrt (E₀ * E₁)
  have hE₀pos : 0 < E₀ := threeStepOrbit_energy_pos hblock (2 * n)
  have hE₁pos : 0 < E₁ := threeStepOrbit_energy_pos hblock (2 * n + 1)
  have hE₀E₁ : E₀ ≤ E₁ := hmono (by omega)
  have hE₀H : E₀ ≤ data.energy := henergyLe _
  have hE₁H : E₁ ≤ data.energy := henergyLe _
  have hd : 0 ≤ d := by
    simpa [d, fiveNodeCompletionEnergyDefect, E₀] using
      sub_nonneg.mpr hE₀H
  have hoddDefect : data.energy - E₁ ≤ d := by
    dsimp only [d, fiveNodeCompletionEnergyDefect, E₀, E₁]
    linarith
  have hscaleSq : scale ^ 2 = E₀ * E₁ := by
    dsimp only [scale]
    exact Real.sq_sqrt (mul_nonneg hE₀pos.le hE₁pos.le)
  have hscaleNonneg : 0 ≤ scale := Real.sqrt_nonneg _
  have hE₀scale : E₀ ≤ scale := by
    have hs : E₀ ^ 2 ≤ E₀ * E₁ := by
      nlinarith [mul_nonneg hE₀pos.le (sub_nonneg.mpr hE₀E₁)]
    nlinarith
  have hscaleH : scale ≤ data.energy := by
    have hs : E₀ * E₁ ≤ data.energy ^ 2 := by
      nlinarith [data.energy_pos]
    nlinarith [data.energy_pos]
  have hscaleBound : |scale - data.energy| ≤ C * d := by
    have hbase : data.energy - scale ≤ d := by
      dsimp only [d, fiveNodeCompletionEnergyDefect, E₀]
      linarith
    calc
      |scale - data.energy| = data.energy - scale := by
        rw [abs_of_nonpos (sub_nonpos.mpr hscaleH)]
        ring
      _ ≤ d := hbase
      _ ≤ C * d := by
        have hCle : 1 ≤ C := le_max_right _ _
        nlinarith
  have hevenBound :
      ‖threeStepCoefficients lam (y (2 * n)) - data.cEven‖ ≤ C * d := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hd)]
    intro j
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact (hn j).1.trans (by
      have := mul_le_mul_of_nonneg_right hC₀C hd
      simpa [d, fiveNodeCompletionEnergyDefect, E₀] using this)
  have hoddBound :
      ‖threeStepCoefficients lam (y (2 * n + 1)) - data.cOdd‖ ≤ C * d := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hd)]
    intro j
    rw [Real.norm_eq_abs, Pi.sub_apply]
    calc
      |threeStepCoefficients lam (y (2 * n + 1)) j - data.cOdd j| ≤
          C₀ * (data.energy - E₁) := by simpa [E₁] using (hn j).2
      _ ≤ C₀ * d := mul_le_mul_of_nonneg_left hoddDefect hC₀.le
      _ ≤ C * d := mul_le_mul_of_nonneg_right hC₀C hd
  simp only [fiveNodeOrbitMultiplierCoefficientPoint,
    fiveNodeLimitMultiplierCoefficientPoint, Prod.sub_def, Prod.norm_def]
  apply max_le
  · exact max_le hevenBound hoddBound
  · simpa [scale, E₀, E₁, Real.norm_eq_abs] using hscaleBound

/-- Cancelled signed multiplier chart, now on the actual orbit and
with a single quadratic energy-defect remainder. -/
theorem eventually_fiveNodeCompletion_distinct_actualMultiplierExpansion
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) {external : ι}
    (hexternal : external ∈ threeStepCompletionNeutralIndices data)
    (beta : Fin 5 → ℝ) (betaAlpha : ℝ)
    (hinterp : FiveNodeCompletionDistinctInterpolation
      (orderedCompletionSpectrum hlam data hcard) alpha (lam external)
        beta betaAlpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      ‖fiveNodeCoefficientMultiplierLogSum
            (Fin.snoc (orderedCompletionSpectrum hlam data hcard)
              (lam external))
            (Fin.snoc beta (1 : ℝ)) p -
          (-4 * (p - pStar).2 / data.energy - 2 * betaAlpha / data.energy *
            (fiveNodeCoefficientProductFirstVariationPolynomial
              data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
                (p - pStar).2).eval alpha)‖ ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  have hcore (i : Fin 5) :
      monicCubicCoefficientEval data.cEven (mu i) *
          monicCubicCoefficientEval data.cOdd (mu i) = data.energy := by
    simpa [mu, monicCubicCoefficientEval_eq_generalMonicEval,
      threeStepLimitEval] using data.ordered_completion_equation hlam hcard i
  have hext :
      monicCubicCoefficientEval data.cEven (lam external) *
          monicCubicCoefficientEval data.cOdd (lam external) =
        -data.energy := by
    have h := (mem_threeStepCompletionNeutralIndices_iff data external).1
      hexternal
    simpa [ThreeStepCompletionNeutralIndex,
      monicCubicCoefficientEval_eq_generalMonicEval,
      threeStepLimitEval] using h
  obtain ⟨C₁, hC₁, hrem⟩ := eventually_fiveNode_distinct_multiplierExpansion
    mu alpha (lam external) data.energy data.cEven data.cOdd beta betaAlpha
      data.energy_pos.ne' hcore hext hinterp
      (fiveNodeOrbitMultiplierCoefficientPoint lam y)
      data.fiveNodeOrbitMultiplierCoefficientPoint_tendsto
  obtain ⟨C₂, hC₂, hbound⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
      hblock data
  refine ⟨C₁ * C₂ ^ 2, mul_pos hC₁ (sq_pos_of_pos hC₂), ?_⟩
  filter_upwards [hrem, hbound] with n hn hbn
  dsimp only
  have hd : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    have hmono := threeStepOrbit_energy_mono hblock
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨2 * n, fun m hm ↦ hmono hm⟩
  calc
    _ ≤ C₁ * ‖fiveNodeOrbitMultiplierCoefficientPoint lam y n -
          fiveNodeLimitMultiplierCoefficientPoint data‖ ^ 2 := by
      simpa [mu, fiveNodeLimitMultiplierCoefficientPoint] using hn
    _ ≤ C₁ * (C₂ * fiveNodeCompletionEnergyDefect data n) ^ 2 := by
      gcongr
    _ = (C₁ * C₂ ^ 2) * fiveNodeCompletionEnergyDefect data n ^ 2 := by ring

/-- Multiplier expansion in the same actual-tail form, with Hermite data at a confluent
missing root. -/
theorem eventually_fiveNodeCompletion_confluent_actualMultiplierExpansion
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (c : ℝ) {external : ι}
    (hexternal : external ∈ threeStepCompletionNeutralIndices data)
    (beta : Fin 5 → ℝ) (kappa : ℝ)
    (hinterp : FiveNodeCompletionConfluentInterpolation
      (orderedCompletionSpectrum hlam data hcard) c (lam external)
        beta kappa) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      ‖fiveNodeCoefficientMultiplierLogSum
            (Fin.snoc (orderedCompletionSpectrum hlam data hcard)
              (lam external))
            (Fin.snoc beta (1 : ℝ)) p -
          (-4 * (p - pStar).2 / data.energy - 2 * kappa / data.energy *
            (fiveNodeCoefficientProductFirstVariationPolynomial
              data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
                (p - pStar).2).derivative.eval c)‖ ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  have hcore (i : Fin 5) :
      monicCubicCoefficientEval data.cEven (mu i) *
          monicCubicCoefficientEval data.cOdd (mu i) = data.energy := by
    simpa [mu, monicCubicCoefficientEval_eq_generalMonicEval,
      threeStepLimitEval] using data.ordered_completion_equation hlam hcard i
  have hext :
      monicCubicCoefficientEval data.cEven (lam external) *
          monicCubicCoefficientEval data.cOdd (lam external) =
        -data.energy := by
    have h := (mem_threeStepCompletionNeutralIndices_iff data external).1
      hexternal
    simpa [ThreeStepCompletionNeutralIndex,
      monicCubicCoefficientEval_eq_generalMonicEval,
      threeStepLimitEval] using h
  obtain ⟨C₁, hC₁, hrem⟩ := eventually_fiveNode_confluent_multiplierExpansion
    mu c (lam external) data.energy data.cEven data.cOdd beta kappa
      data.energy_pos.ne' hcore hext hinterp
      (fiveNodeOrbitMultiplierCoefficientPoint lam y)
      data.fiveNodeOrbitMultiplierCoefficientPoint_tendsto
  obtain ⟨C₂, hC₂, hbound⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
      hblock data
  refine ⟨C₁ * C₂ ^ 2, mul_pos hC₁ (sq_pos_of_pos hC₂), ?_⟩
  filter_upwards [hrem, hbound] with n hn hbn
  dsimp only
  have hd : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    have hmono := threeStepOrbit_energy_mono hblock
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr ⟨2 * n, fun m hm ↦ hmono hm⟩
  calc
    _ ≤ C₁ * ‖fiveNodeOrbitMultiplierCoefficientPoint lam y n -
          fiveNodeLimitMultiplierCoefficientPoint data‖ ^ 2 := by
      simpa [mu, fiveNodeLimitMultiplierCoefficientPoint] using hn
    _ ≤ C₁ * (C₂ * fiveNodeCompletionEnergyDefect data n) ^ 2 := by
      gcongr
    _ = (C₁ * C₂ ^ 2) * fiveNodeCompletionEnergyDefect data n ^ 2 := by ring

end

end ProofProject
