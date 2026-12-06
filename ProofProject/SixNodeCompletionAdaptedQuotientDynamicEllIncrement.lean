module

public import ProofProject.SixNodeCompletionFaceCoefficientAndQuotientParallelBoundary
public import ProofProject.CompactLipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

@[expose] public section


/-!
# Parameter increments for the dynamic coefficient

The dynamic coefficient `ell` is a fixed degree-five polynomial evaluated
at the moving exceptional root and divided by the incoming phase energy.
This module treats the quantitative calculus needed in the adapted quotient: a
root-increment bound and an energy-increment bound imply the required
increment bound for `ell`. The remaining geometric argument therefore only
has to control the actual chart parameters; it no longer has to repeat the
polynomial/quotient calculation on the two reflected faces.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- A real polynomial has one Lipschitz constant on a compact interval. -/
theorem exists_nonnegative_polynomial_eval_lipschitzOn_Icc
    (p : Polynomial ℝ) (a b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ z ∈ Icc a b,
      |p.eval x - p.eval z| ≤ L * |x - z| := by
  obtain ⟨L, hL, hLip⟩ :=
    compact_exists_real_lipschitz_bound_of_contDiffAt
      (K := Icc a b) isCompact_Icc
      (f := fun x : ℝ ↦ p.eval x) (by
        intro x _hx
        simpa [Polynomial.aeval_def] using
          (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) p 1).contDiffAt)
  refine ⟨L, hL, ?_⟩
  intro x hx z hz
  simpa only [Real.dist_eq] using hLip x hx z hz

/-- Scalar sequence form of the calculation. It applies to both
sign conventions (`c = -2` and `c = 2`) used by the exceptional faces. -/
theorem exists_eventually_abs_scaled_polynomial_div_increment_le
    {p : Polynomial ℝ} {x H S : ℕ → ℝ}
    {a b xStar H0 Cx CH c : ℝ}
    (hH0 : 0 < H0)
    (hCx : 0 ≤ Cx) (hCH : 0 ≤ CH)
    (hS : ∀ n, 0 ≤ S n)
    (hxMem : ∀ n, x n ∈ Icc a b)
    (hx : Tendsto x atTop (nhds xStar))
    (hHLower : ∀ᶠ n in atTop, H0 ≤ H n)
    (hxIncrement : ∀ᶠ n in atTop,
      |x (n + 1) - x n| ≤ Cx * S n)
    (hHIncrement : ∀ᶠ n in atTop,
      |H (n + 1) - H n| ≤ CH * S n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |(-(c * p.eval (x (n + 1))) / H (n + 1)) -
          (-(c * p.eval (x n)) / H n)| ≤ C * S n := by
  obtain ⟨L, hL, hLip⟩ :=
    exists_nonnegative_polynomial_eval_lipschitzOn_Icc p a b
  let f : ℕ → ℝ := fun n ↦ c * p.eval (x n)
  have hpTendsto : Tendsto (fun n ↦ p.eval (x n)) atTop
      (nhds (p.eval xStar)) :=
    (Polynomial.continuous p).continuousAt.tendsto.comp hx
  have hfTendsto : Tendsto f atTop (nhds (c * p.eval xStar)) := by
    simpa only [f] using
      (tendsto_const_nhds.mul hpTendsto :
        Tendsto (fun n ↦ c * p.eval (x n)) atTop
          (nhds (c * p.eval xStar)))
  obtain ⟨B, hB, hfBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hfTendsto
  let Cf := |c| * L * Cx
  have hCf : 0 ≤ Cf := by
    dsimp only [Cf]
    positivity
  have hfIncrement : ∀ᶠ n in atTop,
      |f (n + 1) - f n| ≤ Cf * S n := by
    filter_upwards [hxIncrement] with n hn
    have hp := hLip (x (n + 1)) (hxMem (n + 1)) (x n) (hxMem n)
    calc
      |f (n + 1) - f n| = |c| *
          |p.eval (x (n + 1)) - p.eval (x n)| := by
        rw [show f (n + 1) - f n =
          c * (p.eval (x (n + 1)) - p.eval (x n)) by
            dsimp only [f]
            ring]
        exact abs_mul _ _
      _ ≤ |c| * (L * |x (n + 1) - x n|) :=
        mul_le_mul_of_nonneg_left hp (abs_nonneg c)
      _ ≤ |c| * (L * (Cx * S n)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hn hL) (abs_nonneg c)
      _ = Cf * S n := by
        dsimp only [Cf]
        ring
  let C := Cf / H0 + B * CH / H0 ^ 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  have hquot := eventually_abs_sixNodeExceptionalAdaptedQuotientKappa_increment_le
    (f₂ := f) (ell := H) (S := S)
    hH0 hB hCf hCH hS hfBound hHLower hfIncrement hHIncrement
  simpa only [sixNodeExceptionalAdaptedQuotientKappa, f, C] using hquot

/-- Upper-face specialization: controlling the moving upper root and the
incoming phase energy controls the dynamic coefficient. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_upperExceptionalDynamicEnergySlope_increment_le_of_parameterIncrements
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {S : ℕ → ℝ} {Csigma Cenergy : ℝ}
    (hCsigma : 0 ≤ Csigma) (hCenergy : 0 ≤ Cenergy)
    (hS : ∀ n, 0 ≤ S n)
    (hsigmaIncrement : ∀ᶠ n in atTop,
      |sigma (n + 1) - sigma n| ≤ Csigma * S n)
    (henergyIncrement : ∀ᶠ n in atTop,
      |(factorData.block (n + 1)).phase0.energy -
          (factorData.block n).phase0.energy| ≤ Cenergy * S n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData (n + 1) -
          sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData n| ≤ C * S n := by
  let energyStar := completion.energy
  let energy0 := completion.energy / 2
  have henergyTendsto : Tendsto
      (fun n ↦ (factorData.block n).phase0.energy) atTop
      (nhds energyStar) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    have heq (n : ℕ) : (factorData.block n).phase0.energy =
        threeStepWeightEnergy
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard (N + n)) :=
      (factorData.block n).phase0_canonical.energy_eq
    simpa only [heq, energyStar, Function.comp_def, Nat.add_comm] using htail
  have henergy0 : 0 < energy0 := by
    dsimp only [energy0]
    exact div_pos completion.energy_pos (by norm_num)
  have henergyLower : ∀ᶠ n in atTop,
      energy0 ≤ (factorData.block n).phase0.energy :=
    (henergyTendsto.eventually
      (eventually_gt_nhds (by
        dsimp only [energyStar, energy0]
        linarith [completion.energy_pos]))).mono fun _ hn ↦ hn.le
  have hmem (n : ℕ) : sigma n ∈ Icc
      (orderedCompletionSpectrum hlam completion hcard 3)
      (orderedCompletionSpectrum hlam completion hcard 4) :=
    ⟨(factorData.root0 n).2.2.1.le, (factorData.root0 n).2.2.2.le⟩
  simpa only [sixNodeUpperExceptionalDynamicEnergySlope,
    sixNodeUpperExceptionalEnergySlope, neg_mul] using
    (exists_eventually_abs_scaled_polynomial_div_increment_le
      (p := Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum 4
          (orderedCompletionSpectrum hlam completion hcard)))
      (x := sigma) (H := fun n ↦ (factorData.block n).phase0.energy)
      (S := S)
      (a := orderedCompletionSpectrum hlam completion hcard 3)
      (b := orderedCompletionSpectrum hlam completion hcard 4)
      (xStar := orderedCompletionSpectrum hlam completion hcard 4)
      (H0 := energy0) (Cx := Csigma) (CH := Cenergy) (c := 2)
      henergy0 hCsigma hCenergy hS hmem hsigma henergyLower
      hsigmaIncrement henergyIncrement)

/-- Reflected lower-face specialization. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_lowerExceptionalDynamicEnergySlope_increment_le_of_parameterIncrements
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {S : ℕ → ℝ} {Crho Cenergy : ℝ}
    (hCrho : 0 ≤ Crho) (hCenergy : 0 ≤ Cenergy)
    (hS : ∀ n, 0 ≤ S n)
    (hrhoIncrement : ∀ᶠ n in atTop,
      |rho (n + 1) - rho n| ≤ Crho * S n)
    (henergyIncrement : ∀ᶠ n in atTop,
      |(factorData.block (n + 1)).phase0.energy -
          (factorData.block n).phase0.energy| ≤ Cenergy * S n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData (n + 1) -
          sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData n| ≤ C * S n := by
  let energyStar := completion.energy
  let energy0 := completion.energy / 2
  have henergyTendsto : Tendsto
      (fun n ↦ (factorData.block n).phase0.energy) atTop
      (nhds energyStar) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    have heq (n : ℕ) : (factorData.block n).phase0.energy =
        threeStepWeightEnergy
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard (N + n)) :=
      (factorData.block n).phase0_canonical.energy_eq
    simpa only [heq, energyStar, Function.comp_def, Nat.add_comm] using htail
  have henergy0 : 0 < energy0 := by
    dsimp only [energy0]
    exact div_pos completion.energy_pos (by norm_num)
  have henergyLower : ∀ᶠ n in atTop,
      energy0 ≤ (factorData.block n).phase0.energy :=
    (henergyTendsto.eventually
      (eventually_gt_nhds (by
        dsimp only [energyStar, energy0]
        linarith [completion.energy_pos]))).mono fun _ hn ↦ hn.le
  have hmem (n : ℕ) : rho n ∈ Icc
      (orderedCompletionSpectrum hlam completion hcard 1)
      (orderedCompletionSpectrum hlam completion hcard 2) :=
    ⟨(factorData.root0 n).2.1.1.le, (factorData.root0 n).2.1.2.le⟩
  simpa only [sixNodeLowerExceptionalDynamicEnergySlope,
    sixNodeLowerExceptionalEnergySlope, neg_mul, neg_neg] using
    (exists_eventually_abs_scaled_polynomial_div_increment_le
      (p := Lagrange.nodal Finset.univ
        (sixNodeFaceSpectrum 1
          (orderedCompletionSpectrum hlam completion hcard)))
      (x := rho) (H := fun n ↦ (factorData.block n).phase0.energy)
      (S := S)
      (a := orderedCompletionSpectrum hlam completion hcard 1)
      (b := orderedCompletionSpectrum hlam completion hcard 2)
      (xStar := orderedCompletionSpectrum hlam completion hcard 1)
      (H0 := energy0) (Cx := Crho) (CH := Cenergy) (c := -2)
      henergy0 hCrho hCenergy hS hmem hrho henergyLower
      hrhoIncrement henergyIncrement)

/-! ## completion parameter packages -/

/-- The exact scale on the upper exceptional face. -/
def sixNodeUpperExceptionalAdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n *
      |factorData.upperExceptionalPhysicalA n| +
    sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n *
      |factorData.upperExceptionalPhysicalQ n| +
    sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData n

/-- Reflected scale. -/
def sixNodeLowerExceptionalAdaptedQuotientParameterScale
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n *
      |factorData.lowerExceptionalPhysicalA n| +
    sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n *
      |factorData.lowerExceptionalPhysicalQ n| +
    sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData n

theorem SixNodePseudoOrbitFactorSequenceData.upperExceptionalAdaptedQuotientParameterScale_nonnegative
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    0 ≤ sixNodeUpperExceptionalAdaptedQuotientParameterScale
      hlam completion hcard N factorData n := by
  have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 4
    simpa [sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  unfold sixNodeUpperExceptionalAdaptedQuotientParameterScale
  exact add_nonneg
    (add_nonneg
      (mul_nonneg
        (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (abs_nonneg _))
      (mul_nonneg hv (abs_nonneg _)))
    (factorData.upperExceptionalTailEnergy_nonnegative
      hlam completion hcard n)

theorem SixNodePseudoOrbitFactorSequenceData.lowerExceptionalAdaptedQuotientParameterScale_nonnegative
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    0 ≤ sixNodeLowerExceptionalAdaptedQuotientParameterScale
      hlam completion hcard N factorData n := by
  have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n := by
    have h := (factorData.block n).weight_positive (0 : Fin 4) 1
    simpa [sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using h.le
  unfold sixNodeLowerExceptionalAdaptedQuotientParameterScale
  exact add_nonneg
    (add_nonneg
      (mul_nonneg
        (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (abs_nonneg _))
      (mul_nonneg hv (abs_nonneg _)))
    (factorData.lowerExceptionalTailEnergy_nonnegative
      hlam completion hcard n)

/-- Minimal geometric input for the upper coefficient increment:
the shared `f₂`, the moving upper root, and the incoming energy all vary at
the scale. -/
structure SixNodeUpperExceptionalAdaptedQuotientParameterIncrementData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn f₂ : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  f₂IncrementCoeff : ℝ
  rootIncrementCoeff : ℝ
  energyIncrementCoeff : ℝ
  f₂IncrementCoeff_nonnegative : 0 ≤ f₂IncrementCoeff
  rootIncrementCoeff_nonnegative : 0 ≤ rootIncrementCoeff
  energyIncrementCoeff_nonnegative : 0 ≤ energyIncrementCoeff
  f₂_increment : ∀ᶠ n in atTop,
    |f₂ (n + 1) - f₂ n| ≤ f₂IncrementCoeff *
      sixNodeUpperExceptionalAdaptedQuotientParameterScale
        hlam completion hcard N factorData n
  root_increment : ∀ᶠ n in atTop,
    |sigma (n + 1) - sigma n| ≤ rootIncrementCoeff *
      sixNodeUpperExceptionalAdaptedQuotientParameterScale
        hlam completion hcard N factorData n
  energy_increment : ∀ᶠ n in atTop,
    |(factorData.block (n + 1)).phase0.energy -
        (factorData.block n).phase0.energy| ≤ energyIncrementCoeff *
      sixNodeUpperExceptionalAdaptedQuotientParameterScale
        hlam completion hcard N factorData n

/-- Reflected minimal geometric parameter package. -/
structure SixNodeLowerExceptionalAdaptedQuotientParameterIncrementData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn f₂ : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  f₂IncrementCoeff : ℝ
  rootIncrementCoeff : ℝ
  energyIncrementCoeff : ℝ
  f₂IncrementCoeff_nonnegative : 0 ≤ f₂IncrementCoeff
  rootIncrementCoeff_nonnegative : 0 ≤ rootIncrementCoeff
  energyIncrementCoeff_nonnegative : 0 ≤ energyIncrementCoeff
  f₂_increment : ∀ᶠ n in atTop,
    |f₂ (n + 1) - f₂ n| ≤ f₂IncrementCoeff *
      sixNodeLowerExceptionalAdaptedQuotientParameterScale
        hlam completion hcard N factorData n
  root_increment : ∀ᶠ n in atTop,
    |rho (n + 1) - rho n| ≤ rootIncrementCoeff *
      sixNodeLowerExceptionalAdaptedQuotientParameterScale
        hlam completion hcard N factorData n
  energy_increment : ∀ᶠ n in atTop,
    |(factorData.block (n + 1)).phase0.energy -
        (factorData.block n).phase0.energy| ≤ energyIncrementCoeff *
      sixNodeLowerExceptionalAdaptedQuotientParameterScale
        hlam completion hcard N factorData n

namespace SixNodeUpperExceptionalAdaptedQuotientParameterIncrementData

/-- The geometric parameter package supplies the exact upper coefficient
increment structure consumed by the quotient construction. -/
theorem toCoefficientIncrementData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {N : ℕ} {rho sigma rhoReturn sigmaReturn f₂ : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (data : SixNodeUpperExceptionalAdaptedQuotientParameterIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn f₂ factorData)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    Nonempty (SixNodeUpperExceptionalAdaptedQuotientCoefficientIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn f₂ factorData) := by
  obtain ⟨Cell, hCell, hell⟩ :=
    factorData.exists_eventually_upperExceptionalDynamicEnergySlope_increment_le_of_parameterIncrements
      hlam hblock completion hcard hsigma
      data.rootIncrementCoeff_nonnegative
      data.energyIncrementCoeff_nonnegative
      (factorData.upperExceptionalAdaptedQuotientParameterScale_nonnegative
        hlam completion hcard)
      data.root_increment data.energy_increment
  exact ⟨{
    f₂IncrementCoeff := data.f₂IncrementCoeff
    ellIncrementCoeff := Cell
    f₂IncrementCoeff_nonnegative := data.f₂IncrementCoeff_nonnegative
    ellIncrementCoeff_nonnegative := hCell
    f₂_increment := by
      simpa only [sixNodeUpperExceptionalAdaptedQuotientParameterScale] using
        data.f₂_increment
    ell_increment := by
      simpa only [sixNodeUpperExceptionalAdaptedQuotientParameterScale] using hell }⟩

end SixNodeUpperExceptionalAdaptedQuotientParameterIncrementData

namespace SixNodeLowerExceptionalAdaptedQuotientParameterIncrementData

/-- Reflected conversion. -/
theorem toCoefficientIncrementData
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {N : ℕ} {rho sigma rhoReturn sigmaReturn f₂ : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (data : SixNodeLowerExceptionalAdaptedQuotientParameterIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn f₂ factorData)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    Nonempty (SixNodeLowerExceptionalAdaptedQuotientCoefficientIncrementData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn f₂ factorData) := by
  obtain ⟨Cell, hCell, hell⟩ :=
    factorData.exists_eventually_lowerExceptionalDynamicEnergySlope_increment_le_of_parameterIncrements
      hlam hblock completion hcard hrho
      data.rootIncrementCoeff_nonnegative
      data.energyIncrementCoeff_nonnegative
      (factorData.lowerExceptionalAdaptedQuotientParameterScale_nonnegative
        hlam completion hcard)
      data.root_increment data.energy_increment
  exact ⟨{
    f₂IncrementCoeff := data.f₂IncrementCoeff
    ellIncrementCoeff := Cell
    f₂IncrementCoeff_nonnegative := data.f₂IncrementCoeff_nonnegative
    ellIncrementCoeff_nonnegative := hCell
    f₂_increment := by
      simpa only [sixNodeLowerExceptionalAdaptedQuotientParameterScale] using
        data.f₂_increment
    ell_increment := by
      simpa only [sixNodeLowerExceptionalAdaptedQuotientParameterScale] using hell }⟩

end SixNodeLowerExceptionalAdaptedQuotientParameterIncrementData

end

end ProofProject
