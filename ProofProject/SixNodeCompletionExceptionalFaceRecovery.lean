module

public import ProofProject.SixNodeCompletionRootRecovery

@[expose] public section


/-!
# Vanishing completion weight at either exceptional root face

This module treats the elementary first step of the exceptional-face estimates. The exact
six-node recovery formula shows that, when one labelled root reaches the
corresponding outer endpoint, the omitted ordered completion weight tends
to zero. The other labelled root is used only through its fixed compact
root interval; no convergence of that root is assumed.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem recoveryCoordinate_tendsto_zero_of_bounded_firstGap
    {mu : Fin 6 → ℝ} {i : Fin 6}
    {w energy firstRoot secondRoot cubicEval : ℕ → ℝ}
    {energyStar cubicEvalStar : ℝ}
    (henergy : Tendsto energy atTop (nhds energyStar))
    (hcubic : Tendsto cubicEval atTop (nhds cubicEvalStar))
    (hcubicNe : cubicEvalStar ≠ 0)
    (hrecovery : ∀ n,
      w n = energy n * sixNodeNodalWeight mu i *
        ((mu i - firstRoot n) * (mu i - secondRoot n)) /
          cubicEval n)
    (hfirstBound : ∃ C : ℝ,
      ∀ᶠ n in atTop, |mu i - firstRoot n| ≤ C)
    (hsecond : Tendsto secondRoot atTop (nhds (mu i))) :
    Tendsto w atTop (nhds 0) := by
  have hsecondGap : Tendsto (fun n ↦ mu i - secondRoot n)
      atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ mu i) atTop (nhds (mu i))).sub hsecond
  obtain ⟨C, hC⟩ := hfirstBound
  have hgaps : Tendsto
      (fun n ↦ (mu i - firstRoot n) * (mu i - secondRoot n))
      atTop (nhds 0) :=
    bdd_le_mul_tendsto_zero' C hC hsecondGap
  have hprefactor : Tendsto
      (fun n ↦ energy n * sixNodeNodalWeight mu i / cubicEval n)
      atTop
      (nhds (energyStar * sixNodeNodalWeight mu i / cubicEvalStar)) :=
    (henergy.mul tendsto_const_nhds).div hcubic hcubicNe
  have hproduct : Tendsto
      (fun n ↦
        (energy n * sixNodeNodalWeight mu i / cubicEval n) *
          ((mu i - firstRoot n) * (mu i - secondRoot n)))
      atTop (nhds 0) := by
    simpa using hprefactor.mul hgaps
  refine hproduct.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [hrecovery n]
  ring

namespace SixNodePseudoOrbitFactorSequenceData

/-- At the upper exceptional face `sigma → mu 4`, the omitted weight at
ordered node `4` tends to zero.  No limit of `rho` is needed. -/
theorem upperExceptional_omittedWeight_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam data hcard 4))) :
    Tendsto
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n) 4)
      atTop (nhds 0) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → ℝ := fun n ↦
    orderedCompletionRetraction hlam data hcard (N + n) 4
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu
    (orderedCompletionRetraction hlam data hcard (N + n))
  let cubicEval : ℕ → ℝ := fun n ↦
    (sixNodeCanonicalCubic mu
      (orderedCompletionRetraction hlam data hcard (N + n))).eval (mu 4)
  have henergy : Tendsto energy atTop (nhds data.energy) := by
    have h := data.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [energy, mu, Function.comp_def, Nat.add_comm] using htail
  have hcoeff : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        (orderedCompletionRetraction hlam data hcard (N + n))) atTop
      (nhds data.cEven) := by
    have h := data.ordered_retraction_coefficients_tendsto_even
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [mu, Function.comp_def, Nat.add_comm] using htail
  have hcubic : Tendsto cubicEval atTop
      (nhds (threeStepLimitEval data.cEven (mu 4))) := by
    simpa [cubicEval, sixNodeCanonicalCubic_eval,
      threeStepWeightEval] using
        tendsto_threeStepLimitEval_of_coefficients hcoeff (mu 4)
  have hcubicNe : threeStepLimitEval data.cEven (mu 4) ≠ 0 := by
    simpa [mu] using data.ordered_even_eval_ne_zero hlam hcard 4
  apply recoveryCoordinate_tendsto_zero_of_bounded_firstGap
      (mu := mu) (i := (4 : Fin 6))
      (w := w) (energy := energy) (firstRoot := rho)
      (secondRoot := sigma) (cubicEval := cubicEval)
      henergy hcubic hcubicNe
  · intro n
    simpa [w, energy, cubicEval, mu] using
      factorData.orderedCompletionRetraction_recovery_formula
        hlam data hcard n 4
  · refine ⟨mu 4 - mu 1, Eventually.of_forall fun n ↦ ?_⟩
    have hrhoLo := (factorData.root0 n).2.1.1
    have hrhoHi := (factorData.root0 n).2.1.2
    have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
    have h14 : mu 1 < mu 4 := hstrict (by decide)
    have h24 : mu 2 < mu 4 := hstrict (by decide)
    rw [abs_of_nonneg (sub_nonneg.mpr (hrhoHi.trans h24).le)]
    linarith
  · simpa [mu] using hsigma

/-- Reflected statement: at `rho → mu 1`, the omitted weight at ordered
node `1` tends to zero, without assuming a limit of `sigma`. -/
theorem lowerExceptional_omittedWeight_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam data hcard)
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam data hcard 1))) :
    Tendsto
      (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n) 1)
      atTop (nhds 0) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → ℝ := fun n ↦
    orderedCompletionRetraction hlam data hcard (N + n) 1
  let energy : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu
    (orderedCompletionRetraction hlam data hcard (N + n))
  let cubicEval : ℕ → ℝ := fun n ↦
    (sixNodeCanonicalCubic mu
      (orderedCompletionRetraction hlam data hcard (N + n))).eval (mu 1)
  have henergy : Tendsto energy atTop (nhds data.energy) := by
    have h := data.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [energy, mu, Function.comp_def, Nat.add_comm] using htail
  have hcoeff : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        (orderedCompletionRetraction hlam data hcard (N + n))) atTop
      (nhds data.cEven) := by
    have h := data.ordered_retraction_coefficients_tendsto_even
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa [mu, Function.comp_def, Nat.add_comm] using htail
  have hcubic : Tendsto cubicEval atTop
      (nhds (threeStepLimitEval data.cEven (mu 1))) := by
    simpa [cubicEval, sixNodeCanonicalCubic_eval,
      threeStepWeightEval] using
        tendsto_threeStepLimitEval_of_coefficients hcoeff (mu 1)
  have hcubicNe : threeStepLimitEval data.cEven (mu 1) ≠ 0 := by
    simpa [mu] using data.ordered_even_eval_ne_zero hlam hcard 1
  apply recoveryCoordinate_tendsto_zero_of_bounded_firstGap
      (mu := mu) (i := (1 : Fin 6))
      (w := w) (energy := energy) (firstRoot := sigma)
      (secondRoot := rho) (cubicEval := cubicEval)
      henergy hcubic hcubicNe
  · intro n
    have hrec :=
      factorData.orderedCompletionRetraction_recovery_formula
        hlam data hcard n 1
    simpa [w, energy, cubicEval, mu, mul_comm] using hrec
  · refine ⟨mu 4 - mu 1, Eventually.of_forall fun n ↦ ?_⟩
    have hsigmaLo := (factorData.root0 n).2.2.1
    have hsigmaHi := (factorData.root0 n).2.2.2
    have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
    have h13 : mu 1 < mu 3 := hstrict (by decide)
    have h14 : mu 1 < mu 4 := hstrict (by decide)
    rw [abs_of_nonpos (sub_nonpos.mpr (h13.trans hsigmaLo).le)]
    linarith
  · simpa [mu] using hrho

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
