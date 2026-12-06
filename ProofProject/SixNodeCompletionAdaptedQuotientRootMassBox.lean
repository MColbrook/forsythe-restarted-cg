module

public import ProofProject.SixNodeCompletionAdaptedQuotientRootMassKappaAdapter

@[expose] public section


/-!
# The compact root--mass rectangle

The exceptional selected coefficient must be uniform in the labelled root
whose convergence is not assumed. Both roots nevertheless remain in their
fixed spectral intervals, while the omitted mass tends to zero. This file
packages the resulting compact convex rectangle and the eventual membership
needed by the uniform `ContDiffOn` root--mass adapter.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- Closed root rectangle times the physical mass interval. -/
def sixNodeAdaptedQuotientRootMassBox (mu : Fin 6 → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc (mu 1) (mu 2) ×ˢ Icc (mu 3) (mu 4)) ×ˢ Icc 0 1

theorem sixNodeAdaptedQuotientRootMassBox_convex (mu : Fin 6 → ℝ) :
    Convex ℝ (sixNodeAdaptedQuotientRootMassBox mu) := by
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _)

theorem sixNodeAdaptedQuotientRootMassBox_compact (mu : Fin 6 → ℝ) :
    IsCompact (sixNodeAdaptedQuotientRootMassBox mu) := by
  exact (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

namespace SixNodePseudoOrbitFactorSequenceData

/-- On the upper exceptional branch, the full root--mass state eventually
lies in the fixed compact rectangle, without any convergence hypothesis on the lower root. -/
theorem eventually_upperExceptional_rootMass_mem_AdaptedQuotientBox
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 4))) :
    ∀ᶠ n in atTop,
      ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n) ∈
        sixNodeAdaptedQuotientRootMassBox
          (orderedCompletionSpectrum hlam completion hcard) := by
  have hv0 := factorData.upperExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hsigma
  have hvOne : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hv0).mono
      fun _ hn ↦ (le_abs_self _).trans hn
  filter_upwards [hvOne] with n hvn
  have hvNonneg : 0 ≤ sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n := by
    simpa [sixNodeUpperExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
  change
    (rho n ∈ Icc
        (orderedCompletionSpectrum hlam completion hcard 1)
        (orderedCompletionSpectrum hlam completion hcard 2) ∧
      sigma n ∈ Icc
        (orderedCompletionSpectrum hlam completion hcard 3)
        (orderedCompletionSpectrum hlam completion hcard 4)) ∧
      sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n ∈ Icc 0 1
  exact ⟨⟨⟨(factorData.root0 n).2.1.1.le,
      (factorData.root0 n).2.1.2.le⟩,
    ⟨(factorData.root0 n).2.2.1.le,
      (factorData.root0 n).2.2.2.le⟩⟩,
    ⟨hvNonneg, hvn⟩⟩

/-- Reflected compact-box membership on the lower exceptional branch. -/
theorem eventually_lowerExceptional_rootMass_mem_AdaptedQuotientBox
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
      (nhds (orderedCompletionSpectrum hlam completion hcard 1))) :
    ∀ᶠ n in atTop,
      ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n) ∈
        sixNodeAdaptedQuotientRootMassBox
          (orderedCompletionSpectrum hlam completion hcard) := by
  have hv0 := factorData.lowerExceptionalOmittedMass_tendsto_zero
    hlam hblock completion hcard hrho
  have hvOne : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n ≤ 1 :=
    (eventually_abs_le_one_of_tendsto_zero hv0).mono
      fun _ hn ↦ (le_abs_self _).trans hn
  filter_upwards [hvOne] with n hvn
  have hvNonneg : 0 ≤ sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n := by
    simpa [sixNodeLowerExceptionalOmittedMass,
      sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
  change
    (rho n ∈ Icc
        (orderedCompletionSpectrum hlam completion hcard 1)
        (orderedCompletionSpectrum hlam completion hcard 2) ∧
      sigma n ∈ Icc
        (orderedCompletionSpectrum hlam completion hcard 3)
        (orderedCompletionSpectrum hlam completion hcard 4)) ∧
      sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n ∈ Icc 0 1
  exact ⟨⟨⟨(factorData.root0 n).2.1.1.le,
      (factorData.root0 n).2.1.2.le⟩,
    ⟨(factorData.root0 n).2.2.1.le,
      (factorData.root0 n).2.2.2.le⟩⟩,
    ⟨hvNonneg, hvn⟩⟩

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
