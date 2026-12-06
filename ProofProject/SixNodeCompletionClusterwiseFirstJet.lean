module

public import ProofProject.CompactSubsequenceUniformMultiplier
public import ProofProject.SixNodeCompletionAdaptedQuotientSeparatedRootBudget

@[expose] public section


/-!
# Clusterwise form of the exceptional root first jets

The boundary Taylor theorem is pointwise at a limiting simplex weight.  A
global choice of charts or Taylor constants is unnecessary: it suffices to
prove the quadratic root-increment estimate on every convergent
subsequence.  Compactness then supplies one eventual constant on the
original completion tail.
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

/-- Subsequence-local upper input. The constant may depend on the
subsequence and its limiting simplex weight. -/
def SixNodeCompletionUpperClusterwiseRawRootIncrementFirstJetProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ external,
      ThreeStepCompletionNeutralIndex completion external →
      lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 0)
        (orderedCompletionSpectrum hlam completion hcard 1) →
      (∀ k ∈ threeStepCompletionNeutralIndices completion,
        lam k < orderedCompletionSpectrum hlam completion hcard 3) →
      Tendsto sigma atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
      ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
        StrictMono phi →
        Tendsto (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + phi n)) atTop (nhds base) →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
          |(rhoReturn (phi n) - rho (phi n)) -
            sixNodeUpperExceptionalDynamicRootIncrementFirstJet
              hlam completion hcard factorData (phi n)| ≤
            K * fiveNodeCompletionEnergyDefect
              completion (N + phi n) ^ 2

/-- Reflected subsequence-local lower input. -/
def SixNodeCompletionLowerClusterwiseRawRootIncrementFirstJetProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ external,
      ThreeStepCompletionNeutralIndex completion external →
      lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 4)
        (orderedCompletionSpectrum hlam completion hcard 5) →
      (∀ k ∈ threeStepCompletionNeutralIndices completion,
        orderedCompletionSpectrum hlam completion hcard 2 < lam k) →
      Tendsto rho atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
      ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
        StrictMono phi →
        Tendsto (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + phi n)) atTop (nhds base) →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
          |(sigmaReturn (phi n) - sigma (phi n)) -
            sixNodeLowerExceptionalDynamicRootIncrementFirstJet
              hlam completion hcard factorData (phi n)| ≤
            K * fiveNodeCompletionEnergyDefect
              completion (N + phi n) ^ 2

theorem completionFactorWeight_mem_stdSimplex
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (n : ℕ) :
    orderedCompletionRetraction hlam completion hcard (N + n) ∈
      stdSimplex ℝ (Fin 6) := by
  constructor
  · intro i
    simpa [sixNodeCanonicalWeightOrbit] using
      ((factorData.block n).weight_positive (0 : Fin 4) i).le
  · simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_sum (0 : Fin 4)

/-- Compactness upgrades the clusterwise upper Taylor statement to the
completion-tail provider consumed by the separated root budget. -/
theorem
    SixNodeCompletionUpperClusterwiseRawRootIncrementFirstJetProvider.toGlobal
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider :
      SixNodeCompletionUpperClusterwiseRawRootIncrementFirstJetProvider
        hlam completion hcard) :
    SixNodeCompletionUpperRawRootIncrementFirstJetProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external
    hneutral hexternal hside hsigma
  apply exists_eventually_mul_bound_of_convergent_simplex_subsequence_bounds
    (z := fun n ↦ orderedCompletionRetraction
      hlam completion hcard (N + n))
    (a := fun n ↦
      |(rhoReturn n - rho n) -
        sixNodeUpperExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n|)
    (b := fun n ↦
      fiveNodeCompletionEnergyDefect completion (N + n) ^ 2)
  · exact completionFactorWeight_mem_stdSimplex factorData
  · exact fun n ↦ sq_nonneg _
  · intro phi base hphi hbase
    exact provider factorData external hneutral hexternal hside hsigma
      phi base hphi hbase

/-- Reflected compactness upgrade. -/
theorem
    SixNodeCompletionLowerClusterwiseRawRootIncrementFirstJetProvider.toGlobal
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider :
      SixNodeCompletionLowerClusterwiseRawRootIncrementFirstJetProvider
        hlam completion hcard) :
    SixNodeCompletionLowerRawRootIncrementFirstJetProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external
    hneutral hexternal hside hrho
  apply exists_eventually_mul_bound_of_convergent_simplex_subsequence_bounds
    (z := fun n ↦ orderedCompletionRetraction
      hlam completion hcard (N + n))
    (a := fun n ↦
      |(sigmaReturn n - sigma n) -
        sixNodeLowerExceptionalDynamicRootIncrementFirstJet
          hlam completion hcard factorData n|)
    (b := fun n ↦
      fiveNodeCompletionEnergyDefect completion (N + n) ^ 2)
  · exact completionFactorWeight_mem_stdSimplex factorData
  · exact fun n ↦ sq_nonneg _
  · intro phi base hphi hbase
    exact provider factorData external hneutral hexternal hside hrho
      phi base hphi hbase

end

end ProofProject
