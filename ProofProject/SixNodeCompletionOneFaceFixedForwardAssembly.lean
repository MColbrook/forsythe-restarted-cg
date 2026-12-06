module

public import ProofProject.SixNodeCompletionOneFaceCoprimeFixedForward
public import ProofProject.SixNodeCubicGcdTrichotomy
public import ProofProject.SixNodeCompletionNeutralFreeFixedForwardAssembly

@[expose] public section


/-!
# GCD assembly for the unique-zero fixed-forward provider

At a one-face completion cluster, unequal canonical cubics split into the
coprime, linear-GCD, and quadratic-GCD cases.  The coprime case is already
complete.  This module exposes only the two collision laws and the self-dual
law as residual inputs and assembles the completion-wide provider.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- One-face fixed-forward law on the proper linear-GCD stratum. -/
def SixNodeCompletionOneFaceLinearGcdFixedForwardProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ (base : Fin 6 → ℝ),
    ∀ hw : MapClusterPt base atTop
      (orderedCompletionRetraction hlam completion hcard),
    ∀ cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy,
    (∃! alpha : Fin 6, base alpha = 0) →
    ∀ {G A B : Polynomial ℝ},
    G.IsMonicOfDegree 1 → A.IsMonicOfDegree 2 → B.IsMonicOfDegree 2 →
    sixNodeCanonicalCubic
        (orderedCompletionSpectrum hlam completion hcard) base = G * A →
    sixNodeCanonicalCubic
        (orderedCompletionSpectrum hlam completion hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam completion hcard) base) =
      G * B →
    IsCoprime A B →
    ∀ {m : ℝ}, m < 1 →
      Nonempty (SixNodeClusterSubsequenceFixedForwardData
        factorData base m)

/-- One-face fixed-forward law on the proper quadratic-GCD stratum. -/
def SixNodeCompletionOneFaceQuadraticGcdFixedForwardProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ (base : Fin 6 → ℝ),
    ∀ hw : MapClusterPt base atTop
      (orderedCompletionRetraction hlam completion hcard),
    ∀ cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy,
    (∃! alpha : Fin 6, base alpha = 0) →
    ∀ {G A B : Polynomial ℝ},
    G.IsMonicOfDegree 2 → A.IsMonicOfDegree 1 → B.IsMonicOfDegree 1 →
    sixNodeCanonicalCubic
        (orderedCompletionSpectrum hlam completion hcard) base = G * A →
    sixNodeCanonicalCubic
        (orderedCompletionSpectrum hlam completion hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam completion hcard) base) =
      G * B →
    IsCoprime A B →
    ∀ {m : ℝ}, m < 1 →
      Nonempty (SixNodeClusterSubsequenceFixedForwardData
        factorData base m)

/-- One-face fixed-forward law at a self-dual limiting cubic pair. -/
def SixNodeCompletionOneFaceSelfDualFixedForwardProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ (base : Fin 6 → ℝ),
    ∀ hw : MapClusterPt base atTop
      (orderedCompletionRetraction hlam completion hcard),
    ∀ cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy,
    (∃! alpha : Fin 6, base alpha = 0) →
    threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd →
    ∀ {m : ℝ}, m < 1 →
      Nonempty (SixNodeClusterSubsequenceFixedForwardData
        factorData base m)

/-- GCD trichotomy and the completed coprime theorem assemble the full
one-face fixed-forward provider. -/
theorem sixNodeCompletionOneFaceFixedForwardProvider_of_gcdGeometry
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hlinear : SixNodeCompletionOneFaceLinearGcdFixedForwardProvider
      hlam completion hcard)
    (hquadratic : SixNodeCompletionOneFaceQuadraticGcdFixedForwardProvider
      hlam completion hcard)
    (hselfDual : SixNodeCompletionOneFaceSelfDualFixedForwardProvider
      hlam completion hcard) :
    SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData base hw cluster
    hunique m hm
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by omega) (N + n)
  have henergy : 0 < threeStepWeightEnergy mu base := by
    rw [cluster.energy_eq]
    exact completion.energy_pos
  by_cases hself : threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd
  · exact hselfDual factorData base hw cluster hunique hself hm
  have hcubicNe : sixNodeCanonicalCubic mu base ≠
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hself
  rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
      (sixNodeCanonicalCubic_isMonicOfDegree mu base)
      (sixNodeCanonicalCubic_isMonicOfDegree mu
        (threeStepWeightMap mu base)) hcubicNe with
      hcoprime | hlinearCase | hquadraticCase
  · exact
      SixNodeClusterSubsequenceFixedForwardData.nonempty_of_uniqueZero_coprime
        hord factorData (fun n ↦ (hwSimplex n).2)
          (fun n i ↦ (hwSimplex n).1 i) cluster henergy hunique hcoprime hm
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinearCase
    exact hlinear factorData base hw cluster hunique hG hA hB hPA hQB
      hAB hm
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadraticCase
    exact hquadratic factorData base hw cluster hunique hG hA hB hPA hQB
      hAB hm

end

end ProofProject
