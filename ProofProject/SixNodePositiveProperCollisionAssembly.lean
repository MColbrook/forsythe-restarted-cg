module

public import ProofProject.SixNodePositiveLinearGcdFixedForward
public import ProofProject.SixNodePositiveQuadraticGcdFixedForwardConditional
public import ProofProject.SixNodeCubicGcdTrichotomy

@[expose] public section


/-!
# Positive proper-collision assembly

The GCD trichotomy reduces every positive unequal non-coprime cubic pair to
the already-completed linear-GCD branch or to one quadratic-GCD local law.
This file makes that reduction explicit at the completion-provider boundary.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Sequence local law needed on the positive quadratic-GCD
stratum. Its hypotheses are exactly the outputs of the cubic GCD
trichotomy together with the fixed-pair cluster geometry. -/
def SixNodePositiveQuadraticGcdFixedForwardLaw : Prop :=
  ∀ {lam base : Fin 6 → ℝ},
    ∀ {w : ℕ → Fin 6 → ℝ},
    ∀ {rhoSeq sigmaSeq rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ data : SixNodePseudoOrbitFactorSequenceData
      lam w rhoSeq sigmaSeq rhoReturn sigmaReturn,
    (∀ n, ∑ i : Fin 6, w n i = 1) →
    SixNodeStrictOrder lam →
    (∀ i, 0 < base i) →
    (∑ i : Fin 6, base i = 1) →
    (sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) →
    ∀ {rho sigma : ℝ},
    sixNodeExplicitRecoveredQuadratic lam base =
        (X - C rho) * (X - C sigma) →
    rho ∈ Ioo (lam 1) (lam 2) →
    sigma ∈ Ioo (lam 3) (lam 4) →
    ∀ {G A B : Polynomial ℝ},
    G.IsMonicOfDegree 2 → A.IsMonicOfDegree 1 → B.IsMonicOfDegree 1 →
    sixNodeCanonicalCubic lam base = G * A →
    sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B →
    IsCoprime A B →
    ∀ {m : ℝ}, m < 1 →
      Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m)

/-- Purely geometric chart law on the positive quadratic-GCD stratum. -/
def SixNodePositiveQuadraticGcdNormalCrossingChartLaw : Prop :=
  ∀ {lam base : Fin 6 → ℝ},
    SixNodeStrictOrder lam →
    (∀ i, 0 < base i) →
    (∑ i : Fin 6, base i = 1) →
    (sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) →
    ∀ {rho sigma : ℝ},
    sixNodeExplicitRecoveredQuadratic lam base =
        (X - C rho) * (X - C sigma) →
    rho ∈ Ioo (lam 1) (lam 2) →
    sigma ∈ Ioo (lam 3) (lam 4) →
    ∀ {G A B : Polynomial ℝ},
    G.IsMonicOfDegree 2 → A.IsMonicOfDegree 1 → B.IsMonicOfDegree 1 →
    sixNodeCanonicalCubic lam base = G * A →
    sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B →
    IsCoprime A B →
    ∃ lowerHorizontal upperHorizontal : SixNodeProbabilityTangent → ℝ,
      Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
        (sixNodePositiveTangentCurrentLowerNormal lam base)
        (sixNodePositiveTangentCurrentUpperNormal lam base)
        lowerHorizontal 0) ∧
      Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
        (sixNodePositiveTangentCurrentUpperNormal lam base)
        (sixNodePositiveTangentCurrentLowerNormal lam base)
        upperHorizontal 0)

/-- The geometric chart law implies the sequence quadratic-GCD
fixed-forward law. -/
theorem sixNodePositiveQuadraticGcdFixedForwardLaw_of_normalCrossingCharts
    (hcharts : SixNodePositiveQuadraticGcdNormalCrossingChartLaw) :
    SixNodePositiveQuadraticGcdFixedForwardLaw := by
  intro lam base w rhoSeq sigmaSeq rhoReturn sigmaReturn data hwSum hord
    hbase hsum hfixed rho sigma hK hrho hsigma G A B hG hA hB hPA hQB
      hcoprime m hm
  obtain ⟨lowerHorizontal, upperHorizontal, ⟨lowerChart⟩, ⟨upperChart⟩⟩ :=
    hcharts hord hbase hsum hfixed hK hrho hsigma hG hA hB hPA hQB
      hcoprime
  exact
    SixNodeClusterSubsequenceFixedForwardData.nonempty_of_positiveQuadraticGcd_of_normalCrossingCharts
      hord data hwSum hbase hsum hfixed hK hrho hsigma hG hA hB hPA hQB
        hcoprime lowerChart upperChart hm

/-- Linear-GCD control plus the quadratic-GCD local law gives the complete
positive proper-collision provider used by restart three. -/
theorem
    sixNodeCompletionPositiveProperCollisionFixedForwardProvider_of_quadraticGcdLaw
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hquadratic : SixNodePositiveQuadraticGcdFixedForwardLaw) :
    SixNodeCompletionPositiveProperCollisionFixedForwardProvider
      hlam completion hcard := by
  intro N rhoSeq sigmaSeq rhoReturn sigmaReturn factorData base _hw
    cluster hbase hlimitNe hnotCoprime m hm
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
  have hlower : cluster.lowerRoot ∈ Ioo (mu 1) (mu 2) := by
    have hneLeft : cluster.lowerRoot ≠ mu 1 := by
      intro heq
      have hz : base 1 = 0 :=
        (cluster.zero_iff 1).2 (Or.inl heq.symm)
      exact (hbase 1).ne' hz
    have hneRight : cluster.lowerRoot ≠ mu 2 := by
      intro heq
      have hz : base 2 = 0 :=
        (cluster.zero_iff 2).2 (Or.inl heq.symm)
      exact (hbase 2).ne' hz
    exact ⟨lt_of_le_of_ne cluster.lowerRoot_mem.1 hneLeft.symm,
      lt_of_le_of_ne cluster.lowerRoot_mem.2 hneRight⟩
  have hupper : cluster.upperRoot ∈ Ioo (mu 3) (mu 4) := by
    have hneLeft : cluster.upperRoot ≠ mu 3 := by
      intro heq
      have hz : base 3 = 0 :=
        (cluster.zero_iff 3).2 (Or.inr heq.symm)
      exact (hbase 3).ne' hz
    have hneRight : cluster.upperRoot ≠ mu 4 := by
      intro heq
      have hz : base 4 = 0 :=
        (cluster.zero_iff 4).2 (Or.inr heq.symm)
      exact (hbase 4).ne' hz
    exact ⟨lt_of_le_of_ne cluster.upperRoot_mem.1 hneLeft.symm,
      lt_of_le_of_ne cluster.upperRoot_mem.2 hneRight⟩
  have hcubicNe : sixNodeCanonicalCubic mu base ≠
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hlimitNe
  have hPmonic := sixNodeCanonicalCubic_isMonicOfDegree mu base
  have hQmonic := sixNodeCanonicalCubic_isMonicOfDegree mu
    (threeStepWeightMap mu base)
  rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
      hPmonic hQmonic hcubicNe with hcoprime | hlinear | hquadraticCase
  · exact (hnotCoprime hcoprime).elim
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
    exact
      SixNodeClusterSubsequenceFixedForwardData.nonempty_of_positiveLinearGcd
        hord factorData (fun n ↦ (hwSimplex n).2) hbase
          cluster.weight_sum cluster.fixedSheet cluster.recovered_eq
            hlower hupper hG hA hB hPA hQB hAB hm
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadraticCase
    exact hquadratic factorData (fun n ↦ (hwSimplex n).2) hord hbase
      cluster.weight_sum cluster.fixedSheet cluster.recovered_eq
        hlower hupper hG hA hB hPA hQB hAB hm

end

end ProofProject
