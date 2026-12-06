module

public import ProofProject.SixNodeCleanFactorCoordinateFixedForwardSampling
public import ProofProject.SixNodeCompletionNeutralFreeActualClosure
public import ProofProject.SixNodeCompletionDynamicSamplerClosure
public import ProofProject.SixNodeCompletionTwoFaceReturnTransverseProductProvider

@[expose] public section


/-!
# Cluster assembly for neutral-free fixed-forward control

The positive coprime cluster is discharged in the full factor-coordinate
chart. At a two-face cluster with unequal limiting cubics, the
existing completion input already gives the stronger
fixed-multiplier germ (not merely the multiplier-zero forward law).

Consequently the completion-wide compactness argument leaves exactly three
local geometries: a unique zero face, a positive proper common-factor
collision, and the fully self-dual limit. They are exposed separately so
that collision and boundary constructions can be plugged in without
re-proving any compactness or sampling.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Fixed-multiplier data at every unique-zero completion cluster. -/
def SixNodeCompletionOneFaceFixedForwardProvider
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
        ∀ {m : ℝ}, m < 1 →
          Nonempty (SixNodeClusterSubsequenceFixedForwardData
            factorData base m)

/-- Fixed-multiplier data at positive, unequal, non-coprime fixed pairs. -/
def SixNodeCompletionPositiveProperCollisionFixedForwardProvider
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
      (∀ i, 0 < base i) →
      threeStepLimitPolynomial completion.cEven ≠
        threeStepLimitPolynomial completion.cOdd →
      ¬ IsCoprime (sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam completion hcard) base)
        (sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam completion hcard)
            (threeStepWeightMap
              (orderedCompletionSpectrum hlam completion hcard) base)) →
        ∀ {m : ℝ}, m < 1 →
          Nonempty (SixNodeClusterSubsequenceFixedForwardData
            factorData base m)

/-- Fixed-multiplier data at the fully self-dual limiting cubic pair. -/
def SixNodeCompletionSelfDualFixedForwardProvider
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
      threeStepLimitPolynomial completion.cEven =
        threeStepLimitPolynomial completion.cOdd →
        ∀ {m : ℝ}, m < 1 →
          Nonempty (SixNodeClusterSubsequenceFixedForwardData
            factorData base m)

namespace SixNodeClusterSubsequenceFixedForwardData

/-- The fixed-multiplier statement at `m = 0` is exactly the ordinary
forward-sign statement.  Keeping this adapter explicit lets the completion
assembly obtain the neutral one-face input from the stronger endpoint-jet
theorem instead of carrying a second, logically redundant provider. -/
theorem nonempty_subsequenceForward_of_fixedZero
    {lam base : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (hfixed : Nonempty
      (SixNodeClusterSubsequenceFixedForwardData data base 0)) :
    Nonempty (SixNodeClusterSubsequenceForwardData data base) := by
  obtain ⟨fixed⟩ := hfixed
  refine ⟨⟨?_⟩⟩
  intro phi hphi hbase
  obtain ⟨hlower, hupper⟩ := fixed.forward phi hphi hbase
  constructor
  · filter_upwards [hlower] with n hn
    intro hnonneg
    simpa using hn hnonneg
  · filter_upwards [hupper] with n hn
    intro hnonneg
    simpa using hn hnonneg

/-- An existing completion two-face input gives fixed-multiplier control as
soon as the two limiting cubics are unequal. Neutrality is not used: its
only role in the consumer was to prove this inequality of cubics. -/
theorem nonempty_of_twoFaceInput_of_limitCubics_ne
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {base : Fin 6 → ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy)
    (hne : threeStepLimitPolynomial completion.cEven ≠
      threeStepLimitPolynomial completion.cOdd)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard) w
      rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (input : SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
      hlam completion hcard cluster)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData
      factorData base m) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hcubicNe : sixNodeCanonicalCubic mu base ≠
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hne
  have henergy : threeStepWeightEnergy mu base ≠ 0 := by
    rw [cluster.energy_eq]
    exact completion.energy_pos.ne'
  obtain ⟨core⟩ :=
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_ne_and_quadraticGcdCase
      hmono.injective input.gamma_ne_beta input.gamma_ne_pivot
        input.beta_ne_pivot input.order input.base_gamma input.base_beta
          input.base_retained cluster.weight_sum cluster.det_ne henergy
            cluster.next_det_ne cluster.next_energy_pos.ne'
              cluster.fixedSheet hcubicNe input.quadratic
  obtain ⟨products⟩ := input.transverseProduct core
  have henergyPos : 0 < threeStepWeightEnergy mu base := by
    rw [cluster.energy_eq]
    exact completion.energy_pos
  obtain ⟨hlower, hupper⟩ := core.eventually_forward_of_transverseProduct_products
    hord cluster.weight_nonneg cluster.det_ne henergyPos
      cluster.next_det_ne cluster.next_energy_pos cluster.fixedSheet
      input.gamma_ne_beta input.base_gamma input.base_beta
      cluster.lowerRoot_mem cluster.upperRoot_mem
      products.lowerUnit_pos products.upperUnit_pos
      products.lower_product products.upper_product hm
  let germ : SixNodeSignedEndpointRawFixedForwardGermData mu base m := {
    gamma := input.gamma
    beta := input.beta
    pivot := input.pivot
    base_gamma := input.base_gamma
    base_beta := input.base_beta
    gamma_ne_beta := input.gamma_ne_beta
    gamma_ne_pivot := input.gamma_ne_pivot
    beta_ne_pivot := input.beta_ne_pivot
    base_sum := cluster.weight_sum
    lower_forward := hlower
    upper_forward := hupper }
  exact nonempty_of_rawSignedEndpointGerm
    hord factorData hwSum hwNonneg germ

end SixNodeClusterSubsequenceFixedForwardData

/-- Forget the multiplier in a completion-wide one-face provider by
specializing it to zero. -/
theorem SixNodeCompletionOneFaceFixedForwardProvider.toForwardProvider
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (hone : SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard) :
    SixNodeCompletionOneFaceForwardProvider hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData base hw cluster hunique
  exact
    SixNodeClusterSubsequenceFixedForwardData.nonempty_subsequenceForward_of_fixedZero
      (hone factorData base hw cluster hunique (m := 0) (by norm_num))

/-- Compactness plus the already-proved positive-coprime and unequal
two-face branches reduce neutral-free fixed-forward control to exactly the
three residual local providers displayed above. -/
theorem sixNodeCompletionNeutralFreeFixedForwardProvider_of_clusterGeometry
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hone : SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard)
    (hpositiveCollision :
      SixNodeCompletionPositiveProperCollisionFixedForwardProvider
        hlam completion hcard)
    (hselfDual : SixNodeCompletionSelfDualFixedForwardProvider
      hlam completion hcard) :
    SixNodeCompletionNeutralFreeFixedForwardProvider
      hlam completion hcard := by
  intro _hneutral N rho sigma rhoReturn sigmaReturn factorData m hm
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
  apply factorData.eventually_fixedForward_of_clusterwise_subsequence
    (fun n ↦ (hwSimplex n).2) (fun n ↦ (hwSimplex n).1)
  intro base hwTail
  have hwOriginal : MapClusterPt base atTop
      (orderedCompletionRetraction hlam completion hcard) := by
    have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat N
    exact hwTail.of_comp (by
      simpa only [w, Function.comp_def] using hshift)
  obtain ⟨cluster⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hwOriginal
  by_cases hself : threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd
  · exact hselfDual factorData base hwOriginal cluster hself hm
  by_cases hpositive : ∀ i, 0 < base i
  · by_cases hcoprime : IsCoprime
        (sixNodeCanonicalCubic mu base)
        (sixNodeCanonicalCubic mu (threeStepWeightMap mu base))
    · have hlower : cluster.lowerRoot ∈ Ioo (mu 1) (mu 2) := by
        have hneLeft : cluster.lowerRoot ≠ mu 1 := by
          intro heq
          have hz : base 1 = 0 := (cluster.zero_iff 1).2
            (Or.inl heq.symm)
          exact (hpositive 1).ne' hz
        have hneRight : cluster.lowerRoot ≠ mu 2 := by
          intro heq
          have hz : base 2 = 0 := (cluster.zero_iff 2).2
            (Or.inl heq.symm)
          exact (hpositive 2).ne' hz
        exact ⟨lt_of_le_of_ne cluster.lowerRoot_mem.1 hneLeft.symm,
          lt_of_le_of_ne cluster.lowerRoot_mem.2 hneRight⟩
      have hupper : cluster.upperRoot ∈ Ioo (mu 3) (mu 4) := by
        have hneLeft : cluster.upperRoot ≠ mu 3 := by
          intro heq
          have hz : base 3 = 0 := (cluster.zero_iff 3).2
            (Or.inr heq.symm)
          exact (hpositive 3).ne' hz
        have hneRight : cluster.upperRoot ≠ mu 4 := by
          intro heq
          have hz : base 4 = 0 := (cluster.zero_iff 4).2
            (Or.inr heq.symm)
          exact (hpositive 4).ne' hz
        exact ⟨lt_of_le_of_ne cluster.upperRoot_mem.1 hneLeft.symm,
          lt_of_le_of_ne cluster.upperRoot_mem.2 hneRight⟩
      exact
        SixNodeClusterSubsequenceFixedForwardData.nonempty_of_positiveCoprime
          hord factorData (fun n ↦ (hwSimplex n).2) hpositive
            cluster.weight_sum cluster.fixedSheet hcoprime
              cluster.recovered_eq hlower hupper hm
    · exact hpositiveCollision factorData base hwOriginal cluster
        hpositive hself hcoprime hm
  · have hsomeZero : ∃ alpha : Fin 6, base alpha = 0 := by
      push_neg at hpositive
      obtain ⟨alpha, halpha⟩ := hpositive
      exact ⟨alpha, le_antisymm halpha
        (cluster.weight_nonneg alpha)⟩
    by_cases htwoZero : ∃ gamma beta : Fin 6,
        gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0
    · obtain ⟨input⟩ :=
        (sixNodeCompletionTwoFaceReturnTransverseProductProvider_of_limitCubics_ne
          hlam completion hcard hself) base hwOriginal cluster htwoZero
      exact
        SixNodeClusterSubsequenceFixedForwardData.nonempty_of_twoFaceInput_of_limitCubics_ne
          hlam completion hcard cluster hself factorData
            (fun n ↦ (hwSimplex n).2) (fun n ↦ (hwSimplex n).1)
              input hm
    · obtain ⟨alpha, halpha⟩ := hsomeZero
      have hunique : ∃! i : Fin 6, base i = 0 := by
        refine ⟨alpha, halpha, ?_⟩
        intro i hi
        by_contra hne
        exact htwoZero ⟨alpha, i, Ne.symm hne, halpha, hi⟩
      exact hone factorData base hwOriginal cluster hunique hm

end

end ProofProject
