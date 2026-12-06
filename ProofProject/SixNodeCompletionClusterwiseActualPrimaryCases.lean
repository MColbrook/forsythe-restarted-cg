module

public import ProofProject.SixNodeCompletionClusterwiseActualPrimaryWitness
public import ProofProject.SixNodeCompletionNonSelfDualTwoFaceActualPrimary
public import ProofProject.SixNodeCompletionClusterFixedPairRegularity
public import ProofProject.SixNodeQuadraticGcdTwoFaceReturnCompletionProvider

@[expose] public section


/-!
# Cluster cases for the actual-primary sampler

This module gives exactly what the existing three two-face constructions
provide after passage to a completion subsequence. Their output is converted
to scalar-colon witnesses without imposing any compatibility between
different cluster subsequences.

The non-self-dual two-face stratum is complete. The remaining source inputs
for a completion-wide sampler are the positive, one-face, and self-dual
strata, together with one completion-wide bound for the two transverse
coefficients. The latter is the only uniform datum required by
`SixNodeCompletionClusterwiseActualPrimaryWitnessProvider`.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

namespace SixNodePseudoOrbitFactorSequenceData

/-- Restrict independently chosen exact-return factor blocks to an arbitrary
index map.  Strict monotonicity is not part of this algebraic
operation. -/
def subsequence
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ) :
    SixNodePseudoOrbitFactorSequenceData
      lam (fun n ↦ w (phi n))
      (fun n ↦ rho (phi n)) (fun n ↦ sigma (phi n))
      (fun n ↦ rhoReturn (phi n)) (fun n ↦ sigmaReturn (phi n)) where
  block n := data.block (phi n)
  root0 n := data.root0 (phi n)
  rootReturn n := data.rootReturn (phi n)

@[simp]
theorem subsequence_lowerIncomingNormal
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ) (n : ℕ) :
    (data.subsequence phi).lowerIncomingNormal n =
      data.lowerIncomingNormal (phi n) := rfl

@[simp]
theorem subsequence_upperIncomingNormal
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ) (n : ℕ) :
    (data.subsequence phi).upperIncomingNormal n =
      data.upperIncomingNormal (phi n) := rfl

end SixNodePseudoOrbitFactorSequenceData

/-- The four coefficient sequences supplied on one subsequence.
They track the two actual-weight primary coefficients, satisfy both exact
colon identities eventually, and share the displayed transverse bound. -/
structure SixNodeActualPrimarySubsequenceWitnessData
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ) (crossBound : ℝ) where
  lowerPrimary : ℕ → ℝ
  upperPrimary : ℕ → ℝ
  lowerTransverse : ℕ → ℝ
  upperTransverse : ℕ → ℝ
  lowerTracking : Tendsto (fun n ↦
    lowerPrimary n -
      sixNodeLowerRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0)
  upperTracking : Tendsto (fun n ↦
    upperPrimary n -
      sixNodeUpperRootPrincipalCoefficient lam
        (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0)
  transverseBound : ∀ᶠ n in atTop,
    |lowerTransverse n| ≤ crossBound ∧
      |upperTransverse n| ≤ crossBound
  colon : ∀ᶠ n in atTop,
    rhoReturn (phi n) - rho (phi n) =
        sixNodeLowerRootGapWeight lam (rho (phi n)) *
          (data.lowerIncomingNormal (phi n) * lowerPrimary n +
            sixNodeUpperRootGapWeight lam (sigma (phi n)) *
              data.upperIncomingNormal (phi n) ^ 2 * lowerTransverse n) ∧
      sigmaReturn (phi n) - sigma (phi n) =
        sixNodeUpperRootGapWeight lam (sigma (phi n)) *
          (data.upperIncomingNormal (phi n) * upperPrimary n +
            sixNodeLowerRootGapWeight lam (rho (phi n)) *
              data.lowerIncomingNormal (phi n) ^ 2 * upperTransverse n)

/-- Clusterwise actual-primary witnesses with the transverse bound allowed
to depend on the convergent subsequence.  This is exactly the output of the
current pointwise cluster theorems. -/
def SixNodeCompletionClusterwiseActualPrimaryLocalProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
      StrictMono phi →
      Tendsto (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + phi n)) atTop (nhds base) →
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        Nonempty (SixNodeActualPrimarySubsequenceWitnessData
          data phi crossBound)

/-- The stronger clusterwise boundary needed for compact diagonal patching:
one transverse bound is chosen for the factor sequence before choosing a
convergent subsequence.  Local coefficient functions themselves may still
depend arbitrarily on the subsequence. -/
def SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
        StrictMono phi →
        Tendsto (fun n ↦ orderedCompletionRetraction
          hlam completion hcard (N + phi n)) atTop (nhds base) →
        Nonempty (SixNodeActualPrimarySubsequenceWitnessData
          data phi crossBound)

/-- Unpack the strongly bounded subsequence package into the choice-free
witness provider used by the diagonal compactness theorem. -/
theorem
    SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider.toWitnessProvider
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider :
      SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider
        hlam completion hcard) :
    SixNodeCompletionClusterwiseActualPrimaryWitnessProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn data
  obtain ⟨crossBound, hcrossBound, hlocal⟩ := provider data
  refine ⟨crossBound, hcrossBound, ?_⟩
  intro phi base hphi hbase
  obtain ⟨witness⟩ := hlocal phi base hphi hbase
  exact ⟨witness.lowerPrimary, witness.upperPrimary,
    witness.lowerTransverse, witness.upperTransverse,
    witness.lowerTracking, witness.upperTracking,
    witness.transverseBound, witness.colon⟩

/-- Standalone global-choice theorem.  Uniformly bounded clusterwise
witnesses yield one compatible four-sequence selection over the entire
completion tail; no compatibility of the local choices is assumed. -/
theorem
    SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider.toClusterwiseActualPrimarySelectionProvider
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard)}
    (provider :
      SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider
        hlam completion hcard) :
    SixNodeCompletionClusterwiseActualPrimarySelectionProvider
      hlam completion hcard :=
  SixNodeCompletionClusterwiseActualPrimaryWitnessProvider.toClusterwiseActualPrimarySelectionProvider
    (hord := hord) (provider := provider.toWitnessProvider)

/-- The exact as-yet-uncovered local cluster union: either the limiting
cubics are self-dual, or the cluster does not have two distinct zero
coordinates.  By the fixed-pair zero formula, the latter consists precisely
of the positive and one-face strata. -/
def SixNodeCompletionResidualActualPrimaryLocalProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
      StrictMono phi →
      Tendsto (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + phi n)) atTop (nhds base) →
      ∀ _cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      (threeStepLimitPolynomial completion.cEven =
          threeStepLimitPolynomial completion.cOdd ∨
        ¬ ∃ gamma beta : Fin 6,
          gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0) →
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        Nonempty (SixNodeActualPrimarySubsequenceWitnessData
          data phi crossBound)

namespace SixNodePseudoOrbitFactorSequenceData

/-- A shifted uniform normal form on a sampled factor sequence gives the
four coefficient sequences on that subsequence. The finite prefix
is filled by evaluating at `n - M`; all required conclusions are eventual. -/
theorem nonempty_actualPrimarySubsequenceWitnessData_of_shift_uniform
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (phi : ℕ → ℕ) (hord : SixNodeStrictOrder lam)
    (hexists : ∃ M : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord
          ((data.subsequence phi).shift M),
      Tendsto (fun n ↦
        uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient lam
            (w (phi (M + n))) (rho (phi (M + n)))
              (sigma (phi (M + n)))) atTop (nhds 0) ∧
      Tendsto (fun n ↦
        uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient lam
            (w (phi (M + n))) (rho (phi (M + n)))
              (sigma (phi (M + n)))) atTop (nhds 0)) :
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      Nonempty (SixNodeActualPrimarySubsequenceWitnessData
        data phi crossBound) := by
  obtain ⟨M, uniform, hlower, hupper⟩ := hexists
  let lowerPrimary : ℕ → ℝ := fun n ↦
    uniform.normalForm.coefficientRho (n - M)
  let upperPrimary : ℕ → ℝ := fun n ↦
    uniform.normalForm.coefficientSigma (n - M)
  let lowerTransverse : ℕ → ℝ := fun n ↦
    uniform.normalForm.crossCoeffRho (n - M)
  let upperTransverse : ℕ → ℝ := fun n ↦
    uniform.normalForm.crossCoeffSigma (n - M)
  have hlowerGlobal : Tendsto (fun n ↦
      lowerPrimary n -
        sixNodeLowerRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply (tendsto_add_atTop_iff_nat M).mp
    simpa only [lowerPrimary, Nat.add_sub_cancel_right,
      Nat.add_sub_cancel_left, Nat.add_comm] using hlower
  have hupperGlobal : Tendsto (fun n ↦
      upperPrimary n -
        sixNodeUpperRootPrincipalCoefficient lam
          (w (phi n)) (rho (phi n)) (sigma (phi n))) atTop (nhds 0) := by
    apply (tendsto_add_atTop_iff_nat M).mp
    simpa only [upperPrimary, Nat.add_sub_cancel_right,
      Nat.add_sub_cancel_left, Nat.add_comm] using hupper
  have hbound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ uniform.crossBound ∧
        |upperTransverse n| ≤ uniform.crossBound := by
    filter_upwards [eventually_ge_atTop M] with n hn
    exact ⟨uniform.crossCoeffRho_bound (n - M),
      uniform.crossCoeffSigma_bound (n - M)⟩
  have hcolon : ∀ᶠ n in atTop,
      rhoReturn (phi n) - rho (phi n) =
          sixNodeLowerRootGapWeight lam (rho (phi n)) *
            (data.lowerIncomingNormal (phi n) * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma (phi n)) *
                data.upperIncomingNormal (phi n) ^ 2 * lowerTransverse n) ∧
        sigmaReturn (phi n) - sigma (phi n) =
          sixNodeUpperRootGapWeight lam (sigma (phi n)) *
            (data.upperIncomingNormal (phi n) * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho (phi n)) *
                data.lowerIncomingNormal (phi n) ^ 2 * upperTransverse n) := by
    filter_upwards [eventually_ge_atTop M] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    constructor
    · rw [uniform.normalForm.lower_currentToReturn k]
      simp only [lowerPrimary, lowerTransverse, Nat.add_sub_cancel_left,
        shift_lowerIncomingNormal, shift_upperIncomingNormal,
        subsequence_lowerIncomingNormal, subsequence_upperIncomingNormal]
      ring
    · rw [uniform.normalForm.upper_currentToReturn k]
      simp only [upperPrimary, upperTransverse, Nat.add_sub_cancel_left,
        shift_lowerIncomingNormal, shift_upperIncomingNormal,
        subsequence_lowerIncomingNormal, subsequence_upperIncomingNormal]
      ring
  exact ⟨uniform.crossBound, uniform.crossBound_nonneg, ⟨{
    lowerPrimary := lowerPrimary
    upperPrimary := upperPrimary
    lowerTransverse := lowerTransverse
    upperTransverse := upperTransverse
    lowerTracking := hlowerGlobal
    upperTracking := hupperGlobal
    transverseBound := hbound
    colon := hcolon }⟩⟩

end SixNodePseudoOrbitFactorSequenceData

namespace SixNodePseudoOrbitFactorSequenceData

/-- Every convergent completion subsequence whose cluster has two distinct
zero coordinates and unequal limiting cubics has an actual-primary scalar
colon witness. This is the completion, combination
of the coprime, linear-GCD/rank-two, and quadratic-GCD constructors. -/
theorem
    exists_actualPrimarySubsequenceWitnessData_of_completion_nonSelfDualTwoFace
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (phi : ℕ → ℕ) (base : Fin 6 → ℝ)
    (hw : Tendsto (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + phi n)) atTop (nhds base))
    (cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy)
    (htwo : ∃ gamma beta : Fin 6,
      gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0)
    (hne : threeStepLimitPolynomial completion.cEven ≠
      threeStepLimitPolynomial completion.cOdd) :
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      Nonempty (SixNodeActualPrimarySubsequenceWitnessData
        data phi crossBound) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  obtain ⟨endpoints⟩ := cluster.nonempty_twoFaceEndpointData hord htwo
  have henergy : threeStepWeightEnergy mu base ≠ 0 := by
    rw [cluster.energy_eq]
    exact completion.energy_pos.ne'
  have hcubicNe : sixNodeCanonicalCubic mu base ≠
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hne
  have hwSimplex (n : ℕ) :
      orderedCompletionRetraction hlam completion hcard (N + phi n) ∈
        stdSimplex ℝ (Fin 6) :=
    completionFactorWeight_mem_stdSimplex data (phi n)
  let sampled := data.subsequence phi
  obtain ⟨M, uniform, hlower, hupper⟩ :=
    sampled.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_nonSelfDualTwoFace
      hord endpoints.gamma_lower endpoints.beta_upper
        endpoints.gamma_ne_beta endpoints.gamma_ne_pivot
          endpoints.beta_ne_pivot endpoints.order endpoints.base_gamma
            endpoints.base_beta endpoints.base_retained cluster.det_ne
              henergy cluster.next_det_ne cluster.next_energy_pos.ne'
                cluster.weight_sum cluster.fixedSheet hcubicNe
                  (fun n ↦ (hwSimplex n).2)
                  (fun n ↦ (hwSimplex n).1) hw
  apply data.nonempty_actualPrimarySubsequenceWitnessData_of_shift_uniform
    phi hord
  exact ⟨M, uniform, hlower, hupper⟩

end SixNodePseudoOrbitFactorSequenceData

/-- The three existing non-self-dual two-face constructors reduce the full
local cluster problem exactly to `SixNodeCompletionResidualActualPrimaryLocalProvider`.
No extra GCD case remains. -/
theorem sixNodeCompletionClusterwiseActualPrimaryLocalProvider_of_residual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (residual : SixNodeCompletionResidualActualPrimaryLocalProvider
      hlam completion hcard) :
    SixNodeCompletionClusterwiseActualPrimaryLocalProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn data phi base hphi hbase
  have hbaseTail : MapClusterPt base atTop
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n)) :=
    hbase.mapClusterPt.of_comp hphi.tendsto_atTop
  have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  have hbaseOriginal : MapClusterPt base atTop
      (orderedCompletionRetraction hlam completion hcard) :=
    hbaseTail.of_comp hshift
  obtain ⟨cluster⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hbaseOriginal
  by_cases hself : threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd
  · exact residual data phi base hphi hbase cluster (Or.inl hself)
  by_cases htwo : ∃ gamma beta : Fin 6,
      gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0
  · exact
      data.exists_actualPrimarySubsequenceWitnessData_of_completion_nonSelfDualTwoFace
        hlam completion hcard hord phi base hbase cluster htwo hself
  · exact residual data phi base hphi hbase cluster (Or.inr htwo)

end

end ProofProject
