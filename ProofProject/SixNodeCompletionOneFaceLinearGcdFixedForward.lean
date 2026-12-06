module

public import ProofProject.SixNodeCompletionOneFaceFixedForwardAssembly
public import ProofProject.SixNodeOneFaceEndpointFixedForwardLinearGcd
public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceGeometry

@[expose] public section


/-!
# Sequence linear-GCD one-face fixed-forward closure

The endpoint split allocation now closes the proper linear-GCD stratum at a
unique-zero completion face. This module selects the reflected endpoint,
samples its germ along the completion subsequence, and packages the result in
the provider interface used by the GCD assembly.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

namespace SixNodeClusterSubsequenceFixedForwardData

/-- Every proper linear-GCD fixed completion cluster with a unique zero has
the subsequence-local fixed-multiplier forward property. -/
theorem nonempty_of_uniqueZero_linearGcd
    {lam base : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (cluster : SixNodeCompletionClusterFixedPairData lam base P Q H)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hunique : ∃! i : Fin 6, base i = 0)
    {G A B : Polynomial ℝ}
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hAB : IsCoprime A B)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  rcases hunique with ⟨zeroIndex, hzeroIndex, hzeroUnique⟩
  have hretained {alpha : Fin 6} (hbaseAlpha : base alpha = 0) :
      ∀ i, i ≠ alpha → 0 < base i := by
    intro i hia
    apply lt_of_le_of_ne (cluster.weight_nonneg i)
    intro hzero
    apply hia
    exact (hzeroUnique i hzero.symm).trans
      (hzeroUnique alpha hbaseAlpha).symm
  have hrs : cluster.lowerRoot < cluster.upperRoot :=
    lt_of_le_of_lt cluster.lowerRoot_mem.2
      (lt_of_lt_of_le hord.2.2.1 cluster.upperRoot_mem.1)
  have hfaces := cluster.uniqueZero_face_dichotomy hord
    ⟨zeroIndex, hzeroIndex, hzeroUnique⟩
  rcases hfaces with hlowerDeleted | hupperDeleted
  · rcases hlowerDeleted.1 with hlower1 | hlower2
    · have hbase1 : base 1 = 0 :=
        (cluster.zero_iff 1).2 (Or.inl hlower1.symm)
      obtain ⟨germ⟩ :=
        nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_linearGcd_canonical
          (alpha := (1 : Fin 6)) (pivot := (0 : Fin 6))
          hord (Or.inl rfl) hbase1 (by decide) (hretained hbase1)
            cluster.weight_sum hm cluster.det_ne henergy cluster.next_det_ne
              cluster.next_energy_pos cluster.fixedSheet hG hA hB hPA hQB
                hAB hlowerDeleted.2 cluster.recovered_eq hrs hlower1
      exact nonempty_of_oneFaceRawGerm
        hord data hwSum hwNonneg germ
    · have hbase2 : base 2 = 0 :=
        (cluster.zero_iff 2).2 (Or.inl hlower2.symm)
      obtain ⟨germ⟩ :=
        nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_linearGcd_canonical
          (alpha := (2 : Fin 6)) (pivot := (0 : Fin 6))
          hord (Or.inr rfl) hbase2 (by decide) (hretained hbase2)
            cluster.weight_sum hm cluster.det_ne henergy cluster.next_det_ne
              cluster.next_energy_pos cluster.fixedSheet hG hA hB hPA hQB
                hAB hlowerDeleted.2 cluster.recovered_eq hrs hlower2
      exact nonempty_of_oneFaceRawGerm
        hord data hwSum hwNonneg germ
  · rcases hupperDeleted.2 with hupper3 | hupper4
    · have hbase3 : base 3 = 0 :=
        (cluster.zero_iff 3).2 (Or.inr hupper3.symm)
      obtain ⟨germ⟩ :=
        nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_linearGcd_canonical
          (alpha := (3 : Fin 6)) (pivot := (0 : Fin 6))
          hord (Or.inl rfl) hbase3 (by decide) (hretained hbase3)
            cluster.weight_sum hm cluster.det_ne henergy cluster.next_det_ne
              cluster.next_energy_pos cluster.fixedSheet hG hA hB hPA hQB
                hAB hupperDeleted.1 cluster.recovered_eq hrs hupper3
      exact nonempty_of_oneFaceRawGerm
        hord data hwSum hwNonneg germ
    · have hbase4 : base 4 = 0 :=
        (cluster.zero_iff 4).2 (Or.inr hupper4.symm)
      obtain ⟨germ⟩ :=
        nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_linearGcd_canonical
          (alpha := (4 : Fin 6)) (pivot := (0 : Fin 6))
          hord (Or.inr rfl) hbase4 (by decide) (hretained hbase4)
            cluster.weight_sum hm cluster.det_ne henergy cluster.next_det_ne
              cluster.next_energy_pos cluster.fixedSheet hG hA hB hPA hQB
                hAB hupperDeleted.1 cluster.recovered_eq hrs hupper4
      exact nonempty_of_oneFaceRawGerm
        hord data hwSum hwNonneg germ

end SixNodeClusterSubsequenceFixedForwardData

/-- The endpoint linear-GCD construction implements the residual provider
required by the completion-wide GCD assembly. -/
theorem sixNodeCompletionOneFaceLinearGcdFixedForwardProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionOneFaceLinearGcdFixedForwardProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData base _hw cluster
    hunique G A B hG hA hB hPA hQB hAB m hm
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
  exact
    SixNodeClusterSubsequenceFixedForwardData.nonempty_of_uniqueZero_linearGcd
      hord factorData (fun n ↦ (hwSimplex n).2)
        (fun n i ↦ (hwSimplex n).1 i) cluster henergy hunique
          hG hA hB hPA hQB hAB hm

end

end ProofProject
