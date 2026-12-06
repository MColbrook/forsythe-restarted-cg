module

public import ProofProject.SixNodeOneFaceEndpointFixedForwardCoprime
public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceGeometry

@[expose] public section


/-!
# Sequence coprime one-face fixed-forward closure

This adapter consumes the unique-zero face dichotomy of a completion
cluster, selects the appropriate reflected one-face endpoint germ, and
passes it through compact sampling. No chart or colon witness remains in
the sequence statement.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

namespace SixNodeClusterSubsequenceFixedForwardData

/-- Every coprime fixed completion cluster with a unique zero has the
subsequence-local fixed-multiplier forward property. -/
theorem nonempty_of_uniqueZero_coprime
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
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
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
        nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_coprime_canonical
          (alpha := (1 : Fin 6)) (pivot := (0 : Fin 6))
          hord (Or.inl rfl) hbase1 (by decide) (hretained hbase1)
            cluster.weight_sum hm cluster.det_ne henergy cluster.next_det_ne
              cluster.next_energy_pos cluster.fixedSheet hcoprime
                hlowerDeleted.2 cluster.recovered_eq hrs hlower1
      exact nonempty_of_oneFaceRawGerm
        hord data hwSum hwNonneg germ
    · have hbase2 : base 2 = 0 :=
        (cluster.zero_iff 2).2 (Or.inl hlower2.symm)
      obtain ⟨germ⟩ :=
        nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_coprime_canonical
          (alpha := (2 : Fin 6)) (pivot := (0 : Fin 6))
          hord (Or.inr rfl) hbase2 (by decide) (hretained hbase2)
            cluster.weight_sum hm cluster.det_ne henergy cluster.next_det_ne
              cluster.next_energy_pos cluster.fixedSheet hcoprime
                hlowerDeleted.2 cluster.recovered_eq hrs hlower2
      exact nonempty_of_oneFaceRawGerm
        hord data hwSum hwNonneg germ
  · rcases hupperDeleted.2 with hupper3 | hupper4
    · have hbase3 : base 3 = 0 :=
        (cluster.zero_iff 3).2 (Or.inr hupper3.symm)
      obtain ⟨germ⟩ :=
        nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_coprime_canonical
          (alpha := (3 : Fin 6)) (pivot := (0 : Fin 6))
          hord (Or.inl rfl) hbase3 (by decide) (hretained hbase3)
            cluster.weight_sum hm cluster.det_ne henergy cluster.next_det_ne
              cluster.next_energy_pos cluster.fixedSheet hcoprime
                hupperDeleted.1 cluster.recovered_eq hrs hupper3
      exact nonempty_of_oneFaceRawGerm
        hord data hwSum hwNonneg germ
    · have hbase4 : base 4 = 0 :=
        (cluster.zero_iff 4).2 (Or.inr hupper4.symm)
      obtain ⟨germ⟩ :=
        nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_coprime_canonical
          (alpha := (4 : Fin 6)) (pivot := (0 : Fin 6))
          hord (Or.inr rfl) hbase4 (by decide) (hretained hbase4)
            cluster.weight_sum hm cluster.det_ne henergy cluster.next_det_ne
              cluster.next_energy_pos cluster.fixedSheet hcoprime
                hupperDeleted.1 cluster.recovered_eq hrs hupper4
      exact nonempty_of_oneFaceRawGerm
        hord data hwSum hwNonneg germ

end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
