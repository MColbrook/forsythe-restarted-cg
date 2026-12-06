module

public import RestartedCG.ChebyshevLimitStatement
public import RestartedCG.ChebyshevLift

@[expose] public section


namespace RestartedCG

open ProofProject
open scoped BigOperators

private theorem reindexDuplicate_distance {n d : ℕ}
    (e : Fin n × Fin d ≃ Fin (n * d)) (hd : 0 < d) (u v : RealVector n) :
    euclideanNorm (reindexDuplicate e u - reindexDuplicate e v) = euclideanNorm (u - v) := by
  simp only [euclideanNorm, dotProduct, Pi.sub_apply, ← pow_two]
  calc
    _ = Real.sqrt (∑ ia : Fin n × Fin d,
      (duplicateCoordinates d u ia - duplicateCoordinates d v ia) ^ 2) := by
      congr 1
      simpa only [reindexDuplicate, Function.comp_apply, Equiv.symm_apply_apply] using
        (e.sum_comp (fun j ↦ (reindexDuplicate e u j - reindexDuplicate e v j) ^ 2)).symm
    _ = _ := duplicateCoordinates_distance d hd u v

private theorem reindexDuplicate_zero {n d : ℕ} (e : Fin n × Fin d ≃ Fin (n * d)) :
    reindexDuplicate e (0 : RealVector n) = 0 := by
  ext
  simp [reindexDuplicate, duplicateCoordinates]

private theorem reindexDuplicate_normalized {n d : ℕ}
    (e : Fin n × Fin d ≃ Fin (n * d)) (hd : 0 < d) (v : RealVector n) :
    normalizedVector (reindexDuplicate e v) = reindexDuplicate e (normalizedVector v) := by
  have hnorm : euclideanNorm (reindexDuplicate e v) = euclideanNorm v := by
    simpa only [reindexDuplicate_zero, sub_zero] using reindexDuplicate_distance e hd v 0
  unfold normalizedVector
  rw [hnorm]
  ext
  simp [reindexDuplicate, duplicateCoordinates, mul_div_assoc]

theorem duplicateSignedLimits : duplicateSignedLimitsStatement := by
  intro n d e hd r v hcopy a b ha hb u w hne hu hw
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    apply hne
    funext i
    have hs := congrFun hc (e (i, (⟨0, hd⟩ : Fin d)))
    simp only [reindexDuplicate, Function.comp_apply, Equiv.symm_apply_apply, duplicateCoordinates] at hs
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    exact (div_left_inj' (Real.sqrt_pos.mpr hdR).ne').mp hs
  · intro ε hε
    obtain ⟨K, hK⟩ := hu ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    dsimp only
    rw [hcopy, reindexDuplicate_normalized e hd, reindexDuplicate_distance e hd]
    exact hK k hk
  · intro ε hε
    obtain ⟨K, hK⟩ := hw ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    dsimp only
    rw [hcopy, reindexDuplicate_normalized e hd, reindexDuplicate_distance e hd]
    exact hK k hk

end RestartedCG

#print axioms RestartedCG.duplicateSignedLimits
