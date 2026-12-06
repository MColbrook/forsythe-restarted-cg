module

public import RestartedCG.QuarticExampleWeightNormalBlockStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

theorem prescribedWeightNormalKernel : PrescribedWeightNormalKernel := by
  intro ξ w δ s A p hξ hw hs hSumδ hSumS hRows hTangent hMoment
  let t := δ 0 / s 0
  have hCore (j : Fin 4) : δ (prescribedCoreNormalIndex j) = t * s (prescribedCoreNormalIndex j) := by
    rw [sub_eq_zero.mp (hRows j)]
    unfold t
    ring
  have hExcept (i : Fin 6) (hi : i ≠ 5) : δ i = t * s i := by
    fin_cases i
    · exact (div_mul_cancel₀ _ hs).symm
    · exact hCore 0
    · exact hCore 1
    · exact hCore 2
    · exact hCore 3
    · exact (hi rfl).elim
  have hLast : δ 5 = t * s 5 := by
    classical
    let R := Finset.univ.erase (5 : Fin 6)
    have hRest : (∑ i ∈ R, δ i) = ∑ i ∈ R, t * s i := by
      apply Finset.sum_congr rfl
      exact fun i hi ↦ hExcept i (Finset.ne_of_mem_erase hi)
    have hSumδ' : (∑ i ∈ R, δ i) + δ 5 = 0 := by
      dsimp only [R]
      rw [Finset.sum_erase_add Finset.univ δ (Finset.mem_univ (5 : Fin 6))]
      exact hSumδ
    have hSumS' : (∑ i ∈ R, t * s i) + t * s 5 = 0 := by
      dsimp only [R]
      rw [Finset.sum_erase_add Finset.univ (fun i ↦ t * s i) (Finset.mem_univ (5 : Fin 6)),
        ← Finset.mul_sum, hSumS, mul_zero]
    linarith only [hRest, hSumδ', hSumS']
  have hRelation (i : Fin 6) : δ i = t * s i := by
    by_cases hi : i = 5
    · simpa only [hi] using hLast
    · exact hExcept i hi
  refine ⟨hRelation, ?_⟩
  let H := finiteMomentGram 4 ξ w
  have hDet : H.det ≠ 0 :=
    finiteMomentGram_det_ne_zero_of_positive_subsystem ξ w (Fin.castAdd 2)
      (hξ.comp (Fin.castAdd_injective 4 2)) (fun i ↦ (hw i).le) (fun i ↦ hw _)
  have hNull (j : Fin 4) :
      (∑ i : Fin 6, w i * (∑ l : Fin 4, p l * ξ i ^ (l : ℕ)) * ξ i ^ (j : ℕ)) = 0 := by
    have hi := hMoment j
    have hZero : (∑ i, δ i * A i * ξ i ^ (j : ℕ)) = 0 := by
      simp_rw [hRelation, mul_assoc]
      rw [← Finset.mul_sum]
      have ht : (∑ i : Fin 6, s i * (A i * ξ i ^ (j : ℕ))) = 0 := by
        simpa only [mul_assoc] using hTangent j
      rw [ht, mul_zero]
    simpa only [hZero, zero_add] using hi
  have hGram : H.mulVec p = 0 := by
    funext j
    change (∑ l : Fin 4, (∑ i : Fin 6, w i * ξ i ^ ((j : ℕ) + (l : ℕ))) * p l) = 0
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← hNull j]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    rw [pow_add]
    ring
  have h := congrArg (fun c ↦ H⁻¹.mulVec c) hGram
  rwa [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet), Matrix.one_mulVec,
    Matrix.mulVec_zero] at h

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightNormalKernel
