module

public import ProofProject.RestartFourCriticalBranch
public import ProofProject.RestartFourCriticalResidualTransfer

@[expose] public section


/-!
# Tight restart-four root collars at the left Hopf endpoint

Only four algebraic roots enter the reduced two-by-two transverse block.  The
global collars are wide enough to cover the whole parameter
interval; at the exact left endpoint we refine just these four roots.  The
endpoint inequalities below are kernel-checked rational calculations, while
the passage from those inequalities to branch membership uses the proved monotone-inverse collar data.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourLeftRemovedZeroLower : ℝ :=
  -1852934502158791106049022117843 / 1000000000000000000000000000000

def restartFourLeftRemovedZeroUpper : ℝ :=
  -1852934502158791106049022117837 / 1000000000000000000000000000000

def restartFourLeftRemovedOneLower : ℝ :=
  15070201410646757795688795191030 / 10000000000000000000000000000000

def restartFourLeftRemovedOneUpper : ℝ :=
  15070201410646757795688795191031 / 10000000000000000000000000000000

def restartFourLeftExternalZeroLower : ℝ :=
  -23310589946746351013899198327525 / 10000000000000000000000000000000

def restartFourLeftExternalZeroUpper : ℝ :=
  -23310589946746351013899198327524 / 10000000000000000000000000000000

def restartFourLeftExternalOneLower : ℝ :=
  21913172537043501117220951514450 / 10000000000000000000000000000000

def restartFourLeftExternalOneUpper : ℝ :=
  21913172537043501117220951514451 / 10000000000000000000000000000000

private theorem mem_narrow_of_inverse_collar_data
    {phi phi' : ℝ → ℝ} {bLo bHi qLo qHi q lo hi t : ℝ}
    (hdata : IncreasingInverseCollarData phi phi' bLo bHi qLo qHi ∨
      DecreasingInverseCollarData phi phi' bLo bHi qLo qHi)
    (ht : t ∈ Ioo bLo bHi)
    (heq : phi t = q)
    (hnarrow : bLo ≤ lo ∧ lo < hi ∧ hi ≤ bHi)
    (hlo : phi lo < q)
    (hhi : q < phi hi) :
    t ∈ Icc lo hi := by
  rcases hdata with hinc | hdec
  · have htcc : t ∈ Icc bLo bHi := ⟨ht.1.le, ht.2.le⟩
    have hlocc : lo ∈ Icc bLo bHi :=
      ⟨hnarrow.1, hnarrow.2.1.le.trans hnarrow.2.2⟩
    have hhicc : hi ∈ Icc bLo bHi :=
      ⟨hnarrow.1.trans (hnarrow.2.1.le), hnarrow.2.2⟩
    constructor
    · apply le_of_lt
      by_contra hnot
      have htlo : t ≤ lo := le_of_not_gt hnot
      have hmap := hinc.strictMonoOn.monotoneOn htcc hlocc htlo
      rw [heq] at hmap
      exact (not_lt_of_ge hmap) hlo
    · apply le_of_lt
      by_contra hnot
      have hit : hi ≤ t := le_of_not_gt hnot
      have hmap := hinc.strictMonoOn.monotoneOn hhicc htcc hit
      rw [heq] at hmap
      exact (not_lt_of_ge hmap) hhi
  · have hlocc : lo ∈ Icc bLo bHi :=
      ⟨hnarrow.1, hnarrow.2.1.le.trans hnarrow.2.2⟩
    have hhicc : hi ∈ Icc bLo bHi :=
      ⟨hnarrow.1.trans (hnarrow.2.1.le), hnarrow.2.2⟩
    have hanti := hdec.strictAntiOn hlocc hhicc hnarrow.2.1
    exfalso
    exact (not_lt_of_ge (hlo.le.trans hhi.le)) hanti

private theorem restartFourLeft_removedZero_map_lower :
    restartFourMinusParameterMap restartFourLeftRemovedZeroLower <
      restartFourQLowerEndpoint := by
  simp only [restartFourMinusParameterMap_eq_arithmetic,
    restartFourMinusParameterMapArithmetic, restartFourRArithmetic,
    restartFourLeftRemovedZeroLower, restartFourQLowerEndpoint, restartFourC]
  norm_num

private theorem restartFourLeft_removedZero_map_upper :
    restartFourQLowerEndpoint <
      restartFourMinusParameterMap restartFourLeftRemovedZeroUpper := by
  simp only [restartFourMinusParameterMap_eq_arithmetic,
    restartFourMinusParameterMapArithmetic, restartFourRArithmetic,
    restartFourLeftRemovedZeroUpper, restartFourQLowerEndpoint, restartFourC]
  norm_num

private theorem restartFourLeft_removedOne_map_lower :
    restartFourMinusParameterMap restartFourLeftRemovedOneLower <
      restartFourQLowerEndpoint := by
  simp only [restartFourMinusParameterMap_eq_arithmetic,
    restartFourMinusParameterMapArithmetic, restartFourRArithmetic,
    restartFourLeftRemovedOneLower, restartFourQLowerEndpoint, restartFourC]
  norm_num

private theorem restartFourLeft_removedOne_map_upper :
    restartFourQLowerEndpoint <
      restartFourMinusParameterMap restartFourLeftRemovedOneUpper := by
  simp only [restartFourMinusParameterMap_eq_arithmetic,
    restartFourMinusParameterMapArithmetic, restartFourRArithmetic,
    restartFourLeftRemovedOneUpper, restartFourQLowerEndpoint, restartFourC]
  norm_num

private theorem restartFourLeft_externalZero_map_lower :
    restartFourPlusParameterMap restartFourLeftExternalZeroLower <
      restartFourQLowerEndpoint := by
  simp only [restartFourPlusParameterMap_eq_arithmetic,
    restartFourPlusParameterMapArithmetic, restartFourRArithmetic,
    restartFourLeftExternalZeroLower, restartFourQLowerEndpoint, restartFourC]
  norm_num

private theorem restartFourLeft_externalZero_map_upper :
    restartFourQLowerEndpoint <
      restartFourPlusParameterMap restartFourLeftExternalZeroUpper := by
  simp only [restartFourPlusParameterMap_eq_arithmetic,
    restartFourPlusParameterMapArithmetic, restartFourRArithmetic,
    restartFourLeftExternalZeroUpper, restartFourQLowerEndpoint, restartFourC]
  norm_num

private theorem restartFourLeft_externalOne_map_lower :
    restartFourPlusParameterMap restartFourLeftExternalOneLower <
      restartFourQLowerEndpoint := by
  simp only [restartFourPlusParameterMap_eq_arithmetic,
    restartFourPlusParameterMapArithmetic, restartFourRArithmetic,
    restartFourLeftExternalOneLower, restartFourQLowerEndpoint, restartFourC]
  norm_num

private theorem restartFourLeft_externalOne_map_upper :
    restartFourQLowerEndpoint <
      restartFourPlusParameterMap restartFourLeftExternalOneUpper := by
  simp only [restartFourPlusParameterMap_eq_arithmetic,
    restartFourPlusParameterMapArithmetic, restartFourRArithmetic,
    restartFourLeftExternalOneUpper, restartFourQLowerEndpoint, restartFourC]
  norm_num

theorem restartFourLeft_removedZero_mem_tight :
    restartFourMinusRootBranch restartFourQLowerEndpoint 2 ∈
      Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper := by
  have hs := restartFourMinusRootBranch_spec restartFourQLowerEndpoint_mem 2
  apply mem_narrow_of_inverse_collar_data
    (restartFourMinusRootCollarData 2)
  · simpa [restartFourMinusRootCollar] using hs.1
  · exact hs.2
  · change
      (-1989573272101353 / 1073741824000000 : ℝ) ≤
          restartFourLeftRemovedZeroLower ∧
        restartFourLeftRemovedZeroLower < restartFourLeftRemovedZeroUpper ∧
        restartFourLeftRemovedZeroUpper ≤
          (-3979146544195697 / 2147483648000000 : ℝ)
    norm_num [restartFourLeftRemovedZeroLower,
      restartFourLeftRemovedZeroUpper]
  · exact restartFourLeft_removedZero_map_lower
  · exact restartFourLeft_removedZero_map_upper

theorem restartFourLeft_removedOne_mem_tight :
    restartFourMinusRootBranch restartFourQLowerEndpoint 5 ∈
      Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper := by
  have hs := restartFourMinusRootBranch_spec restartFourQLowerEndpoint_mem 5
  apply mem_narrow_of_inverse_collar_data
    (restartFourMinusRootCollarData 5)
  · simpa [restartFourMinusRootCollar] using hs.1
  · exact hs.2
  · change
      (1618150555071521 / 1073741824000000 : ℝ) ≤
          restartFourLeftRemovedOneLower ∧
        restartFourLeftRemovedOneLower < restartFourLeftRemovedOneUpper ∧
        restartFourLeftRemovedOneUpper ≤
          (404537638767881 / 268435456000000 : ℝ)
    norm_num [restartFourLeftRemovedOneLower,
      restartFourLeftRemovedOneUpper]
  · exact restartFourLeft_removedOne_map_lower
  · exact restartFourLeft_removedOne_map_upper

theorem restartFourLeft_externalZero_mem_tight :
    restartFourExternalScalar restartFourQLowerEndpoint 0 ∈
      Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper := by
  have hs := restartFourPlusRootBranch_spec restartFourQLowerEndpoint_mem
    (restartFourExternalIndex 0)
  apply mem_narrow_of_inverse_collar_data
    (restartFourPlusRootCollarData (restartFourExternalIndex 0))
  · simpa [restartFourPlusRootCollar, restartFourExternalScalar,
      restartFourExternalIndex] using hs.1
  · simpa [restartFourExternalScalar, restartFourExternalIndex] using hs.2
  · change
      (-5005911073587099 / 2147483648000000 : ℝ) ≤
          restartFourLeftExternalZeroLower ∧
        restartFourLeftExternalZeroLower < restartFourLeftExternalZeroUpper ∧
        restartFourLeftExternalZeroUpper ≤
          (-2502955536793543 / 1073741824000000 : ℝ)
    norm_num [restartFourLeftExternalZeroLower,
      restartFourLeftExternalZeroUpper]
  · exact restartFourLeft_externalZero_map_lower
  · exact restartFourLeft_externalZero_map_upper

theorem restartFourLeft_externalOne_mem_tight :
    restartFourExternalScalar restartFourQLowerEndpoint 1 ∈
      Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper := by
  have hs := restartFourPlusRootBranch_spec restartFourQLowerEndpoint_mem
    (restartFourExternalIndex 1)
  apply mem_narrow_of_inverse_collar_data
    (restartFourPlusRootCollarData (restartFourExternalIndex 1))
  · simpa [restartFourPlusRootCollar, restartFourExternalScalar,
      restartFourExternalIndex] using hs.1
  · simpa [restartFourExternalScalar, restartFourExternalIndex] using hs.2
  · change
      (4705817969910359 / 2147483648000000 : ℝ) ≤
          restartFourLeftExternalOneLower ∧
        restartFourLeftExternalOneLower < restartFourLeftExternalOneUpper ∧
        restartFourLeftExternalOneUpper ≤
          (117645449247759 / 53687091200000 : ℝ)
    norm_num [restartFourLeftExternalOneLower,
      restartFourLeftExternalOneUpper]
  · exact restartFourLeft_externalOne_map_lower
  · exact restartFourLeft_externalOne_map_upper

end

end ProofProject
