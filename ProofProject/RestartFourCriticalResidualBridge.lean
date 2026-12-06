module

public import ProofProject.RestartFourCriticalBranchBridge

@[expose] public section


namespace ProofProject

noncomputable section

open Set

theorem restartFourCritical_removedZero_mem
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourMinusRootBranch q 2 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ) := by
  have h := (restartFourMinusRootBranch_spec hq 2).1
  simp [restartFourMinusRootCollar, restartFourMinusRootLower,
    restartFourMinusRootUpper] at h
  exact ⟨h.1.le, h.2.le⟩

theorem restartFourCritical_removedOne_mem
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourMinusRootBranch q 5 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ) := by
  have h := (restartFourMinusRootBranch_spec hq 5).1
  simp [restartFourMinusRootCollar, restartFourMinusRootLower,
    restartFourMinusRootUpper] at h
  exact ⟨h.1.le, h.2.le⟩

theorem restartFourCritical_externalZero_mem
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourExternalScalar q 0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ) := by
  have h := (restartFourPlusRootBranch_spec hq
    (restartFourExternalIndex 0)).1
  simp [restartFourPlusRootCollar, restartFourExternalScalar,
    restartFourExternalIndex, restartFourPlusRootLower,
    restartFourPlusRootUpper] at h
  exact ⟨h.1.le, h.2.le⟩

theorem restartFourCritical_externalOne_mem
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourExternalScalar q 1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ) := by
  have h := (restartFourPlusRootBranch_spec hq
    (restartFourExternalIndex 1)).1
  simp [restartFourPlusRootCollar, restartFourExternalScalar,
    restartFourExternalIndex, restartFourPlusRootLower,
    restartFourPlusRootUpper] at h
  exact ⟨h.1.le, h.2.le⟩

theorem restartFourPArithmetic_external_ne_zero
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourPArithmeticValue (restartFourExternalScalar q g) ≠ 0 := by
  have hprod := restartFourExternal_product_arithmetic hq g
  intro hp
  rw [hp, zero_mul] at hprod
  norm_num [restartFourC] at hprod

theorem restartFourPArithmetic_alpha_ne_zero
    {a : ℝ} (ha : a ∈ restartFourAlphaInterval) :
    restartFourPArithmeticValue a ≠ 0 := by
  have h := restartFourPScalar_ne_zero_on_alpha ha
  rwa [restartFourPScalar_eq_arithmetic] at h

theorem restartFourQArithmetic_alpha_ne_zero
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    restartFourQArithmeticValue q a ≠ 0 := by
  have h := restartFourQScalar_ne_zero_on_parameter_alpha hq ha
  rwa [restartFourQScalar_eq_arithmetic] at h

theorem restartFourDirectNormal_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourDirectNormal q a g =
      restartFourDirectNormalPlusArithmetic q a
        (restartFourExternalScalar q g) := by
  rw [restartFourDirectNormal_eq_arithmetic]
  exact restartFourDirectNormalArithmetic_eq_plus
    (restartFourExternal_product_arithmetic hq g)
    (restartFourPArithmetic_alpha_ne_zero ha)
    (restartFourQArithmetic_alpha_ne_zero hq ha)
    (restartFourPArithmetic_external_ne_zero hq g)
    (restartFourExternalScalar_ne_alpha hq ha g)

theorem restartFourDeltaScalar_alpha_eq_quotientArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    restartFourDeltaScalar q a =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) a := by
  apply restartFourDeltaScalar_eq_quotientArithmetic hq
  apply mul_ne_zero <;> apply sub_ne_zero.mpr
  · have hh := restartFourCritical_removedZero_mem hq
    norm_num [restartFourAlphaInterval] at ha hh ⊢
    linarith
  · have hh := restartFourCritical_removedOne_mem hq
    norm_num [restartFourAlphaInterval] at ha hh ⊢
    linarith

theorem restartFourDeltaScalar_zero_eq_quotientArithmetic
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDeltaScalar q 0 =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) 0 := by
  apply restartFourDeltaScalar_eq_quotientArithmetic hq
  apply mul_ne_zero <;> apply sub_ne_zero.mpr
  · have hh := restartFourCritical_removedZero_mem hq
    norm_num at hh ⊢
    linarith
  · have hh := restartFourCritical_removedOne_mem hq
    norm_num at hh ⊢
    linarith

theorem restartFourDeltaScalar_one_eq_quotientArithmetic
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDeltaScalar q 1 =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) 1 := by
  apply restartFourDeltaScalar_eq_quotientArithmetic hq
  apply mul_ne_zero <;> apply sub_ne_zero.mpr
  · have hh := restartFourCritical_removedZero_mem hq
    norm_num at hh ⊢
    linarith
  · have hh := restartFourCritical_removedOne_mem hq
    norm_num at hh ⊢
    linarith

theorem restartFourDeltaScalar_external_eq_plusArithmetic
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourDeltaScalar q (restartFourExternalScalar q g) =
      restartFourDeltaPlusArithmetic
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) := by
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hden :
      (restartFourExternalScalar q g - restartFourMinusRootBranch q 2) *
          (restartFourExternalScalar q g - restartFourMinusRootBranch q 5) ≠ 0 := by
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num at hx hh0 hh1 ⊢ <;> linarith
    · have hx := restartFourCritical_externalOne_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num at hx hh0 hh1 ⊢ <;> linarith
  rw [restartFourDeltaScalar_eq_quotientArithmetic hq hden]
  unfold restartFourDeltaQuotientArithmetic restartFourDeltaPlusArithmetic
  rw [restartFourExternal_product_arithmetic hq g]
  ring

theorem restartFourNumeratorFromDelta_eq_plusArithmetic
    {q a h0 h1 x z : ℝ}
    (hprod : restartFourPArithmeticValue x *
        restartFourQArithmeticValue q x = -restartFourC)
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hpx : restartFourPArithmeticValue x ≠ 0)
    (hxa : x ≠ a) :
    restartFourNumeratorFromDeltaArithmetic q a x z
        (restartFourDeltaQuotientArithmetic q h0 h1 a)
        (restartFourDeltaPlusArithmetic h0 h1 x)
        (restartFourDeltaQuotientArithmetic q h0 h1 z) =
      restartFourNumeratorPlusArithmetic q a h0 h1 x z := by
  simp only [restartFourNumeratorFromDeltaArithmetic,
    restartFourNumeratorPlusArithmetic]
  rw [restartFourPScaledKernelArithmetic_eq,
    restartFourQScaledKernelArithmetic_eq_plus hprod,
    restartFourDirectNormalArithmetic_eq_plus hprod hpa hqa hpx hxa]

end

end ProofProject
