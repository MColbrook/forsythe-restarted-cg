module
public import Krylov.SupplementEuclideanRemainderContract
public import RestartedCG.QuarticExampleWeightedRemainder
public import RestartedCG.PrescribedEuclideanField

@[expose] public section
noncomputable section
namespace ForsytheKrylov.SupplementEuclideanRemainder
open ForsytheCG ProofProject SupplementEuclideanRemainderContract

theorem euclideanRemainderBound : EuclideanRemainder := by
  intro α c v qStar omega d hd q hq t z ha hz ht R
  let V := Fin 7 → ℝ
  let W := EuclideanSpace ℝ (Fin 7)
  let e := prescribedStateEquiv
  let eIn : (ℝ × W) →L[ℝ] (ℝ × V) :=
    (ContinuousLinearMap.fst ℝ ℝ W).prod (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ W))
  have he := prescribedEuclideanField.1
  have heInv := prescribedEuclideanField.2.1
  have hIn : ‖eIn‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x.1,e.symm x.2)‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def,Prod.norm_def]
    exact max_le (le_max_left _ _) (((e.symm.toContinuousLinearMap.le_opNorm x.2).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right heInv (norm_nonneg x.2))).trans (le_max_right _ _))
  let f := prescribedWeightedRemainder d t
  let x := (q,z)
  obtain ⟨hF,hv,hdF⟩ := prescribedWeightedRemainderBoundsSharp α c v qStar omega hd q hq t z.ofLp ha hz ht
  have hF' : DifferentiableAt ℝ f (eIn x) := hF
  have hcomp := e.toContinuousLinearMap.hasFDerivAt.comp x (hF'.hasFDerivAt.comp x eIn.hasFDerivAt)
  change DifferentiableAt ℝ (e.toContinuousLinearMap ∘ f ∘ eIn) x ∧ _
  have hK : 3*supplementDyadic 2950004 ≤ supplementDyadic 3000000 := by
    apply (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 4) (zpow_pos (by norm_num) _).le).trans
    change 4 * 2^(2950004:ℤ) ≤ (2:ℝ)^(3000000:ℤ)
    rw [show (4:ℝ) = 2^(2:ℤ) by norm_num,←zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨hcomp.differentiableAt,?_,?_⟩
  · change ‖e.toContinuousLinearMap (f (eIn x))‖ < _
    apply ((e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))).trans_lt
    exact (mul_lt_mul_of_pos_left hv (by norm_num : (0:ℝ) < 3)).trans_le hK
  · change ‖fderiv ℝ (e.toContinuousLinearMap ∘ f ∘ eIn) x‖ < _
    rw [hcomp.fderiv]
    apply (e.toContinuousLinearMap.opNorm_comp_le _).trans_lt
    apply (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_lt
    apply lt_of_lt_of_le _ hK
    apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ)<3)
    apply ((fderiv ℝ f (eIn x)).opNorm_comp_le eIn).trans_lt
    exact (mul_le_of_le_one_right (norm_nonneg _) hIn).trans_lt hdF

#print axioms euclideanRemainderBound
end ForsytheKrylov.SupplementEuclideanRemainder
