module

public import RestartedCG.PrescribedEuclideanFieldStatement
public import RestartedCG.QuarticExampleLeadingFieldJet
public import RestartedCG.QuarticExampleLocalComposition
public import RestartedCG.SupplementDyadic

@[expose] public section


open ProofProject
open scoped ContDiff

namespace ForsytheCG

set_option maxHeartbeats 1800000 in
theorem prescribedEuclideanField : PrescribedEuclideanField := by
  let V := Fin 7 → ℝ
  let W := EuclideanSpace ℝ (Fin 7)
  let e := prescribedStateEquiv
  have he₁ : ‖e.toContinuousLinearMap‖ ≤ 3 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro u
    have hh : ‖e u‖^2 ≤ 7*‖u‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        _ ≤ ∑ _ : Fin 7, ‖u‖^2 := Finset.sum_le_sum (fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2)
        _ = _ := by simp
    change ‖e u‖ ≤ 3*‖u‖
    nlinarith only [hh, norm_nonneg (e u), norm_nonneg u, sq_nonneg ‖u‖]
  have he₂ : ‖e.symm.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_one (norm_nonneg u))).mpr
    intro i
    change ‖u.ofLp i‖ ≤ 1*‖u‖
    rw [one_mul]
    exact PiLp.norm_apply_le u i
  refine ⟨he₁,he₂,?_⟩
  intro α c v qStar omega d hd q hq z ha hz
  let eIn : (ℝ × W) →L[ℝ] (ℝ × V) :=
    (ContinuousLinearMap.fst ℝ ℝ W).prod (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ W))
  have heIn : ‖eIn‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x.1,e.symm x.2)‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def,Prod.norm_def]
    exact max_le (le_max_left _ _) (((e.symm.toContinuousLinearMap.le_opNorm x.2).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he₂ (norm_nonneg x.2))).trans (le_max_right _ _))
  let G := prescribedLeadingWeightField d
  let x : ℝ × W := (q,z)
  obtain ⟨hG,hJet⟩ := prescribedLeadingWeightFieldDerivativeBounds α c v qStar omega hd q hq z.ofLp ha hz
  have hSmooth : ContDiffAt ℝ 3 (G ∘ eIn) x := hG.comp x eIn.contDiff.contDiffAt
  change ContDiffAt ℝ 3 (e.toContinuousLinearMap ∘ G ∘ eIn) x ∧ _
  refine ⟨e.toContinuousLinearMap.contDiff.contDiffAt.comp x hSmooth,?_⟩
  intro k hk
  change ‖iteratedFDeriv ℝ k (e.toContinuousLinearMap ∘ G ∘ eIn) x‖ < _
  have hInner : ‖iteratedFDeriv ℝ k (G ∘ eIn) x‖ ≤ (k.factorial : ℝ)*supplementDyadic 2100000*1^k :=
    prescribedLocalCompositionBound eIn G x 3 k hk eIn.contDiff.contDiffAt hG _ _
      (fun j hj ↦ (hJet j (hj.trans hk)).le)
      (fun j _ hj ↦ (prescribedLinearPositiveOrderJet eIn x j hj).trans
        (pow_le_pow_left₀ (norm_nonneg _) heIn j))
  rw [e.toContinuousLinearMap.iteratedFDeriv_comp_left hSmooth (by exact_mod_cast hk)]
  have hB : ‖e.toContinuousLinearMap.compContinuousMultilinearMap
      (iteratedFDeriv ℝ k (G ∘ eIn) x)‖ ≤ 18*supplementDyadic 2100000 := by
    have hkF : (k.factorial : ℝ) ≤ 6 := by interval_cases k <;> norm_num
    calc
      _ ≤ ‖e.toContinuousLinearMap‖*‖iteratedFDeriv ℝ k (G ∘ eIn) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 3*((k.factorial : ℝ)*supplementDyadic 2100000*1^k) :=
        mul_le_mul he₁ hInner (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [one_pow,mul_one,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hkF]) (zpow_pos (by norm_num) _).le
  refine hB.trans_lt ?_
  have hsmall : (18 : ℝ) < supplementDyadic 5 := by norm_num [supplementDyadic]
  calc
    _ < supplementDyadic 5 * supplementDyadic 2100000 :=
      mul_lt_mul_of_pos_right hsmall (zpow_pos (by norm_num) _)
    _ = supplementDyadic 2100005 := by
      unfold supplementDyadic
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [show (5 : ℤ)+2100000=2100005 by norm_num]
    _ ≤ supplementDyadic 3000000 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG
