module

public import RestartedCG.QuarticExampleRawDerivativesStatement
public import RestartedCG.QuarticExampleCoefficientDerivatives
public import RestartedCG.QuarticExampleSpectralDerivatives

@[expose] public section


open scoped BigOperators Classical ContDiff

namespace ForsytheCG

open ProofProject

private theorem dyadicMultiply (a b : ℤ) :
    supplementDyadic a * supplementDyadic b = supplementDyadic (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm

private theorem dyadicMonotone {a b : ℤ} (h : a ≤ b) :
    supplementDyadic a ≤ supplementDyadic b :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem dyadicStrict {a b : ℤ} (h : a < b) :
    supplementDyadic a < supplementDyadic b :=
  zpow_lt_zpow_right₀ (by norm_num) h

private theorem continuousDerivativeFiniteSum
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℝ) (x : E) (s : Finset ι)
    (hf : ∀ i, ContDiffAt ℝ 5 (f i) x) :
    ContDiffAt ℝ 5 (fun z ↦ ∑ i ∈ s, f i z) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (contDiffAt_const : ContDiffAt ℝ 5 (fun _ ↦ (0 : ℝ)) x)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Pi.add_apply] using (hf i).add ih

private theorem derivativeFiniteSumBound
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℝ) (x : E) (s : Finset ι) (k : ℕ) (hk : k ≤ 5)
    (hf : ∀ i, ContDiffAt ℝ 5 (f i) x)
    (C : ℝ) (hb : ∀ i ∈ s, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun z ↦ ∑ i ∈ s, f i z) x‖ ≤ (s.card : ℝ) * C := by
  rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ (hf i).of_le (by exact_mod_cast hk))]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans_eq (by simp [nsmul_eq_mul]))

set_option maxRecDepth 4096 in
private theorem jointNodePowerBound (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (i : Fin 8) (r : ℕ) (hr : r ≤ 4) :
    let f := fun z : ℝ × (Fin 8 → ℝ) ↦ prescribedParametricNode i z.1 ^ r
    ContDiffAt ℝ 5 f (q, w) ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f (q, w)‖ ≤ supplementDyadic 626 := by
  let s := restartFourQInterval ×ˢ (Set.univ : Set (Fin 8 → ℝ))
  let f := fun z : ℝ × (Fin 8 → ℝ) ↦ prescribedParametricNode i z.1
  let D := supplementDyadic 120
  have hAt : ContDiffAt ℝ 5 f (q, w) := by
    change ContDiffAt ℝ 5 (fun z : ℝ × (Fin 8 → ℝ) ↦ prescribedParametricNode i z.1) (q, w)
    exact (prescribedSpectralDerivativeBounds q hq i).2.1.contDiffAt.comp (q, w) contDiff_fst.contDiffAt
  refine ⟨hAt.pow r, ?_⟩
  intro k hk
  have hqUnique : UniqueDiffOn ℝ restartFourQInterval := by
    unfold restartFourQInterval
    exact uniqueDiffOn_Icc (by norm_num)
  have hs : UniqueDiffOn ℝ s := hqUnique.prod uniqueDiffOn_univ
  have hx : (q, w) ∈ s := ⟨hq, trivial⟩
  obtain ⟨hf, hb⟩ := prescribedJointNodeDerivativesWithin i q w hq
  have hD : 0 ≤ D := (zpow_pos (by norm_num) _).le
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs ((hAt.pow r).of_le (by exact_mod_cast hk)) hx]
  apply (prescribedMomentWeightedPower f hf hs hx 16 D (by norm_num) hD hb r k hk).trans
  have hp : (16 : ℝ) ^ r ≤ supplementDyadic 16 :=
    (pow_le_pow_right₀ (by norm_num) hr).trans (by norm_num [supplementDyadic])
  have hd : (r * D) ^ k ≤ supplementDyadic 610 := by
    have hC : (r : ℝ) * D ≤ supplementDyadic 122 := by
      calc
        _ ≤ 4 * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hD
        _ = _ := by
          rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic]]
          exact dyadicMultiply 2 120
    apply (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hD) hC k).trans
    apply (pow_le_pow_right₀ (by
      simpa only [supplementDyadic, zpow_zero] using (dyadicMonotone (a := 0) (b := 122) (by norm_num))) hk).trans
    unfold supplementDyadic
    rw [← zpow_natCast, ← zpow_mul]
    exact le_rfl
  have hp₀ : 0 ≤ ((r : ℝ) * D) ^ k := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) _
  have h16 : 0 ≤ supplementDyadic 16 := (zpow_pos (by norm_num) _).le
  calc
    _ ≤ supplementDyadic 16 * supplementDyadic 610 := mul_le_mul hp hd hp₀ h16
    _ = _ := dyadicMultiply 16 610

private theorem jointWeightDerivativeBound (q : ℝ) (w : Fin 8 → ℝ) (hw : ‖w‖ ≤ 2)
    (i : Fin 8) :
    let f := fun z : ℝ × (Fin 8 → ℝ) ↦ z.2 i
    ContDiffAt ℝ 5 f (q, w) ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f (q, w)‖ ≤ 2 * (1 : ℝ) ^ k := by
  let L : (ℝ × (Fin 8 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))
  refine ⟨L.contDiff.contDiffAt, ?_⟩
  intro k hk
  rw [← iteratedFDerivWithin_univ]
  exact (prescribedJointWeightDerivativesWithin Set.univ uniqueDiffOn_univ q w
    (Set.mem_univ _) hw i).2 k hk

set_option maxHeartbeats 1000000 in
theorem prescribedJointRawDerivativeBounds : PrescribedJointRawDerivativeBounds := by
  intro q hq w hw hdet
  let x := (q, w)
  have hdet₀ : (prescribedJointGram x).det ≠ 0 :=
    abs_pos.mp ((show 0 < supplementDyadic (-209) by unfold supplementDyadic; positivity).trans hdet)
  have hfactor (i : Fin 8) :
      ContDiffAt ℝ 5 (prescribedJointResidualFactor i) x ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedJointResidualFactor i) x‖ < supplementDyadic 20000 := by
    let c := prescribedJointCoefficient
    let p (j : Fin 4) := fun y : ℝ × (Fin 8 → ℝ) ↦ prescribedParametricNode i y.1 ^ (j.val + 1)
    let f (j : Fin 4) := fun y ↦ c j y * p j y
    let g := fun y ↦ ∑ j, f j y
    have hp (j : Fin 4) := jointNodePowerBound q hq w i (j.val + 1) (by omega)
    have hc (j : Fin 4) := prescribedJointCoefficientContDiffAt q hq w hdet₀ j
    have hf (j : Fin 4) : ContDiffAt ℝ 5 (f j) x := (hc j).mul (hp j).1
    have hg : ContDiffAt ℝ 5 g x := continuousDerivativeFiniteSum f x Finset.univ hf
    have hconst : ContDiffAt ℝ 5 (fun _ : ℝ × (Fin 8 → ℝ) ↦ (1 : ℝ)) x := contDiffAt_const
    refine ⟨hconst.add hg, ?_⟩
    intro k hk
    have hline (j : Fin 4) : ‖iteratedFDeriv ℝ k (f j) x‖ ≤ supplementDyadic 19631 := by
      have hcB (l : ℕ) (hl : l ≤ 5) :
          ‖iteratedFDeriv ℝ l (c j) x‖ ≤ supplementDyadic 19000 * (1 : ℝ) ^ l := by
        simpa only [one_pow, mul_one] using (prescribedJointCoefficientDerivativeBounds q hq w hw hdet j l hl).le
      have hpB (l : ℕ) (hl : l ≤ 5) :
          ‖iteratedFDeriv ℝ l (p j) x‖ ≤ supplementDyadic 626 * (1 : ℝ) ^ l := by
        simpa only [one_pow, mul_one] using (hp j).2 l hl
      apply (prescribedLocalWeightedDerivativeProduct _ _ _ x 5
        (supplementDyadic 19000) (supplementDyadic 626) 1 1 (hc j) (hp j).1
        (zpow_pos (by norm_num) _).le (zpow_pos (by norm_num) _).le
        zero_le_one zero_le_one hcB hpB k hk).trans
      have hpow : ((1 : ℝ) + 1) ^ k ≤ supplementDyadic 5 :=
        (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num [supplementDyadic])
      apply (mul_le_mul_of_nonneg_left hpow (by unfold supplementDyadic; positivity)).trans
      rw [dyadicMultiply, dyadicMultiply]
      exact le_rfl
    have hgB : ‖iteratedFDeriv ℝ k g x‖ ≤ supplementDyadic 19633 := by
      apply (derivativeFiniteSumBound f x Finset.univ k hk hf _ (fun j _ ↦ hline j)).trans
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic], dyadicMultiply]
      exact le_rfl
    have hconstB : ‖iteratedFDeriv ℝ k (fun _ : ℝ × (Fin 8 → ℝ) ↦ (1 : ℝ)) x‖ ≤ 1 := by
      cases k with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k => simp [iteratedFDeriv_succ_const]
    change ‖iteratedFDeriv ℝ k ((fun _ : ℝ × (Fin 8 → ℝ) ↦ (1 : ℝ)) + g) x‖ < _
    rw [iteratedFDeriv_add_apply (hconst.of_le (by exact_mod_cast hk)) (hg.of_le (by exact_mod_cast hk))]
    apply ((norm_add_le _ _).trans (add_le_add hconstB hgB)).trans_lt
    have hOne : 1 ≤ supplementDyadic 19633 := by
      simpa only [supplementDyadic, zpow_zero] using (dyadicMonotone (a := 0) (b := 19633) (by norm_num))
    apply (add_le_add hOne (le_refl _)).trans_lt
    rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic], dyadicMultiply]
    exact dyadicStrict (by norm_num)
  have hN (i : Fin 8) : ContDiffAt ℝ 5 (prescribedJointRawNumerator i) x ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedJointRawNumerator i) x‖ ≤ supplementDyadic 40013 := by
    let p := prescribedJointResidualFactor i
    let wfun := fun z : ℝ × (Fin 8 → ℝ) ↦ z.2 i
    have hP := hfactor i
    have hW := jointWeightDerivativeBound q w hw i
    refine ⟨hW.1.mul (hP.1.pow 2), ?_⟩
    have hp (l : ℕ) (hl : l ≤ 5) :
        ‖iteratedFDeriv ℝ l p x‖ ≤ supplementDyadic 20000 * (1 : ℝ) ^ l := by
      simpa only [one_pow, mul_one] using (hP.2 l hl).le
    have hsq (l : ℕ) (hl : l ≤ 5) : ‖iteratedFDeriv ℝ l (fun y ↦ p y ^ 2) x‖ ≤
        supplementDyadic 40000 * (2 : ℝ) ^ l := by
      simpa only [pow_two, dyadicMultiply, show (20000 : ℤ) + 20000 = 40000 by norm_num,
        show (1 : ℝ) + 1 = 2 by norm_num] using
        (prescribedLocalWeightedDerivativeProduct _ p p x 5 (supplementDyadic 20000)
          (supplementDyadic 20000) 1 1 hP.1 hP.1 (zpow_pos (by norm_num) _).le
          (zpow_pos (by norm_num) _).le zero_le_one zero_le_one hp hp l hl)
    intro k hk
    apply (prescribedLocalWeightedDerivativeProduct _ wfun (fun y ↦ p y ^ 2) x 5
      2 (supplementDyadic 40000) 1 2 hW.1 (hP.1.pow 2) (by norm_num)
      (zpow_pos (by norm_num) _).le zero_le_one (by norm_num) hW.2 hsq k hk).trans
    have hpow : ((1 : ℝ) + 2) ^ k ≤ supplementDyadic 12 :=
      (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num [supplementDyadic])
    apply (mul_le_mul_of_nonneg_left hpow (by unfold supplementDyadic; positivity)).trans
    rw [← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic], dyadicMultiply, dyadicMultiply]
    exact le_rfl
  refine ⟨hfactor, fun i ↦ ⟨(hN i).1, fun k hk ↦ ((hN i).2 k hk).trans_lt (dyadicStrict (by norm_num))⟩,
    continuousDerivativeFiniteSum _ x Finset.univ (fun i ↦ (hN i).1), ?_⟩
  intro k hk
  apply (derivativeFiniteSumBound prescribedJointRawNumerator x Finset.univ k hk
    (fun i ↦ (hN i).1) _ (fun i _ ↦ (hN i).2 k hk)).trans_lt
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  rw [show (8 : ℝ) = supplementDyadic 3 by norm_num [supplementDyadic], dyadicMultiply]
  exact dyadicStrict (by norm_num)

end ForsytheCG