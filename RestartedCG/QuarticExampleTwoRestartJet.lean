module

public import RestartedCG.QuarticExampleTwoRestartJetStatement
public import RestartedCG.QuarticExampleRawRestartJet

@[expose] public section


open scoped ContDiff
open Set Filter Topology

namespace ForsytheCG

open ProofProject

private theorem stepJet (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hw : ‖w‖ ≤ 2)
    (hdet : supplementDyadic (-209) < |(prescribedJointGram (q, w)).det|)
    (hden : supplementDyadic (-80) < prescribedJointRawNormalization (q, w)) :
    ContDiffAt ℝ 5 prescribedJointRawStep (q, w) ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedJointRawStep (q, w)‖ ≤
      supplementDyadic (40520 + 40021 * (k : ℤ)) := by
  let x := (q, w)
  let f := prescribedJointRawStep
  let p := ContinuousLinearMap.fst ℝ ℝ (Fin 8 → ℝ)
  let u := ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ)
  obtain ⟨hA, hB⟩ := prescribedJointRawRestartSharpJet q hq w hw hdet hden
  have hf : ContDiffAt ℝ 5 f x := p.contDiff.contDiffAt.prodMk hA
  refine ⟨hf, ?_⟩
  intro k hk
  let B := supplementDyadic (40520 + 40021 * (k : ℤ))
  have h1 : 1 ≤ B := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (40520 + 40021 * (k : ℤ))
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp : ‖iteratedFDeriv ℝ k p x‖ ≤ B := by
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      change ‖q‖ ≤ B
      have hq1 : ‖q‖ ≤ 4 := by
        rw [Real.norm_eq_abs, abs_le]
        unfold restartFourQInterval at hq
        constructor <;> linarith [hq.1, hq.2]
      apply hq1.trans
      change (4 : ℝ) ≤ (2 : ℝ) ^ (40520 + 40021 * (0 : ℤ))
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    | succ k =>
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_one, p.fderiv]
        exact (ContinuousLinearMap.norm_fst_le ..).trans h1
      | succ k =>
        rw [← norm_iteratedFDeriv_fderiv]
        have hd : fderiv ℝ (fun y ↦ p y) = fun _ ↦ p := funext fun _ ↦ p.fderiv
        rw [hd, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact zero_le_one.trans h1
  have hP := p.iteratedFDeriv_comp_left hf (show (k : ℕ∞ω) ≤ 5 by exact_mod_cast hk)
  have hU := u.iteratedFDeriv_comp_left hf (show (k : ℕ∞ω) ≤ 5 by exact_mod_cast hk)
  have hpF : p ∘ f = p := rfl
  have huF : u ∘ f = prescribedJointRawRestart := rfl
  rw [hpF] at hP
  rw [huF] at hU
  apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans h1)
  intro m
  have heP : (iteratedFDeriv ℝ k f x m).1 = iteratedFDeriv ℝ k p x m :=
    (DFunLike.congr_fun hP m).symm
  have heU : (iteratedFDeriv ℝ k f x m).2 = iteratedFDeriv ℝ k prescribedJointRawRestart x m :=
    (DFunLike.congr_fun hU m).symm
  rw [Prod.norm_def, heP, heU]
  exact max_le
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hp (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j))))
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hB k hk) (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j))))

set_option maxHeartbeats 1000000 in
theorem prescribedTwoRestartSharpJet : PrescribedTwoRestartSharpJet := by
  intro q hq w x y hw hu hdet hdet' hden hden'
  let f := prescribedJointRawStep
  have hf : ContDiffAt ℝ 5 f x := (stepJet q hq w hw hdet hden).1
  have hg : ContDiffAt ℝ 5 f y := (stepJet q hq y.2 hu hdet' hden').1
  have hF : ContDiffAt ℝ 5 prescribedJointRawReturn x := hg.comp x hf
  refine ⟨hF, ?_⟩
  intro k hk
  obtain ⟨u, huopen, hxu, hfu⟩ := hf.contDiffOn' (le_refl _) (by simp)
  obtain ⟨v, hvopen, hyv, hgv⟩ := hg.contDiffOn' (le_refl _) (by simp)
  have hfo : ContDiffOn ℝ 5 f u := by simpa using hfu
  have hgo : ContDiffOn ℝ 5 f v := by simpa using hgv
  have hpre : f ⁻¹' v ∈ 𝓝 x := hf.continuousAt.preimage_mem_nhds (hvopen.mem_nhds hyv)
  obtain ⟨U, hUpre, hUopen, hxU⟩ := mem_nhds_iff.mp hpre
  let s := u ∩ U
  have hs := (huopen.inter hUopen).uniqueDiffOn (𝕜 := ℝ)
  have ht := hvopen.uniqueDiffOn (𝕜 := ℝ)
  have hx : x ∈ s := ⟨hxu, hxU⟩
  have hmap : MapsTo f s v := fun _ hz ↦ hUpre hz.2
  have hG (l : ℕ) (hl : l ≤ k) :
      ‖iteratedFDerivWithin ℝ l f v y‖ ≤ supplementDyadic (40520 + 40021 * (k : ℤ)) := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ht (hg.of_le (by exact_mod_cast hl.trans hk)) hyv]
    exact ((stepJet q hq y.2 hu hdet' hden').2 l (hl.trans hk)).trans
      (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hA (l : ℕ) (hl₀ : 1 ≤ l) (hl : l ≤ k) :
      ‖iteratedFDerivWithin ℝ l f s x‖ ≤ supplementDyadic 80541 ^ l := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.of_le (by exact_mod_cast hl.trans hk)) hx]
    apply ((stepJet q hq w hw hdet hden).2 l (hl.trans hk)).trans
    unfold supplementDyadic
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hh := norm_iteratedFDerivWithin_comp_le
    hgo (hfo.mono inter_subset_left)
    (show (k : ℕ∞ω) ≤ 5 by exact_mod_cast hk) ht hs hmap hx hG hA
  have hFF : ContDiffAt ℝ 5 (f ∘ f) x := hF
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hFF.of_le (by exact_mod_cast hk)) hx] at hh
  apply hh.trans_lt
  have hfac : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
    apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
    norm_num [supplementDyadic, Nat.factorial]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (zpow_pos (by norm_num) _).le)
    (pow_nonneg (zpow_pos (by norm_num) _).le _)).trans_lt
  unfold supplementDyadic
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

theorem prescribedTwoRestartDerivativeBounds : PrescribedTwoRestartDerivativeBounds := by
  intro q hq w x y hw hy hdet hdet' hden hden'
  obtain ⟨hs, hb⟩ := prescribedTwoRestartSharpJet q hq w hw hy hdet hdet' hden hden'
  refine ⟨hs, fun k hk ↦ (hb k hk).trans_le ?_⟩
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

end ForsytheCG