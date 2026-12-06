module

public import RestartedCG.QuarticExampleLocalComposition
public import RestartedCG.QuarticExampleLocalDerivativeCalculus
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section


open Filter Set Topology
open scoped BigOperators ContDiff

namespace ForsytheCG

/-- Pointwise (C^3) regularity together with a common bound for its jets. -/
def CubicJetBound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) (C : ℝ) : Prop :=
  ContDiffAt ℝ 3 f x ∧ ∀ k ≤ 3, ‖iteratedFDeriv ℝ k f x‖ ≤ C

theorem CubicJetBound.mono {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {A B : ℝ} (hf : CubicJetBound f x A) (h : A ≤ B) :
    CubicJetBound f x B := ⟨hf.1, fun k hk ↦ (hf.2 k hk).trans h⟩

theorem CubicJetBound.add {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} {A B : ℝ} (hf : CubicJetBound f x A) (hg : CubicJetBound g x B) :
    CubicJetBound (f + g) x (A + B) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro k hk
  rw [iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)) (hg.1.of_le (by exact_mod_cast hk))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

theorem CubicJetBound.const {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x : E) : CubicJetBound (fun _ ↦ c) x ‖c‖ := by
  refine ⟨contDiffAt_const, ?_⟩
  intro k hk
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k => simp [iteratedFDeriv_succ_const]

theorem CubicJetBound.linear {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x : E) (C : ℝ) (hC : 1 ≤ C) (hL : ‖L‖ ≤ 1) (hval : ‖L x‖ ≤ C) :
    CubicJetBound L x C := by
  refine ⟨L.contDiff.contDiffAt, ?_⟩
  intro k hk
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hval
  | succ k =>
    apply (prescribedLinearPositiveOrderJet L x (k + 1) (by omega)).trans
    apply le_trans _ hC
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg L) hL (k + 1)

theorem CubicJetBound.linearLeft {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {x : E} {C : ℝ} (hf : CubicJetBound f x C)
    (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) : CubicJetBound (L ∘ f) x C := by
  refine ⟨L.contDiff.contDiffAt.comp x hf.1, ?_⟩
  intro k hk
  rw [L.iteratedFDeriv_comp_left hf.1 (show (k : ℕ∞ω) ≤ 3 by exact_mod_cast hk)]
  apply (L.norm_compContinuousMultilinearMap_le _).trans
  simpa only [one_mul] using mul_le_mul hL (hf.2 k hk) (norm_nonneg _) zero_le_one

theorem CubicJetBound.clmApply {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {g : E → F} {x : E} {A B : ℝ}
    (hf : CubicJetBound f x A) (hg : CubicJetBound g x B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CubicJetBound (fun z ↦ f z (g z)) x (8 * A * B) := by
  have hfg := hf.1.clm_apply hg.1
  refine ⟨hfg, ?_⟩
  intro k hk
  obtain ⟨u, hu, hxu, hfu⟩ := hf.1.contDiffOn' (le_refl _) (by simp)
  obtain ⟨v, hv, hxv, hgv⟩ := hg.1.contDiffOn' (le_refl _) (by simp)
  have hfo : ContDiffOn ℝ 3 f u := by simpa using hfu
  have hgo : ContDiffOn ℝ 3 g v := by simpa using hgv
  let s := u ∩ v
  have hs := (hu.inter hv).uniqueDiffOn (𝕜 := ℝ)
  have hx : x ∈ s := ⟨hxu, hxv⟩
  have hj : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hfg.of_le hj) hx]
  apply (norm_iteratedFDerivWithin_clm_apply (hfo.mono inter_subset_left)
    (hgo.mono inter_subset_right) hs hx hj).trans
  have hsF (j : ℕ) (h : j ≤ k) : ‖iteratedFDerivWithin ℝ j f s x‖ ≤ A := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.1.of_le (by exact_mod_cast h.trans hk)) hx]
    exact hf.2 j (h.trans hk)
  have hsG (j : ℕ) (h : j ≤ k) : ‖iteratedFDerivWithin ℝ j g s x‖ ≤ B := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.1.of_le (by exact_mod_cast h.trans hk)) hx]
    exact hg.2 j (h.trans hk)
  have hb := Finset.sum_le_sum (s := Finset.range (k + 1)) (fun i hi ↦
    mul_le_mul (mul_le_mul_of_nonneg_left
      (hsF i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (Nat.cast_nonneg (k.choose i)))
      (hsG (k - i) (Nat.sub_le k i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA))
  apply hb.trans
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat]
  have h : (2 : ℝ) ^ k ≤ 8 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hA) hB

theorem CubicJetBound.mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {A B : ℝ}
    (hf : CubicJetBound f x A) (hg : CubicJetBound g x B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CubicJetBound (f * g) x (8 * A * B) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro k hk
  have hfB (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j f x‖ ≤ A * (1 : ℝ) ^ j := by
    simpa only [one_pow, mul_one] using hf.2 j hj
  have hgB (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j g x‖ ≤ B * (1 : ℝ) ^ j := by
    simpa only [one_pow, mul_one] using hg.2 j hj
  apply (prescribedLocalWeightedDerivativeProduct E f g x 3 A B 1 1 hf.1 hg.1 hA hB
    zero_le_one zero_le_one hfB hgB k hk).trans
  have h : ((1 : ℝ) + 1) ^ k ≤ 8 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
  calc
    _ ≤ A * B * 8 := mul_le_mul_of_nonneg_left h (mul_nonneg hA hB)
    _ = _ := by ring

end ForsytheCG