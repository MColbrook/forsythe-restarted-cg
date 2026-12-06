module

public import RestartedCG.QuarticExampleLocalDerivativeCalculusStatement
public import RestartedCG.QuarticExampleReciprocalDerivatives
public import RestartedCG.QuarticExampleWeightedDerivative

@[expose] public section


open scoped ContDiff
open Filter Set Topology

namespace ForsytheCG

theorem prescribedLocalWeightedDerivativeProduct : PrescribedLocalWeightedDerivativeProduct := by
  intro E _ _ f g x n C₁ C₂ R₁ R₂ hf hg hC₁ hC₂ hR₁ hR₂ hF hG j hj
  obtain ⟨u, hu, hxu, hfu⟩ := hf.contDiffOn' (le_refl _) (by simp)
  obtain ⟨v, hv, hxv, hgv⟩ := hg.contDiffOn' (le_refl _) (by simp)
  have hfo : ContDiffOn ℝ n f u := by simpa using hfu
  have hgo : ContDiffOn ℝ n g v := by simpa using hgv
  let s := u ∩ v
  have hs := (hu.inter hv).uniqueDiffOn (𝕜 := ℝ)
  have hx : x ∈ s := ⟨hxu, hxv⟩
  have hfB (k : ℕ) (hk : k ≤ n) : ‖iteratedFDerivWithin ℝ k f s x‖ ≤ C₁ * R₁ ^ k := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.of_le (by exact_mod_cast hk)) hx]
    exact hF k hk
  have hgB (k : ℕ) (hk : k ≤ n) : ‖iteratedFDerivWithin ℝ k g s x‖ ≤ C₂ * R₂ ^ k := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.of_le (by exact_mod_cast hk)) hx]
    exact hG k hk
  have hfg := (hf.mul hg).of_le (show (j : ℕ∞ω) ≤ n by exact_mod_cast hj)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs hfg hx]
  exact prescribedWeightedDerivativeProduct E f g s x n C₁ C₂ R₁ R₂
    (hfo.mono inter_subset_left) (hgo.mono inter_subset_right) hs hx
    hC₁ hC₂ hR₁ hR₂ hfB hgB j hj

/-- The local norm estimate for composition with the scalar reciprocal. -/
theorem localOneDivDerivativeBounds
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (hf : ContDiffAt ℝ 5 f x) (hfx : f x ≠ 0) (C R : ℝ) (hR : 1 ≤ R)
    (hC : ∀ j ≤ 5, ‖iteratedFDeriv ℝ j (fun t : ℝ ↦ 1 / t) (f x)‖ ≤ C)
    (hdb : ∀ j ≤ 5, ‖iteratedFDeriv ℝ j f x‖ ≤ R) :
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun z ↦ 1 / f z) x‖ ≤
      (k.factorial : ℝ) * C * R ^ k := by
  intro k hk
  let g (t : ℝ) := 1 / t
  let t : Set ℝ := {r | r ≠ 0}
  have ht : IsOpen t := isOpen_ne
  have hx₀ : f x ∈ t := hfx
  have hAtG (r : ℝ) (hr : r ∈ t) : ContDiffAt ℝ 5 g r :=
    contDiffAt_const.div (contDiffAt_id : ContDiffAt ℝ 5 (id : ℝ → ℝ) r) hr
  obtain ⟨u, hu, hxu, hfu⟩ := hf.contDiffOn' (le_refl _) (by simp)
  have hfo : ContDiffOn ℝ 5 f u := by simpa using hfu
  have hpre : f ⁻¹' t ∈ 𝓝 x := hf.continuousAt.preimage_mem_nhds (ht.mem_nhds hx₀)
  obtain ⟨v, hvsub, hv, hxv⟩ := mem_nhds_iff.mp hpre
  let s := u ∩ v
  have hs := (hu.inter hv).uniqueDiffOn (𝕜 := ℝ)
  have hx : x ∈ s := ⟨hxu, hxv⟩
  have hmap : MapsTo f s t := fun _ hz ↦ hvsub hz.2
  have hG (j : ℕ) (hj : j ≤ k) : ‖iteratedFDerivWithin ℝ j g t (f x)‖ ≤ C := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn
      ((hAtG _ hx₀).of_le (by exact_mod_cast hj.trans hk)) hx₀]
    exact hC j (hj.trans hk)
  have hF (j : ℕ) (hpos : 1 ≤ j) (hj : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j f s x‖ ≤ R ^ j := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.of_le (by exact_mod_cast hj.trans hk)) hx]
    exact (hdb j (hj.trans hk)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hR hpos)
  have hh := norm_iteratedFDerivWithin_comp_le
    (fun r hr ↦ (hAtG r hr).contDiffWithinAt) (hfo.mono inter_subset_left)
    (show (k : ℕ∞ω) ≤ 5 by exact_mod_cast hk) ht.uniqueDiffOn hs hmap hx hG hF
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs
    ((hAtG _ hx₀).comp x hf |>.of_le (by exact_mod_cast hk)) hx] at hh
  exact hh

theorem prescribedLocalReciprocalComposition : PrescribedLocalReciprocalComposition := by
  intro E _ _ f x hf hden hdb k hk
  have hden₀ : 0 < supplementDyadic (-209) := zpow_pos (by norm_num) _
  have hDx : f x ≠ 0 := abs_pos.mp (hden₀.trans hden)
  have hD : 1 ≤ supplementDyadic 2800 := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (2800 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  apply (localOneDivDerivativeBounds f x hf hDx
    (supplementDyadic 1262) (supplementDyadic 2800) hD
    (fun j hj ↦ (prescribedReciprocalDerivativeBounds (f x) hden j hj).le) hdb k hk).trans
  have hfac : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
    apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
    norm_num [supplementDyadic, Nat.factorial]
  have hpp : supplementDyadic 7 * supplementDyadic 1262 = supplementDyadic 1269 := by
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  rw [← hpp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (zpow_pos (by norm_num) _).le)
    (pow_nonneg (zpow_pos (by norm_num) _).le _)

end ForsytheCG