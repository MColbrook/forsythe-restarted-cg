module

public import RestartedCG.QuarticExampleWeightConjugacyDiscreteStatement
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

private theorem derivativesEqualOnDiscrete
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : ℝ → Y} {u v : Y}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0)
    (h0 : f 0 = g 0)
    (he : ∀ᶠ n : ℕ in atTop, f (n : ℝ)⁻¹ = g (n : ℝ)⁻¹) : u = v := by
  let t := fun n : ℕ ↦ (n : ℝ)⁻¹
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    exact inv_ne_zero hn0
  have hF := hf.tendsto_slope_zero.comp ht
  have hG := hg.tendsto_slope_zero.comp ht
  have hEq : (fun n ↦ (t n)⁻¹ • (f (0+t n) - f 0)) =ᶠ[atTop]
      (fun n ↦ (t n)⁻¹ • (g (0+t n) - g 0)) := by
    filter_upwards [he] with n hn
    simp only [zero_add, t, hn, h0]
  exact tendsto_nhds_unique hF (hG.congr' hEq.symm)


theorem prescribedWeightConjugacyDiscreteFirstJet : PrescribedWeightConjugacyDiscreteFirstJet := by
  intro X Y _ _ _ _ C S F Gsc Gwt z D
  dsimp only
  intro hS0 hF0 hS hC hF hConj
  let Φ := (ContinuousLinearMap.fst ℝ ℝ Y).smulRight (Gwt (C 0 z)) +
    ContinuousLinearMap.snd ℝ ℝ Y
  have hPlus : HasDerivAt (fun t : ℝ ↦ t / (1 + t)) 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_add 1) (by norm_num)
    have hFun : (id : ℝ → ℝ) / (fun t ↦ 1 + id t) = (fun t ↦ t / (1 + t)) := rfl
    rw [hFun] at h
    norm_num at h
    exact h
  have htC₀ : HasDerivAt (fun t : ℝ ↦ (t, z)) ((1 : ℝ), (0 : X)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z)
  have htC : HasDerivAt (fun t : ℝ ↦ C t z) (D (1, 0)) 0 := by
    simpa only [Function.comp_def] using hC.comp_hasDerivAt 0 htC₀
  have hInner : HasDerivAt (fun t : ℝ ↦ (t, C t z)) ((1 : ℝ), D (1, 0)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk htC
  have hLeft : HasDerivAt (fun t : ℝ ↦ F t (C t z)) (Gwt (C 0 z) + D (1, 0)) 0 := by
    change HasFDerivAt (fun p : ℝ × Y ↦ F p.1 p.2) Φ (0, C 0 z) at hF
    have h := hF.comp_hasDerivAt 0 hInner
    simpa [Φ, Function.comp_def] using h
  have hInnerR := hPlus.prodMk hS
  have hCR : HasFDerivAt (fun p : ℝ × X ↦ C p.1 p.2) D ((0 : ℝ) / (1 + 0), S 0 z) := by
    simpa only [zero_div, hS0] using hC
  have hRight : HasDerivAt (fun t : ℝ ↦ C (t / (1 + t)) (S t z)) (D (1, Gsc z)) 0 := by
    simpa only [Function.comp_def] using hCR.comp_hasDerivAt 0 hInnerR
  have hder := derivativesEqualOnDiscrete hLeft hRight (by simp [hF0, hS0]) hConj
  have hp : ((1 : ℝ), Gsc z) = ((1 : ℝ), (0 : X)) + (0, Gsc z) := by simp
  rw [hp, map_add] at hder
  refine ⟨add_right_cancel (hder.trans (add_comm _ _)), ?_⟩
  let A := ContinuousLinearMap.inr ℝ ℝ X
  have hAffine : HasFDerivAt (fun x : X ↦ ((0, x) : ℝ × X)) A z := A.hasFDerivAt
  exact hC.comp z hAffine


end ForsytheCG
