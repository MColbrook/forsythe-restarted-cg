module

public import RestartedCG.EquilibriumBranchDifferentialsStatement

@[expose] public section


open Set Filter
open scoped Topology ContDiff

namespace ForsytheCG

set_option maxHeartbeats 1200000 in
theorem equilibriumBranchDifferentials : EquilibriumBranchDifferentials := by
  intro Z _ _ G z z₁ z₂ U D I c v J J₁ hOpen hD hBranch
  let E := ℝ × Z
  let G₁ := fderiv ℝ G
  let G₂ := fderiv ℝ G₁
  let P := (ContinuousLinearMap.compL ℝ Z E Z).flip I
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0 : ℝ),x)‖ ≤ 1*‖x‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul]
  have hG₁ (q : ℝ) (hq : q ∈ U) : ‖G₁ (c q)‖ ≤ D := by
    dsimp only [G₁]
    rw [← norm_iteratedFDeriv_one G]
    exact (hBranch q hq).2.2.2.2.1
  have hG₂ (q : ℝ) (hq : q ∈ U) : ‖G₂ (c q)‖ ≤ D := by
    dsimp only [G₂,G₁]
    rw [← norm_iteratedFDeriv_one (fderiv ℝ G),norm_iteratedFDeriv_fderiv]
    exact (hBranch q hq).2.2.2.2.2
  have hc (q : ℝ) (hq : q ∈ U) : HasDerivAt c (v q) q :=
    (hasDerivAt_id q).prodMk (hBranch q hq).2.2.1
  have hv (q : ℝ) (hq : q ∈ U) : HasDerivAt v ((0 : ℝ),z₂ q) q :=
    (hasDerivAt_const q (1 : ℝ)).prodMk (hBranch q hq).2.2.2.1
  have hDG (q : ℝ) (hq : q ∈ U) : HasFDerivAt G (G₁ (c q)) (c q) :=
    ((hBranch q hq).2.1.differentiableAt (by norm_num)).hasFDerivAt
  have hDG₁ (q : ℝ) (hq : q ∈ U) : HasFDerivAt G₁ (G₂ (c q)) (c q) :=
    (((hBranch q hq).2.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hVan (q : ℝ) (hq : q ∈ U) : G₁ (c q) (v q) = 0 := by
    have he : (fun r ↦ G (c r)) =ᶠ[𝓝 q] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hOpen.mem_nhds hq) (fun r hr ↦ (hBranch r hr).1)
    have h := (hDG q hq).comp_hasDerivAt q (hc q hq)
    exact h.unique ((hasDerivAt_const q (0 : Z)).congr_of_eventuallyEq he)
  intro q hq
  have hCurv : HasDerivAt (fun t ↦ G₁ (c t)) (G₂ (c q) (v q)) q :=
    (hDG₁ q hq).comp_hasDerivAt q (hc q hq)
  have hJ : HasDerivAt J (J₁ q) q := P.hasFDerivAt.comp_hasDerivAt q hCurv
  have hVnorm : ‖v q‖ ≤ 1+‖z₁ q‖ := by
    change ‖((1 : ℝ),z₁ q)‖ ≤ _
    rw [Prod.norm_def,norm_one]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)
  have hEq₁ : J q (z₁ q) = -G₁ (c q) (1,0) := by
    have he : v q = ((1 : ℝ),0) + (0,z₁ q) := by
      change ((1 : ℝ),z₁ q) = ((1 : ℝ),0)+(0,z₁ q)
      simp
    have hv := hVan q hq
    rw [he,map_add] at hv
    exact eq_neg_of_add_eq_zero_right hv
  have hEq₂ : J q (z₂ q) = -G₂ (c q) (v q) (v q) := by
    have he : (fun t ↦ G₁ (c t) (v t)) =ᶠ[𝓝 q] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hOpen.mem_nhds hq) (fun t ht ↦ hVan t ht)
    have hh : HasDerivAt (fun t ↦ G₁ (c t) (v t))
        (G₂ (c q) (v q) (v q)+G₁ (c q) (0,z₂ q)) q :=
      hCurv.clm_apply (hv q hq)
    exact eq_neg_of_add_eq_zero_right (hh.unique ((hasDerivAt_const q (0 : Z)).congr_of_eventuallyEq he))
  refine ⟨hJ,?_,?_,?_⟩
  · rw [hEq₁,norm_neg]
    have h1 : ‖((1 : ℝ),(0 : Z))‖ = 1 := by rw [Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one]
    exact ((G₁ (c q)).le_opNorm _).trans (by rw [h1,mul_one]; exact hG₁ q hq)
  · change ‖(G₂ (c q) (v q)).comp I‖ ≤ _
    have hN := ((G₂ (c q)).le_opNorm (v q)).trans
      (mul_le_mul (hG₂ q hq) hVnorm (norm_nonneg _) hD)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simpa only [mul_one] using
      (mul_le_mul hN hI (norm_nonneg _) (mul_nonneg hD (by positivity))))
  · rw [hEq₂,norm_neg]
    calc
      _ ≤ ‖G₂ (c q) (v q)‖*‖v q‖ := (G₂ (c q) (v q)).le_opNorm _
      _ ≤ (D*(1+‖z₁ q‖))*(1+‖z₁ q‖) := mul_le_mul
        (((G₂ (c q)).le_opNorm _).trans (mul_le_mul (hG₂ q hq) hVnorm (norm_nonneg _) hD))
        hVnorm (norm_nonneg _) (mul_nonneg hD (by positivity))
      _ = _ := by ring

end ForsytheCG
