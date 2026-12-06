module

public import RestartedCG.PrescribedCanonicalShadowInWeightChartStatement
public import RestartedCG.PrescribedCanonicalPeriodicOrbitShadow
public import RestartedCG.PrescribedCenterTube
public import RestartedCG.PrescribedSeedReconstruction
public import RestartedCG.QuarticExampleScaledSource
public import RestartedCG.QuarticExampleLeadingFieldJet
public import RestartedCG.JointStateDerivativeJets

@[expose] public section


open ProofProject Filter Set Metric NormedSpace
open scoped Topology ContDiff

namespace ForsytheCG

set_option maxHeartbeats 3500000 in
theorem prescribedCanonicalShadowInWeightChart : PrescribedCanonicalShadowInWeightChart := by
  unfold PrescribedCanonicalShadowInWeightChart
  intro E R C α c v qStar omega d hd q T V γ J Q R₀ center G F Jc D K τ h w
    hq hA hCenter hT₁ hT₂ hOmega hSum hProj hSplit hRank hProjNorm hPeriod hOrbit hNear hVariation hCos hRem
  let L := prescribedLeadingWeightField d
  let I := ContinuousLinearMap.inr ℝ ℝ E
  let U := fun u : E ↦ (q,u)
  let δ := supplementDyadic (-81000000)
  have hpos (i : ℤ) : 0 < supplementDyadic i := zpow_pos (by norm_num) _
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0 : ℝ),x)‖ ≤ 1*‖x‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul]
  have hU (u : E) : HasFDerivAt U I u := (hasFDerivAt_const (𝕜 := ℝ) q u).prodMk (hasFDerivAt_id u)
  obtain ⟨hGeometry,_,hTube,hTime⟩ := prescribedCenterTube (α q) V (c q) hA hCenter
  have hB (u : E) (hu : ‖u-center‖ ≤ supplementDyadic (-100)) :
      ContDiffAt ℝ 3 L (q,u) ∧ ∀ k ≤ 3, ‖iteratedFDeriv ℝ k L (q,u)‖ ≤ D := by
    obtain ⟨ha,_,_,hn⟩ := hGeometry u hu
    obtain ⟨hDiff,hBounds⟩ := prescribedLeadingWeightFieldDerivativeBounds α c v qStar omega hd q hq u ha hn
    exact ⟨hDiff,fun k hk ↦ (hBounds k hk).le.trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩
  obtain ⟨DG,DG₁,_,hDG,hJet⟩ := jointStateDerivativeJets E L
  let G₀' := fun u ↦ DG (q,u)
  let G₂ := fun u ↦ (DG₁ (q,u)).comp I
  have hDiff (u : E) (hu : ‖u-center‖ ≤ supplementDyadic (-100)) :
      HasFDerivAt G (G₀' u) u ∧ HasFDerivAt G₀' (G₂ u) u ∧
      ‖G u‖ ≤ D ∧ ‖G₀' u‖ ≤ D ∧ ‖G₂ u‖ ≤ D := by
    obtain ⟨hCont,hD⟩ := hB u hu
    obtain ⟨hDG₁,_,hbn,hbn₁,_⟩ := hJet (q,u) D (hpos _).le hCont (fun k _ hk ↦ hD k hk)
    have hF : HasFDerivAt L (fderiv ℝ L (q,u)) (q,u) :=
      (hCont.differentiableAt (by norm_num)).hasFDerivAt
    refine ⟨?_,hDG₁.comp u (hU u),?_,hbn,?_⟩
    · change HasFDerivAt (L ∘ U) (DG (q,u)) u
      rw [hDG]
      exact hF.comp u (hU u)
    · simpa only [norm_iteratedFDeriv_zero] using hD 0 (by norm_num)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        simpa only [mul_one] using mul_le_mul hbn₁ hI (norm_nonneg _) (hpos _).le)
  have hG' (u : E) (hu : ‖u-center‖ ≤ supplementDyadic (-100)) :
      fderiv ℝ G u = G₀' u := (hDiff u hu).1.fderiv
  have hγ (u : ℝ) : ‖γ u-center‖ < supplementDyadic (-100) :=
    (hNear u).trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have hG'' (u : ℝ) : HasFDerivAt (fderiv ℝ G) (G₂ (γ u)) (γ u) := by
    have hEvent : (fderiv ℝ G) =ᶠ[𝓝 (γ u)] G₀' :=
      Filter.eventually_of_mem
        (IsOpen.mem_nhds (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const) (hγ u))
        (fun p hp ↦ hG' p (le_of_lt hp))
    exact ((hDiff (γ u) (hγ u).le).2.1).congr_of_eventuallyEq hEvent
  have hTubeAt (u : ℝ) (e : E) (he : ‖e‖ ≤ K*δ) :
      ‖γ u+e-center‖ ≤ supplementDyadic (-100) := by
    have heq : γ u+e-center = (γ u-center)+e := by abel
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add (hNear u) he).trans hTube)
  have hBall (u : ℝ) (p : E) (hp : p ∈ closedBall (γ u) (K*δ)) :
      ‖p-center‖ ≤ supplementDyadic (-100) := by
    have he : ‖p-γ u‖ ≤ K*δ := hp
    have h := hTubeAt u (p-γ u) he
    rw [add_comm (γ u),sub_add_cancel] at h
    exact h
  have hFieldTube (k : ℕ) (e : E) (he : ‖e‖ ≤ K*δ) :
      HasFDerivAt G (fderiv ℝ G (γ (τ k)+e)) (γ (τ k)+e) ∧
      ‖fderiv ℝ G (γ (τ k)+e)-fderiv ℝ G (γ (τ k))‖ ≤ D*‖e‖ := by
    let y := γ (τ k)+e
    refine ⟨(hDiff y (hTubeAt (τ k) e he)).1.differentiableAt.hasFDerivAt,?_⟩
    have hK : 0 ≤ K*δ := mul_nonneg (hpos _).le (hpos _).le
    have h₀ : γ (τ k) ∈ closedBall (γ (τ k)) (K*δ) := mem_closedBall_self hK
    have h₁ : y ∈ closedBall (γ (τ k)) (K*δ) := by
      change ‖γ (τ k)+e-γ (τ k)‖ ≤ _
      rw [add_comm,add_sub_cancel_right]
      exact he
    have hu := (convex_closedBall (γ (τ k)) (K*δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p hp ↦ ((hDiff p (hBall (τ k) p hp)).2.1).hasFDerivWithinAt)
      (fun p hp ↦ (hDiff p (hBall (τ k) p hp)).2.2.2.2) h₀ h₁
    rw [hG' y (hTubeAt (τ k) e he),hG' _ (hγ _).le]
    simpa only [y,add_comm (γ (τ k)) e,add_sub_cancel_right] using hu
  have hR (k : ℕ) (e : E) (he : ‖e‖ ≤ K*δ) :=
    hRem (h k) (γ (τ k)+e) (hTime k).1 (hTime k).2.1 (hTubeAt (τ k) e he)
  have hRlip (k : ℕ) (e f : E) (he : ‖e‖ ≤ K*δ) (hf : ‖f‖ ≤ K*δ) :
      ‖R₀ (h k) (γ (τ k)+e)-R₀ (h k) (γ (τ k)+f)‖ ≤ D*‖e-f‖ := by
    let B := closedBall (γ (τ k)) (K*δ)
    have he' : γ (τ k)+e ∈ B := by
      change ‖γ (τ k)+e-γ (τ k)‖ ≤ _
      rw [add_comm,add_sub_cancel_right]
      exact he
    have hf' : γ (τ k)+f ∈ B := by
      change ‖γ (τ k)+f-γ (τ k)‖ ≤ _
      rw [add_comm,add_sub_cancel_right]
      exact hf
    have hRDeriv (p : E) (hp : p ∈ B) :
        HasFDerivAt (R₀ (h k)) (fderiv ℝ (R₀ (h k)) p) p ∧
        ‖fderiv ℝ (R₀ (h k)) p‖ ≤ D := by
      obtain ⟨L,hL,hC⟩ := (hRem (h k) p (hTime k).1 (hTime k).2.1 (hBall (τ k) p hp)).2.2
      rw [hL.fderiv]
      exact ⟨hL,hC⟩
    have hc := (convex_closedBall (γ (τ k)) (K*δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p hp ↦ (hRDeriv p hp).1.hasFDerivWithinAt) (fun p hp ↦ (hRDeriv p hp).2) hf' he'
    simpa only [add_sub_add_left_eq_sub] using hc
  let wt := fun t u ↦ prescribedRawChartInv d q (prescribedWeightScale t u)
  have hState (k : ℕ) (u : E) (hu : ‖u-γ (τ k)‖ ≤ K*(w k)⁻¹) :
      ‖u-center‖ ≤ supplementDyadic (-100) := by
    have hK : 0 ≤ K := (hpos _).le
    have he : ‖u-γ (τ k)‖ ≤ K*δ := hu.trans (mul_le_mul_of_nonneg_left (hTime k).2.2 hK)
    have hm := hTubeAt (τ k) (u-γ (τ k)) he
    rw [add_comm (γ (τ k)),sub_add_cancel] at hm
    exact hm
  have hWeight (k : ℕ) (u : E) (hu : ‖u-γ (τ k)‖ ≤ K*(w k)⁻¹) (i : Fin 8) :
      0 < wt (h k) u i := by
    obtain ⟨hu₀,huV,huE,_⟩ := hGeometry u (hState k u hu)
    let v : Fin 4 → ℝ := ![u 1,u 2,u 3,u 4]
    let e : Fin 2 → ℝ := ![u 5,u 6]
    have he (j : Fin 2) : e j=u (prescribedChartExterior j) := by fin_cases j <;> rfl
    have hhk : 0 < h k := (hTime k).1
    have hh := prescribedScaledRawSource d hd q hq (u 0) (h k) V v e hu₀ hCenter huV
      (fun j ↦ by rw [he]; exact huE j)
      (by rw [abs_of_pos hhk]; exact (hTime k).2.1)
    have hz := ((hh.2 (hTime k).1).1 i)
    change 0 < prescribedRawWeights d q (u 0)
      ![h k*u 1,h k*u 2,h k*u 3,h k*u 4] ![(h k)^2*u 5,(h k)^2*u 6] i
    have hv : (![h k*u 1,h k*u 2,h k*u 3,h k*u 4] : Fin 4 → ℝ) = fun j ↦ h k*v j := by
      funext j; fin_cases j <;> rfl
    have he' : (![(h k)^2*u 5,(h k)^2*u 6] : Fin 2 → ℝ) = fun j ↦ (h k)^2*e j := by
      funext j; fin_cases j <;> rfl
    rwa [hv,he']
  obtain ⟨X,Y,B,S,hX,hDX,hY,hExp,hS,hComm,hCanonical,hUnique,hConv⟩ :=
    prescribedCanonicalPeriodicOrbitShadow (Fin 8) F R₀ G (fderiv ℝ G) G₂ γ J Q T omega wt
      hT₁ hT₂ hOmega hSum hProj hSplit hRank hProjNorm hPeriod hOrbit
      (fun u ↦ ⟨(hDiff (γ u) (hγ u).le).1.differentiableAt.hasFDerivAt,hG'' u⟩)
      (fun u ↦ by rw [hG' _ (hγ u).le]; exact (hDiff (γ u) (hγ u).le).2.2)
      hVariation hFieldTube (fun k e he ↦ ⟨(hR k e he).1,(hR k e he).2.1⟩) hRlip hWeight
  obtain ⟨z,hAdmissible,hUnique'⟩ := hUnique
  obtain ⟨hDist,hLimit,_⟩ := hConv z hAdmissible
  have hBox' (k : ℕ) := hGeometry (z k) (hState k (z k) (hDist k))
  have hT : 0 < T := by linarith only [hT₁]
  have hContinuous : Continuous γ := continuous_iff_continuousAt.mpr fun u ↦ (hOrbit u).continuousAt
  have hSeed := prescribedSeedReconstruction α c v qStar omega hd q T V γ z hq hT hContinuous hPeriod
    hCos hCenter (fun k ↦ ⟨(hTime k).1,(hTime k).2.1,(hBox' k).1,(hBox' k).2.1,(hBox' k).2.2.1⟩)
    hAdmissible.2.2 hLimit
  exact ⟨X,Y,B,S,z,hX,hDX,hY,hExp,hS,hComm,hCanonical,hAdmissible,hUnique',hLimit,hSeed⟩

end ForsytheCG
