module

public import RestartedCG.PrescribedPhysicalCoordinateTransferStatement
public import RestartedCG.PrescribedEuclideanField
public import RestartedCG.PrescribedFloquetVariation
public import RestartedCG.JointStateDerivativeJets

@[expose] public section


open ProofProject Set Metric

namespace ForsytheCG

set_option maxHeartbeats 2200000 in
theorem prescribedPhysicalCoordinateTransfer : PrescribedPhysicalCoordinateTransfer := by
  unfold PrescribedPhysicalCoordinateTransfer
  intro E W d γₑ center center' μ ν Ω T qStar q γ G₀ Gₑ J₀ r rState D U
    hμ hν hΩ hΩp hT hT2 hPer hODE hNear hCos hCenter hField
  let e := prescribedStateEquiv
  let L := prescribedLeadingWeightField d
  let I := ContinuousLinearMap.inr ℝ ℝ E
  let D₁ := supplementDyadic 2100000
  have hp (i : ℤ) : 0 < supplementDyadic i := zpow_pos (by norm_num) _
  have hD : D₁ ≤ D := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖((0 : ℝ),u)‖ ≤ 1*‖u‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul]
  have hFreq := prescribedFloquetFrequency d.omegaStar ν Ω T hΩ hΩp hT hT2 hν
  have hODE₀ (t : ℝ) : HasDerivAt γ (G₀ (γ t)) t := by
    have hh := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hODE t)
    change HasDerivAt γ (e.symm (e (G₀ (γ t)))) t at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  have hNear₀ (t : ℝ) : ‖γ t-center q‖ ≤ rState := by
    have h : ‖e.symm (γₑ t-e (center q))‖ ≤ 1*‖γₑ t-e (center q)‖ :=
      e.symm.toContinuousLinearMap.le_of_opNorm_le prescribedEuclideanField.2.1 _
    exact (by simpa only [map_sub,e.symm_apply_apply,one_mul] using h :
      ‖γ t-center q‖ ≤ ‖γₑ t-e (center q)‖).trans (hNear t)
  refine ⟨hFreq,fun t ↦ congrArg e.symm (hPer t),hODE₀,hNear₀,hCos,?_⟩
  obtain ⟨A,A₁,_,hA,hAjet⟩ := jointStateDerivativeJets E L
  let J := fun p : ℝ ↦ A (p,center p)
  let J₁ := fun p : ℝ ↦ A₁ (p,center p) (1,center' p)
  have hJ (p : ℝ) (hp' : p ∈ U) :
      HasDerivAt J (J₁ p) p ∧ ‖J₁ p‖ ≤ supplementDyadic 24200001 := by
    have h0 : ‖(0 : E)‖ ≤ rState := by rw [norm_zero]; exact (hp _).le
    obtain ⟨hDiff,hN⟩ := hField p hp' 0 h0
    have hJet := hAjet (p,center p) D₁ (hp _).le
      (by simpa only [add_zero] using hDiff) (by simpa only [add_zero] using hN)
    have hPath := (hasDerivAt_id p).prodMk (hCenter p hp').1
    refine ⟨hJet.1.comp_hasDerivAt p hPath,?_⟩
    have hb : ‖((1 : ℝ),center' p)‖ ≤ supplementDyadic 21200000 := by
      rw [Prod.norm_def,norm_one]
      refine max_le ?_ (hCenter p hp').2
      exact (show supplementDyadic 0 = 1 by norm_num [supplementDyadic]) ▸
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hm := ((A₁ (p,center p)).le_opNorm ((1 : ℝ),center' p)).trans
      (mul_le_mul hJet.2.2.2.1 hb (norm_nonneg _) (hp _).le)
    refine hm.trans ?_
    change supplementDyadic 2100000*supplementDyadic 21200000 ≤ _
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hq : q ∈ U := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hμ
    exact ⟨by linarith only [hlo],by linarith only [hhi]⟩
  have hqStar : qStar ∈ U := ⟨by linarith only [(hp (-359999999)).le],by linarith only [(hp (-359999999)).le]⟩
  have hLocal (p : ℝ) (hp' : p ∈ U) (u : E) (hu : ‖u‖ ≤ rState) :
      fderiv ℝ (fun v ↦ L (p,v)) (center p+u) = A (p,center p+u) ∧
      HasFDerivAt (fun e ↦ A (p,center p+e)) ((A₁ (p,center p+u)).comp I) u ∧
      ‖(A₁ (p,center p+u)).comp I‖ ≤ D := by
    obtain ⟨hF,hN⟩ := hField p hp' u hu
    have hJet := hAjet (p,center p+u) D₁ (hp _).le hF hN
    have hSimple (v : E) : HasFDerivAt (fun e : E ↦ (p,e)) I v :=
      (hasFDerivAt_const (𝕜 := ℝ) p v).prodMk (hasFDerivAt_id v)
    have hShift : HasFDerivAt (fun e : E ↦ (p,center p+e)) I u :=
      (hasFDerivAt_const (𝕜 := ℝ) p u).prodMk ((hasFDerivAt_id u).const_add (center p))
    refine ⟨?_,hJet.1.comp u hShift,?_⟩
    · rw [hA]
      exact (((hF.differentiableAt (by norm_num)).hasFDerivAt).comp _ (hSimple _)).fderiv
    · exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        simpa only [mul_one] using mul_le_mul hJet.2.2.2.1 hI (norm_nonneg _) (hp _).le)).trans hD
  have hLocalBound (u : E) (hu : ‖u‖ ≤ rState) :
      ‖A (q,center q+u)-J q‖ ≤ D*‖u‖ := by
    have h0 : (0 : E) ∈ closedBall 0 rState := mem_closedBall_self (hp _).le
    have hu' : u ∈ closedBall (0 : E) rState := by
      simpa only [mem_closedBall,dist_zero_right] using hu
    have hMem (x : E) (hx : x ∈ closedBall (0 : E) rState) : ‖x‖ ≤ rState :=
      by simpa only [mem_closedBall,dist_zero_right] using hx
    have h := (convex_closedBall (0 : E) rState).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx ↦ ((hLocal q hq x (hMem x hx)).2.1).hasFDerivWithinAt)
      (fun x hx ↦ (hLocal q hq x (hMem x hx)).2.2) h0 hu'
    simpa only [add_zero,sub_zero,J] using h
  have hVariation := prescribedFloquetVariation E (fun p u ↦ A (p,u)) center γ J₁ qStar μ
    hμ hJ hNear₀ hLocalBound
  intro t
  have hFirst : fderiv ℝ G₀ (γ t) = A (q,γ t) := by
    have h := (hLocal q hq (γ t-center q) (hNear₀ t)).1
    rwa [add_comm (center q),sub_add_cancel] at h
  have hCritical : J₀ = J qStar := by
    simpa only [add_zero,J,J₀,L] using
      (hLocal qStar hqStar 0 (by rw [norm_zero]; exact (hp _).le)).1
  rw [hFirst,hCritical]
  exact (hVariation t).le

end ForsytheCG
