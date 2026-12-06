module

public import RestartedCG.PrescribedConfigurationFromRealChartStatement
public import RestartedCG.PrescribedConfigurationFromWeightedBranch
public import RestartedCG.PrescribedWeightedBranchSpectralData
public import RestartedCG.QuarticExampleWeightedCentersAnalytic
public import RestartedCG.QuarticExampleScaledNormalCenterNorm
public import RestartedCG.PrescribedGlobalWeightedEquilibrium
public import RestartedCG.PrescribedAnalyticCenterJacobian
public import RestartedCG.PrescribedNewtonParameterInterval
public import RestartedCG.QuarticExampleLeadingFieldJet
public import RestartedCG.QuarticExampleExactWeightedExpansion
public import RestartedCG.PrescribedBranchSelection

@[expose] public section


open Filter Set
open scoped Topology ContDiff

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem prescribedConfigurationFromRealChart : PrescribedConfigurationFromRealChart := by
  intro hb d hd E L M e z J p hL hIn hM hC
  let V := prescribedScaledNormalCenter d
  let G := prescribedLeadingWeightField d
  let U := interior restartFourQInterval
  let I := ContinuousLinearMap.inr ℝ ℝ E
  have hPos (n : ℤ) : 0 < supplementDyadic n := zpow_pos (by norm_num) _
  have hq : d.qStar ∈ U := prescribedNewtonParameterInterval d hd
    ⟨sub_le_self _ (hPos _).le,le_add_of_nonneg_right (hPos _).le⟩
  have hqc := interior_subset hq
  have hZA : AnalyticOnNhd ℝ z U := by
    intro q hq
    exact (prescribedWeightedCentersAnalytic hb (d := d) rfl hd).2 q (interior_subset hq)
  have hEq : ∀ q ∈ U, G (q,z q) = 0 :=
    prescribedGlobalWeightedEquilibrium d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd hZA (hC.mono fun _ h ↦ h.1)
  have hAlpha (q : ℝ) : |z q 0-d.alpha q| ≤ supplementDyadic (-24) := by
    change |d.alpha q-d.alpha q| ≤ _
    rw [sub_self,abs_zero]
    exact (hPos _).le
  have hCenterNorm : ‖z d.qStar‖ ≤ supplementDyadic 500002 := by
    exact (prescribedWeightedCenterBelowTimeMagnitude hb (d := d) rfl hd d.qStar hqc).le
  have hJA := prescribedAnalyticCenterJacobian d.alpha d.amplitude d.tangent d.qStar d.omegaStar
    hd z hZA (fun q _ ↦ hAlpha q) d.qStar hq
  let J₁ := deriv J d.qStar
  have hJ₁ : HasDerivAt J J₁ d.qStar := hJA.differentiableAt.hasDerivAt
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0:ℝ),x)‖ ≤ 1*‖x‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul]
  have hJ : ‖J d.qStar‖ ≤ supplementDyadic 3000000 := by
    have h := prescribedLeadingWeightFieldDerivativeBounds d.alpha d.amplitude d.tangent d.qStar d.omegaStar
      hd d.qStar hqc (z d.qStar) (hAlpha d.qStar) hCenterNorm
    have hF : HasFDerivAt G (fderiv ℝ G (d.qStar,z d.qStar)) (d.qStar,z d.qStar) :=
      (h.1.differentiableAt (by norm_num)).hasFDerivAt
    have hIn : HasFDerivAt (fun x : E ↦ (d.qStar,x)) I (z d.qStar) :=
      (hasFDerivAt_const (𝕜 := ℝ) d.qStar (z d.qStar)).prodMk (hasFDerivAt_id (z d.qStar))
    have hN₀ : ‖iteratedFDeriv ℝ 1 G (d.qStar,z d.qStar)‖ < supplementDyadic 2100000 := h.2 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hN₀
    have hN : ‖fderiv ℝ G (d.qStar,z d.qStar)‖ ≤ supplementDyadic 3000000 :=
      hN₀.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    change ‖fderiv ℝ (G ∘ (fun x : E ↦ (d.qStar,x))) (z d.qStar)‖ ≤ _
    rw [(hF.comp _ hIn).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [mul_one] using mul_le_mul hN hI (norm_nonneg _) (hPos _).le)
  obtain ⟨c,⟨hdc,hcJ,hcJ',hcP,hca,hconj⟩,hBasis,hV⟩ :=
    prescribedWeightedBranchSpectralData hb hd J₁ hJ₁ hJ hL hIn hM (hC.mono fun _ h ↦ h.2)
  obtain ⟨basis,ell,_,_,hCoord,hAction,_,_,_,_⟩ := hBasis
  let R := fun (q t : ℝ) (x : E) ↦ prescribedWeightedRemainder d t (q,x)
  refine prescribedConfigurationFromWeightedBranch hb hd J₁ c basis ell R hZA hEq hJ₁
    hdc hcJ hcJ' hcP hca hconj hCoord hAction hV ?_
  intro q hq t x ht hSmall hα _ _ hSize
  have h := prescribedExactWeightedExpansion d.alpha d.amplitude d.tangent d.qStar d.omegaStar
    hd q hq t x hα hSize (by rwa [abs_of_pos ht])
  have hIn : HasFDerivAt (fun w : E ↦ (q,w)) I x :=
    (hasFDerivAt_const (𝕜 := ℝ) q x).prodMk (hasFDerivAt_id x)
  refine ⟨h.1 ht.ne',h.2.2.1.le,_,h.2.1.hasFDerivAt.comp x hIn,?_⟩
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [mul_one] using mul_le_mul h.2.2.2.le hI (norm_nonneg _) (hPos _).le)

end ForsytheCG
