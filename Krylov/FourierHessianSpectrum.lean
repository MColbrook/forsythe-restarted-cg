module
public import Krylov.QuarticBranchCharts

/-! The Fourier eigenvector and its quantitative normalization are obtained from
the algebraic branch and the scalar-to-weight differential. The argument follows
the constructions of Colbrook, Stepaniants and Townsend in
`RestartedCG.CertifiedQuarticExample` and `RestartedCG.PrescribedConfigurationFromRealChart`. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.FourierHessian
open ForsytheCG ProofProject Filter Set
open scoped Topology ContDiff

local notation "d₄" => restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
local notation "Em" => (Fin 7 → ℝ)
local notation "J₄" => (fun q ↦ fderiv ℝ (fun x ↦ prescribedLeadingWeightField d₄ (q,x)) (prescribedWeightedCenter d₄ q))

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem spectralData :
    ∃ (J₁ : Em →L[ℝ] Em) (c : PrescribedAugmentedFourierData PrescribedComplexState),
      HasDerivAt J₄ J₁ (d₄).qStar ∧
      PrescribedAugmentedDataMatches d₄ (prescribedEuclideanComplexification (J₄ (d₄).qStar))
        (prescribedEuclideanComplexification J₁) c ∧ ‖c.v‖ ≤ supplementDyadic 30000 := by
  let hb := restartFourCriticalAlphaBounds_certified
  let d := restartFourBranchSelectedData hb
  have hd : IsRestartFourAlgebraicHopfCertificate d := prescribedBranchCertificate
  have hAlpha := prescribedBranchAlphaInterior
  have hq := hd.2.2.2.2.2.2.1
  have hSize := prescribedWeightedCenterBelowTimeMagnitude hb (d := d) rfl hd d.qStar hq
  have hReg := prescribedScalarToWeightChartRegularity d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd
  have hL := prescribedRealWeightDifferentialAnalyticFromChart prescribedActualChartAtZero
    d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd hAlpha
  have hRows := prescribedAdditiveWeightDifferentialRowsFromChart prescribedActualChartAtZero
    d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd hAlpha
  have hdEq : restartFourDataOf d.alpha d.amplitude d.tangent d.qStar d.omegaStar = d := rfl
  rw [hdEq] at hRows
  let L := prescribedRealWeightDifferential d d.qStar
  let M := prescribedAdditiveWeightDifferential L (d.amplitude d.qStar)
  have hM : HasPrescribedAdditiveWeightRows d d.qStar M := by
    refine ⟨fun x ↦ (hRows x).1,?_,?_⟩
    · intro x j
      have h := (hRows x).2.1 j
      have hIndex : prescribedCoreNormalChartIndex j = j.succ.castAdd 2 := by fin_cases j <;> rfl
      have hVec : (![x 1,x 2,x 3,x 4] : Fin 4 → ℝ) = fun i ↦ x (i.succ.castAdd 2) := by
        funext i
        fin_cases i <;> rfl
      simpa only [hIndex,hVec,mul_comm,M,L] using h
    · intro x i
      have he : prescribedChartExterior i = Fin.natAdd 5 i := by fin_cases i <;> rfl
      simpa only [he,M,L] using (hRows x).2.2 i
  have hAlphaClosed := (hd.2.2.2.2.2.1 d.qStar hq).2.2.2.1
  have hKernel (n : Fin 4 → ℝ) : prescribedKwt d d.qStar (d.alpha d.qStar) n = 0 → n = 0 :=
    prescribedKwt_eq_zero_imp d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd
      d.qStar (d.alpha d.qStar) hq hAlphaClosed n
  obtain ⟨hIn,hMNorm⟩ := prescribedAdditiveWeightChange hb hd d.qStar hq L hM hKernel
  have hLocal := prescribedLocalWeightedCenterJacobianFromChart prescribedActualChartAtZero
    d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd hAlpha hSize hReg
  let E := Fin 7 → ℝ
  let z := prescribedWeightedCenter d
  let J := fun q ↦ fderiv ℝ (fun x ↦ prescribedLeadingWeightField d (q,x)) (z q)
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
    prescribedWeightedBranchSpectralData hb hd J₁ hJ₁ hJ hL hIn hMNorm (hLocal.mono fun _ h ↦ h.2)
  exact ⟨J₁,c,hJ₁,⟨hdc,hcJ,hcJ',hcP,hca,hconj⟩,hV⟩

end KrylovAnalysis.FourierHessian
