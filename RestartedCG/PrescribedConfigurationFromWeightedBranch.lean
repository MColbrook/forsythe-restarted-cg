module

public import RestartedCG.PrescribedConfigurationFromWeightedBranchStatement
public import RestartedCG.PrescribedPeriodicSourceFromJet
public import RestartedCG.PrescribedCanonicalShadowInWeightChart
public import RestartedCG.CertifiedCanonicalProfiledRestartFourConfigurationFromOrbits
public import RestartedCG.PrescribedConfigurationProfileSelection
public import RestartedCG.PrescribedPhysicalCoordinateTransfer
public import RestartedCG.PrescribedAnalyticCenterJacobian
public import RestartedCG.PrescribedEquilibriumDataFromBranch
public import RestartedCG.PrescribedNewtonParameterInterval
public import RestartedCG.PrescribedComplexificationOperator
public import RestartedCG.PrescribedEuclideanJacobianTransfer
public import RestartedCG.PrescribedMaxProjectors
public import RestartedCG.QuarticExampleRealZeroModeInverse
public import RestartedCG.QuarticExampleScaledNormalCenterNorm
public import RestartedCG.PrescribedVectorFourier
public import RestartedCG.PrescribedComplexVectorCoordinates
public import RestartedCG.PrescribedStateComplexification
public import RestartedCG.LiteralRayFromJointDerivative
public import RestartedCG.PrescribedChebyshevSeed
public import RestartedCG.PrescribedParametricDiagonal
public import RestartedCG.SupplementDyadic
public import ProofProject.SquaredWeightCounterexampleRealization

@[expose] public section


open ProofProject Set Filter MeasureTheory
open scoped Topology ContDiff

namespace ForsytheCG

set_option maxHeartbeats 4200000 in
theorem prescribedConfigurationFromWeightedBranch : PrescribedConfigurationFromWeightedBranch := by
  intro hb d hd E C z V Jm Jc J₁ a basis ell R
    hAnalytic hEq hJ₁ hData hJ hJ' hP hA hS hCoord hAction hV hR
  let Z := EuclideanSpace ℝ (Fin 7)
  let e := prescribedStateEquiv
  let C₀ := prescribedComplexVectorCoordinates 7
  let a₀ := (EuclideanSpace.proj 0 : C →L[ℂ] ℂ).restrictScalars ℝ
  let FW := prescribedVectorFourier 7
  let Ge := fun q x ↦ prescribedEuclideanWeightField d (q,x)
  let Gm := prescribedLeadingWeightField d
  let ze := e ∘ z
  let U := interior restartFourQInterval
  let r := supplementDyadic (-350000000)
  let ρ := supplementDyadic (-359999999)
  let w := supplementDyadic 30002
  let D := supplementDyadic 3000010
  let D₁ := supplementDyadic 2100000
  let rState := supplementDyadic (-499969998)
  have hPos (n : ℤ) : 0 < supplementDyadic n := zpow_pos (by norm_num) _
  have hqN := prescribedNewtonParameterInterval d hd
  have hqc : d.qStar ∈ U := hqN
    ⟨by linarith only [(hPos (-350000000)).le],by linarith only [(hPos (-350000000)).le]⟩
  have hC (v : C) : a.conjugate v = C₀.conj v := by
    apply WithLp.ofLp_injective
    funext i
    rw [hS,C₀.conj_apply]
  have ha (v : C) : a.a v = a₀ v := hA v
  have ha₀ (v : C) : a₀ v = v.ofLp 0 := rfl
  have hα (p : ℝ) (hp : p ∈ restartFourQInterval) : |d.alpha p| ≤ 1 := by
    have h := (hd.2.2.2.2.2.1 p hp).2.2.2.1
    unfold restartFourAlphaInterval at h
    exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hNorm (p : ℝ) (hp : p ∈ restartFourQInterval) :
      ‖V p‖+|d.amplitude p 0|+|d.amplitude p 1| < supplementDyadic 500001 := by
    have hh := prescribedScaledNormalCenterNorm hb (d := d) rfl hd p hp
    change _ < (2 : ℝ) ^ (500001 : ℤ)
    rw [show (500001 : ℤ) = ((500001 : ℕ) : ℤ) from rfl,zpow_natCast]
    exact hh
  have hTube (p : ℝ) (hp : p ∈ restartFourQInterval) :=
    prescribedCenterTube (d.alpha p) (V p) (d.amplitude p) (hα p hp) (hNorm p hp)
  have hGeom (p : ℝ) (hp : p ∈ restartFourQInterval) (x : E)
      (hx : ‖x-z p‖ ≤ supplementDyadic (-100)) := (hTube p hp).1 x hx
  have hAt (p : ℝ) (hp : p ∈ restartFourQInterval) (x : E)
      (hx : ‖x-z p‖ ≤ supplementDyadic (-100)) :
      ContDiffAt ℝ 3 Gm (p,x) ∧ ∀ k ≤ 3, ‖iteratedFDeriv ℝ k Gm (p,x)‖ ≤ D₁ := by
    have h := hGeom p hp x hx
    obtain ⟨hD,hB⟩ := prescribedLeadingWeightFieldDerivativeBounds d.alpha d.amplitude d.tangent
      d.qStar d.omegaStar hd p hp x h.1 h.2.2.2
    exact ⟨hD,fun k hk ↦ (hB k hk).le⟩
  have hEAt (p : ℝ) (hp : p ∈ restartFourQInterval) (x : Z)
      (hx : ‖e.symm x-z p‖ ≤ supplementDyadic (-100)) :
      ContDiffAt ℝ 3 (prescribedEuclideanWeightField d) (p,x) ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (prescribedEuclideanWeightField d) (p,x)‖ ≤ D := by
    have h := hGeom p hp (e.symm x) hx
    obtain ⟨hD,hB⟩ := prescribedEuclideanField.2.2 d.alpha d.amplitude d.tangent
      d.qStar d.omegaStar hd p hp x h.1 h.2.2.2
    exact ⟨hD,fun k hk ↦ (hB k hk).le.trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩
  have hNonneg (p : ℝ) : ‖z p-z p‖ ≤ supplementDyadic (-100) := by
    rw [sub_self,norm_zero]
    exact (hPos _).le
  have hEInv (v : Z) : ‖e.symm v‖ ≤ ‖v‖ := by
    change ‖e.symm.toContinuousLinearMap v‖ ≤ ‖v‖
    simpa only [one_mul] using e.symm.toContinuousLinearMap.le_of_opNorm_le prescribedEuclideanField.2.1 v
  have hEGeom (p : ℝ) (v : Z) (hv : ‖v‖ ≤ supplementDyadic (-100)) :
      ‖e.symm (ze p+v)-z p‖ ≤ supplementDyadic (-100) := by
    change ‖e.symm (e (z p)+v)-z p‖ ≤ _
    rw [map_add,e.symm_apply_apply,add_comm,add_sub_cancel_right]
    exact (hEInv v).trans hv
  have hEcenter (p : ℝ) : ‖e.symm (ze p)-z p‖ ≤ supplementDyadic (-100) := by
    simpa only [add_zero] using hEGeom p 0 (by rw [norm_zero]; exact (hPos _).le)
  have hStateDiff (p : ℝ) (hp : p ∈ U) : DifferentiableAt ℝ (fun x ↦ Gm (p,x)) (z p) := by
    have h := (hAt p (interior_subset hp) (z p) (hNonneg p)).1.differentiableAt (by norm_num)
    have hIn : HasFDerivAt (fun x : E ↦ (p,x)) (ContinuousLinearMap.inr ℝ ℝ E) (z p) :=
      (hasFDerivAt_const (𝕜 := ℝ) p (z p)).prodMk (hasFDerivAt_id (z p))
    exact h.comp _ hIn.differentiableAt
  obtain ⟨Qe,hQe⟩ := prescribedEuclideanJacobianTransfer
  obtain ⟨Qc,hQc,hQcNorm⟩ := prescribedComplexificationOperator
  let Je := fun μ ↦ fderiv ℝ (prescribedTranslatedField Ge ze d.qStar μ) 0
  have hJe (μ : ℝ) (hp : d.qStar+μ ∈ U) : Je μ = Qe (Jm (d.qStar+μ)) :=
    hQe.2 d z d.qStar μ (hStateDiff _ hp)
  have hJe₀ : Je 0 = Qe (Jm d.qStar) := by simpa only [add_zero] using hJe 0 (by rwa [add_zero])
  have hCor (v : Z) : a.J (C₀.ofReal v) = C₀.ofReal (Je 0 v) := by
    rw [hJ,hJe₀,hQe.1]
    exact ((prescribedStateComplexification C₀ (Jm d.qStar)).2.1 v).symm
  have hCor' (v : Z) : C₀.ofReal (Qe J₁ v) = a.Jprime (C₀.ofReal v) := by
    rw [hJ',hQe.1]
    exact (prescribedStateComplexification C₀ J₁).2.1 v
  have hJ'Conj (v : C) : a.conjugate (a.Jprime v) = a.Jprime (a.conjugate v) := by
    simpa only [hC,hJ'] using (prescribedStateComplexification C₀ J₁).2.2 v
  obtain ⟨B₀,hB₀,hBinv,_,_,_⟩ := prescribedRealZeroModeInverse a C₀ (Je 0) hC hCor
  let Jeq := fun p ↦ (fderiv ℝ (prescribedEuclideanWeightField d) (p,ze p)).comp
    (ContinuousLinearMap.inr ℝ ℝ Z)
  have hJeq : Jeq d.qStar = Je 0 := by
    symm
    have h := (hEAt d.qStar (interior_subset hqc) (ze d.qStar) (hEcenter _)).1
    have hF : HasFDerivAt (fun p : ℝ × Z ↦ Ge p.1 p.2)
        (fderiv ℝ (prescribedEuclideanWeightField d) (d.qStar,ze d.qStar))
        (d.qStar+0,ze (d.qStar+0)+0) := by
      simpa only [add_zero] using (h.differentiableAt (by norm_num)).hasFDerivAt
    have hh := literalRayFromJointDerivative Z Ge ze d.qStar 0 0 _
      hF
    simpa only [Ge,Je,Jeq,add_zero] using hh
  have hZE (p : ℝ) (hp : p ∈ U) : AnalyticAt ℝ ze p := (e.toContinuousLinearMap.analyticAt _).comp (hAnalytic p hp)
  obtain ⟨z₁,z₂,K₁,hZ⟩ := prescribedEquilibriumDataFromBranch Z (prescribedEuclideanWeightField d) ze
    d.qStar U B₀ isOpen_interior hqN hB₀ (by
      change ∀ x, B₀ (Jeq d.qStar x) = x
      rw [hJeq]
      exact hBinv)
    (fun p hp ↦ by
      have h := hEAt p (interior_subset hp) (ze p) (hEcenter p)
      have hEq₀ : prescribedEuclideanWeightField d (p,ze p) = 0 := by
        change e (Gm (p,e.symm (e (z p)))) = 0
        rw [e.symm_apply_apply,show Gm (p,z p) = 0 from hEq p hp,map_zero]
      exact ⟨hEq₀,h.1.of_le (by norm_num),hZE p hp,h.2 1 (by norm_num),h.2 2 (by norm_num)⟩)
  have hQcStar : d.qStar ∈ Icc (d.qStar-r) (d.qStar+r) :=
    ⟨by linarith only [(hPos (-350000000)).le],by linarith only [(hPos (-350000000)).le]⟩
  let z₁m := fun p ↦ e.symm (z₁ p)
  have hZm (p : ℝ) (hp : p ∈ Icc (d.qStar-r) (d.qStar+r)) :
      HasDerivAt z (z₁m p) p ∧ ‖z₁m p‖ ≤ supplementDyadic 21200000 := by
    have hh := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p (hZ p hp).1
    exact ⟨by simpa only [ze,Function.comp_def,ContinuousLinearEquiv.coe_coe,e.symm_apply_apply] using hh,
      (hEInv _).trans (hZ p hp).2.2.2.1.le⟩
  have hJmLocal : ‖J₁‖ ≤ D₁*(1+supplementDyadic 21200000) := by
    obtain ⟨A,A₁,_,hA₁,hQuant⟩ := jointStateDerivativeJets E Gm
    have hQ := hAt d.qStar (interior_subset hqc) (z d.qStar) (hNonneg d.qStar)
    have h := hQuant (d.qStar,z d.qStar) D₁ (hPos _).le hQ.1 (fun k _ hk ↦ hQ.2 k hk)
    have hAder : HasDerivAt (fun p ↦ A (p,z p)) (A₁ (d.qStar,z d.qStar) (1,z₁m d.qStar)) d.qStar :=
      h.1.comp_hasDerivAt _ ((hasDerivAt_id _).prodMk (hZm _ hQcStar).1)
    have hLocal : (fun p ↦ A (p,z p)) =ᶠ[𝓝 d.qStar] Jm := by
      filter_upwards [isOpen_interior.mem_nhds hqc] with p hp
      rw [hA₁]
      have hF := ((hAt p (interior_subset hp) (z p) (hNonneg p)).1.differentiableAt (by norm_num)).hasFDerivAt
      have hIn : HasFDerivAt (fun x : E ↦ (p,x)) (ContinuousLinearMap.inr ℝ ℝ E) (z p) :=
        (hasFDerivAt_const (𝕜 := ℝ) p (z p)).prodMk (hasFDerivAt_id (z p))
      exact (hF.comp _ hIn).fderiv.symm
    have hE := hJ₁.unique (hAder.congr_of_eventuallyEq hLocal.symm)
    rw [hE]
    refine ((A₁ (d.qStar,z d.qStar)).le_opNorm _).trans
      (mul_le_mul h.2.2.2.1 ?_ (norm_nonneg _) (hPos _).le)
    change ‖((1 : ℝ),z₁m d.qStar)‖ ≤ _
    rw [Prod.norm_def,norm_one]
    exact max_le (le_add_of_nonneg_right (hPos _).le)
      ((hZm _ hQcStar).2.trans (le_add_of_nonneg_left zero_le_one))
  have hJ'Bound : ‖a.Jprime‖ ≤ D*(1+supplementDyadic 21200000) := by
    rw [hJ',← hQc]
    calc
      _ ≤ 3*‖J₁‖ := Qc.le_of_opNorm_le hQcNorm _
      _ ≤ (3*D₁)*(1+supplementDyadic 21200000) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hJmLocal (by norm_num)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (add_nonneg zero_le_one (hPos _).le)
        have hThree : (3 : ℝ) ≤ supplementDyadic 2 := by norm_num [supplementDyadic]
        apply (mul_le_mul_of_nonneg_right hThree (hPos _).le).trans
        change supplementDyadic 2*supplementDyadic 2100000 ≤ supplementDyadic 3000010
        unfold supplementDyadic
        rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hJe₁ : HasDerivAt Je (Qe J₁) 0 := by
    have hs : HasDerivAt (fun μ : ℝ ↦ d.qStar+μ) 1 0 := (hasDerivAt_id (0:ℝ)).const_add d.qStar
    have hMove := hJ₁.scomp_of_eq 0 hs (by rw [add_zero])
    have hShift : HasDerivAt (fun μ : ℝ ↦ Jm (d.qStar+μ)) J₁ 0 := by
      simpa only [Function.comp_def,one_smul,id_eq] using hMove
    have h := Qe.hasFDerivAt.comp_hasDerivAt 0 hShift
    apply h.congr_of_eventuallyEq
    have h0 : (fun μ : ℝ ↦ d.qStar+μ) 0 ∈ U := by
      change d.qStar+0 ∈ U
      rwa [add_zero]
    have hShift : ContinuousAt (fun μ : ℝ ↦ d.qStar+μ) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hN : (fun μ : ℝ ↦ d.qStar+μ) ⁻¹' U ∈ 𝓝 0 :=
      hShift.preimage_mem_nhds (isOpen_interior.mem_nhds h0)
    exact Filter.eventually_of_mem hN (fun μ hμ ↦ hJe μ hμ)
  have hRsmall : r*w ≤ supplementDyadic (-100) := (hTube d.qStar (interior_subset hqc)).2.1
  have hSmall : rState ≤ supplementDyadic (-100) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hGeoQ (μ : ℝ) (hμ : |μ| ≤ r) : d.qStar+μ ∈ Icc (d.qStar-r) (d.qStar+r) := by
    rcases abs_le.mp hμ with ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hSource := prescribedPeriodicSourceFromJetWithProfiles C₀ FW a a₀ Ge ze z₁ z₂ Je (Qe J₁)
    hC ha ha₀ hJ'Conj (fun v ↦ (hCor v).symm) hCor'
    (fun μ ↦ by rw [hData]) hJe₁ hV hJ'Bound
  have hSource' := hSource (fun μ hμ ↦ by
    have hq := hGeoQ μ hμ
    have hp := hqN hq
    have hG : Ge (a.d.qStar+μ) (ze (a.d.qStar+μ)) = 0 := by
      rw [hData]
      change e (Gm (d.qStar+μ,e.symm (e (z (d.qStar+μ))))) = 0
      rw [e.symm_apply_apply,show Gm (d.qStar+μ,z (d.qStar+μ)) = 0 from hEq _ hp,map_zero]
    refine ⟨hG,?_⟩
    rw [hData]
    exact ⟨(hZ _ hq).1,(hZ _ hq).2.2.2.1.le,(hZ _ hq).2.1,(hZ _ hq).2.2.2.2.1.le⟩)
    (fun μ hμ v hv ↦ by
      have hp := hqN (hGeoQ μ hμ)
      rw [hData]
      have h := hEAt _ (interior_subset hp) _ (hEGeom _ v (hv.trans hRsmall))
      exact ⟨h.1,fun k _ hk ↦ h.2 k hk⟩)
  obtain ⟨profiles,u,hSourceOrbit,hProfiles⟩ := hSource'
  unfold PrescribedPeriodicSourceOrbit at hSourceOrbit
  rw [hData] at hSourceOrbit
  obtain ⟨hu,hZero,hUnique,hq,hΩ,hTlo,hThi,hδ,hcγ,hPer,hOrbit,hFirst,hCos⟩ := hSourceOrbit
  have hExact := prescribedConfigurationProfileSelectionFromJet d C₀ FW a a₀ profiles J₁
    hData hC ha hJ hJ₁ hJ' hP hProfiles
  let q := d.qStar+u.2.1
  let Ω := d.omegaStar+u.2.2
  let T := 2*Real.pi/Ω
  let Γ := fun θ ↦ ze q + prescribedAmplitude • (profiles.mode θ+profiles.perturbation u.1 θ)
  let γₑ := fun t : ℝ ↦ Γ ((Ω*t : ℝ) : PrescribedPeriodCircle)
  let γ := fun t ↦ e.symm (γₑ t)
  have hρ : prescribedHopfRadius = ρ := supplementHopfContractionScalars.1
  have hMu : |u.2.1| ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans (hu.trans_eq hρ))
  have hNu : |u.2.2| ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans (hu.trans_eq hρ))
  have hInterval : Icc (d.qStar-ρ) (d.qStar+ρ) ⊆ Icc (d.qStar-r) (d.qStar+r) := by
    have hr : ρ ≤ r := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact Icc_subset_Icc (by linarith only [hr]) (by linarith only [hr])
  obtain ⟨hFreq,hγPer,hγODE,hγNear,hγCos,hγVar⟩ :=
    prescribedPhysicalCoordinateTransfer d γₑ z z₁m u.2.1 u.2.2 Ω T
      hMu hNu rfl hΩ rfl hThi hPer hOrbit
      (fun t ↦ hδ ((Ω*t : ℝ) : PrescribedPeriodCircle)) hCos
      (fun p hp ↦ hZm p (hInterval hp))
      (fun p hp v hv ↦ by
        have h := hAt p (interior_subset (hqN (hInterval hp))) (z p+v)
          (by rw [add_comm,add_sub_cancel_right]; exact hv.trans hSmall)
        exact ⟨h.1,fun k _ hk ↦ h.2 k hk⟩)
  have hJNorm : ‖Jm d.qStar‖ ≤ supplementDyadic 3000000 := by
    have h := (hAt d.qStar (interior_subset hqc) (z d.qStar) (hNonneg d.qStar))
    have hF : HasFDerivAt Gm (fderiv ℝ Gm (d.qStar,z d.qStar)) (d.qStar,z d.qStar) :=
      (h.1.differentiableAt (by norm_num)).hasFDerivAt
    let I := ContinuousLinearMap.inr ℝ ℝ E
    have hI : ‖I‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖((0 : ℝ),x)‖ ≤ 1*‖x‖
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul]
    have hx : HasFDerivAt (fun x : E ↦ (d.qStar,x)) I (z d.qStar) :=
      (hasFDerivAt_const (𝕜 := ℝ) d.qStar (z d.qStar)).prodMk (hasFDerivAt_id (z d.qStar))
    have hN : ‖iteratedFDeriv ℝ 1 Gm (d.qStar,z d.qStar)‖ ≤ D₁ := h.2 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hN
    have hD : ‖fderiv ℝ Gm (d.qStar,z d.qStar)‖ ≤ supplementDyadic 3000000 :=
      hN.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have hDstate : HasFDerivAt (fun x : E ↦ Gm (d.qStar,x))
        ((fderiv ℝ Gm (d.qStar,z d.qStar)).comp I) (z d.qStar) := hF.comp _ hx
    change ‖fderiv ℝ (fun x ↦ Gm (d.qStar,x)) (z d.qStar)‖ ≤ _
    rw [hDstate.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [mul_one] using mul_le_mul hD hI (norm_nonneg _) (hPos _).le)
  have hPLR (i : Fin 7) : Jc*prescribedPolynomialProjector d.omegaStar Jc i =
      fourierSpectrumValue d.omegaStar i • prescribedPolynomialProjector d.omegaStar Jc i ∧
      prescribedPolynomialProjector d.omegaStar Jc i*Jc =
      fourierSpectrumValue d.omegaStar i • prescribedPolynomialProjector d.omegaStar Jc i := by
    rw [← hP,← hJ,← hData]
    exact ⟨a.J_projector i,a.projector_J i⟩
  let Q := prescribedPolynomialProjector d.omegaStar (complexifyMaxMatrix 7 (Jm d.qStar))
  obtain ⟨hSum,hProj,hSplit,hRank,hQN⟩ := prescribedMaxProjectors d hd (Jm d.qStar) Jc basis ell rfl
    hJNorm hCoord (by rw [← hP]; exact hAction) (by rw [← hP]; exact a.projector_sum) hPLR
  have hShadow := prescribedCanonicalShadowInWeightChart d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd
    q T (V q) γ (Jm d.qStar) Q (R q) hq (hα q hq) (hNorm q hq) hTlo hThi hFreq
    hSum hProj hSplit hRank hQN hγPer hγODE hγNear hγVar hγCos (fun t x ht hSmallT hx ↦ by
      have hGeo := hGeom q hq x hx
      exact hR q hq t x ht hSmallT hGeo.1 hGeo.2.1 hGeo.2.2.1 hGeo.2.2.2)
  exact certifiedCanonicalProfiledRestartFourConfigurationFromOrbits d (PrescribedConfigurationProfileSelection d)
    C₀ a₀ ha₀ profiles u hExact hu hZero hUnique hq hΩ hTlo hThi hγPer hγODE hFirst hShadow

end ForsytheCG
