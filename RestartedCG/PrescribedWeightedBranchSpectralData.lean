module

public import RestartedCG.PrescribedWeightedBranchSpectralDataStatement
public import RestartedCG.PrescribedEuclideanComplexificationIdentities
public import RestartedCG.PrescribedEuclideanComplexificationNorm
public import RestartedCG.PrescribedComplexificationOperator
public import RestartedCG.PrescribedActualScalarJacobian
public import RestartedCG.PrescribedMassDifferential
public import RestartedCG.QuarticExampleAugmentedDataFromWeightedBranch
public import RestartedCG.QuarticExampleActualWeightedHopfNorm
public import RestartedCG.PrescribedComplexVectorCoordinates
public import RestartedCG.PrescribedStateComplexification

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem prescribedWeightedBranchSpectralData : PrescribedWeightedBranchSpectralData := by
  intro hb d hd E C L M p Jm J Q e J₁ hJ₁ hJm hL hIn hM hCov
  obtain ⟨⟨A,hA⟩,hCoord,hScalar,hInjection⟩ := prescribedEuclideanComplexificationIdentities
  obtain ⟨P,hP,hPn⟩ := prescribedComplexificationOperator
  obtain ⟨hMC,hCM,hMD,hDM⟩ := prescribedMassDifferential_exact
  let H := (ContinuousLinearMap.restrictScalarsL ℂ C C ℝ ℝ).comp P
  have hH (B : E →L[ℝ] E) : H B = (Q B).restrictScalars ℝ := by
    change (P B).restrictScalars ℝ = _
    rw [hP]
  have hMultiply (A₁ A₂ : E →L[ℝ] E) : Q (A₁*A₂) = Q A₁*Q A₂ := by
    calc
      _ = A (A₁*A₂) := (hA _).symm
      _ = A A₁*A A₂ := map_mul _ _ _
      _ = _ := by rw [hA,hA]
  let shift := fun μ : ℝ ↦ d.qStar+μ
  let JL := fun μ ↦ H (Jm (shift μ))
  let LL := fun μ ↦ H (M (shift μ))
  let F := Q (L d.qStar)
  let T := (LinearEquiv.ofBijective F.toLinearMap ⟨hInjection _ hIn,
    LinearMap.surjective_of_injective (f := F.toLinearMap) (hInjection _ hIn)⟩).toContinuousLinearEquiv
  let D := fun μ ↦ prescribedLogMassScale (d.amplitude (shift μ))
  have hShift : HasDerivAt shift 1 0 := (hasDerivAt_id (0:ℝ)).const_add d.qStar
  have hShift₀ : shift 0 = d.qStar := add_zero _
  have hNear : Tendsto shift (𝓝 (0:ℝ)) (𝓝 d.qStar) := by
    have hh : Tendsto shift (𝓝 (0:ℝ)) (𝓝 (shift 0)) := hShift.continuousAt
    rwa [hShift₀] at hh
  have hq := hd.2.2.2.2.2.2.1
  have hAMP (q : ℝ) (hq : q ∈ restartFourQInterval) : d.amplitude q 0 ≠ 0 ∧ d.amplitude q 1 ≠ 0 := by
    have h := (hd.2.2.2.2.2.1 q hq).2.2.2.2.2.2.2.2.2.2
    exact ⟨(lt_trans (by positivity) h.1).ne',(lt_trans (by norm_num) h.2.1).ne'⟩
  have hQne : ∀ᶠ μ in 𝓝 (0:ℝ),
      d.amplitude (shift μ) 0 ≠ 0 ∧ d.amplitude (shift μ) 1 ≠ 0 := by
    have hq₀ : ∀ᶠ q in 𝓝 d.qStar, q ∈ restartFourQInterval := restartFour_eventually_parameter_mem hd
    exact hNear.eventually (hq₀.mono hAMP)
  have hMap (μ : ℝ) (h₀ : d.amplitude (shift μ) 0 ≠ 0)
      (h₁ : d.amplitude (shift μ) 1 ≠ 0) (x : C) :
      LL μ (D μ x) = Q (L (shift μ)) x := by
    let c := d.amplitude (shift μ)
    have hh : Q (M (shift μ))*Q (prescribedMassDifferential c) = Q (L (shift μ)) := by
      rw [← hMultiply]
      have he : M (shift μ)*prescribedMassDifferential c = L (shift μ) := by
        change (L (shift μ)*prescribedMassDifferential (fun j ↦ (c j)⁻¹))*prescribedMassDifferential c = _
        rw [mul_assoc,hMD c h₀ h₁,mul_one]
      rw [he]
    have hh' := DFunLike.congr_fun hh x
    change Q (M (shift μ)) (Q (prescribedMassDifferential c) x) = _ at hh'
    rw [hCM] at hh'
    change (H (M (shift μ))) (D μ x) = _
    rw [hH]
    exact hh'
  have hLocalEquiv (μ : ℝ) (x : C) : LL μ x = Q (M (shift μ)) x := by
    change (H (M (shift μ))) x = _
    rw [hH]
    rfl
  have hLocalJ (μ : ℝ) (x : C) : JL μ x = Q (Jm (shift μ)) x := by
    change (H (Jm (shift μ))) x = _
    rw [hH]
    rfl
  have hLA : DifferentiableAt ℝ LL 0 := by
    have h1 := (hd.2.2.2.1 d.qStar hq)
    have h2 := hDM d.amplitude d.qStar h1 (hAMP _ hq).1 (hAMP _ hq).2
    have hM' : AnalyticAt ℝ M d.qStar := hL.mul h2
    have hShiftA : AnalyticAt ℝ shift 0 := analyticAt_const.add analyticAt_id
    have hMq : DifferentiableAt ℝ (M ∘ shift) 0 := (hM'.comp_of_eq hShiftA hShift₀).differentiableAt
    exact H.differentiableAt.comp 0 hMq
  have hPr : p.comp (L d.qStar) = p := hCov.self_of_nhds.2
  have hMPr : p.comp (M d.qStar) = p := by
    ext x
    have hh (y : E) : L d.qStar y 0 = y 0 := DFunLike.congr_fun hPr y
    change L d.qStar (prescribedMassDifferential (fun j ↦ (d.amplitude d.qStar j)⁻¹) x) 0 = x 0
    rw [hh,hMC]
    simp
  have hLL : ∀ x : C, (LL 0 x).ofLp 0 = x.ofLp 0 := by
    intro x
    rw [hLocalEquiv,hShift₀]
    exact hCoord _ hMPr x
  have hT (x : C) : T x = LL 0 (D 0 x) := by
    change Q (L d.qStar) x = _
    rw [hMap 0 (by simpa only [hShift₀] using (hAMP _ hq).1)
      (by simpa only [hShift₀] using (hAMP _ hq).2) x,hShift₀]
  have hTL (x : C) : (T x).ofLp 0 = x.ofLp 0 := hCoord _ hPr x
  have hLin : ∀ᶠ μ in 𝓝 (0:ℝ), ∀ (c : ℂ) (x : C), LL μ (c • x) = c • LL μ x :=
    Filter.Eventually.of_forall (fun μ c x ↦ by simp only [hLocalEquiv,map_smul])
  have hCJ : ∀ᶠ μ in 𝓝 (0:ℝ), ∀ x : C,
      JL μ (LL μ (D μ x)) = LL μ (D μ (prescribedScalarJacobian d (shift μ) x)) := by
    filter_upwards [hQne,hNear.eventually hCov,hNear.eventually (prescribedActualScalarJacobian d hd)]
      with μ hμ hRaw hS x
    rw [hMap μ hμ.1 hμ.2,hMap μ hμ.1 hμ.2,hLocalJ,← hScalar]
    have hh := congrArg Q (hRaw.1.trans (by rw [hS.fderiv]))
    rw [hMultiply,hMultiply] at hh
    exact DFunLike.congr_fun hh x
  have hJL₀ : JL 0 = J.restrictScalars ℝ := by
    change H (Jm (shift 0)) = _
    rw [hShift₀,hH]
  have hJL' : HasDerivAt JL ((Q J₁).restrictScalars ℝ) 0 := by
    have hSl := hJ₁.scomp_of_eq 0 hShift hShift₀.symm
    rw [← hH]
    simpa only [one_smul,Function.comp_def] using H.hasFDerivAt.comp_hasDerivAt 0 hSl
  have hReal (x : C) (i : Fin 7) : star ((J x).ofLp i) =
      (J (WithLp.toLp 2 (fun j : Fin 7 ↦ star (x.ofLp j)))).ofLp i := by
    let C₀ := prescribedComplexVectorCoordinates 7
    have hh : C₀.conj x = WithLp.toLp 2 (fun j : Fin 7 ↦ star (x.ofLp j)) := by
      apply WithLp.ofLp_injective
      funext j
      rw [C₀.conj_apply]
    have hh' := congrArg (fun v : C ↦ v.ofLp i) ((prescribedStateComplexification C₀ (Jm d.qStar)).2.2 x)
    simpa only [J,Q,C₀.conj_apply,hh] using hh'
  have hJNorm : ‖J‖ ≤ supplementDyadic 3000010 := by
    calc
      _ ≤ 3*‖Jm d.qStar‖ := by simpa only [hP] using P.le_of_opNorm_le hPn (Jm d.qStar)
      _ ≤ supplementDyadic 2*supplementDyadic 3000000 := mul_le_mul
        (by norm_num [supplementDyadic]) hJm (norm_nonneg _) (by norm_num [supplementDyadic])
      _ ≤ _ := by
        unfold supplementDyadic
        rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨c,hMatch,hBasis⟩ := prescribedAugmentedDataFromWeightedBranchWithBasis d hd T LL JL J (Q J₁)
    hLA hLL hT hLin hCJ hJL₀ hJL' hReal hJNorm
  refine ⟨c,hMatch,hBasis,?_⟩
  obtain ⟨b,ell,hv,_,_,_,hEigen,_,_,_⟩ := hBasis
  have hJTb (x : C) : J (T x) = T (prescribedScalarJacobian d d.qStar x) := by
    have hh := hCJ.self_of_nhds x
    rw [← hT,← hT,hLocalJ,hShift₀] at hh
    exact hh
  have hMnorm : ‖Q (M d.qStar)‖ ≤ (2:ℝ)^5000 :=
    prescribedEuclideanComplexificationNorm _ _ (by positivity) hM
  have hV0 : c.v.ofLp 0 = 1 := by rw [← hMatch.2.2.2.2.1]; exact c.a_v
  have hEV : J c.v = ((d.omegaStar : ℂ)*Complex.I) • c.v := by
    have hEigen₂ := hEigen 2
    rw [hMatch.2.1,hMatch.1,← hv] at hEigen₂
    have hValue : fourierSpectrumValue d.omegaStar 2 = (d.omegaStar : ℂ)*Complex.I := by
      apply Complex.ext <;> simp [fourierSpectrumValue,fourierSpectrumReal,fourierSpectrumImaginary,Complex.mul_re,Complex.mul_im]
    simpa only [hValue] using hEigen₂
  have hBound := prescribedActualWeightedHopfNorm hb hd T (Q (M d.qStar)) J c.v hTL
    (fun x ↦ by rw [hT,hLocalEquiv,hShift₀]; simp only [D,hShift₀]; rfl) hJTb hMnorm hV0 hEV
  change ‖c.v‖ ≤ (2:ℝ)^(30000:ℤ)
  rw [show (30000:ℤ) = ((30000:ℕ):ℤ) from rfl,zpow_natCast]
  exact hBound.le

end ForsytheCG
