module

public import RestartedCG.QuarticExampleLocalWeightedCenterJacobianStatement
public import RestartedCG.QuarticExampleLocalLeadingIdentityFromChart
public import RestartedCG.QuarticExampleWeightConjugacy
public import RestartedCG.QuarticExampleLeadingFieldJet
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section


open Filter Set
open scoped Topology ContDiff

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 1250000 in
theorem prescribedLocalWeightedCenterJacobianFromChart
    (hChart : PrescribedActualChartAtZero) : PrescribedLocalWeightedCenterJacobian := by
  intro α c v qStar omega d hd ha hn hreg
  let b := (d.qStar,restartFourLeadingEquilibrium d d.qStar)
  let cSc := restartFourLeadingEquilibrium d
  let sc := prescribedScalarLeadingField hd
  let wt := prescribedLeadingWeightField d
  let K := fun q ↦ prescribedScalarToWeightChartAtZero d q
  let p : (Fin 7 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hField := prescribedLocalLeadingWeightIdentityFromChart hChart α c v qStar omega hd ha hn hreg
  obtain ⟨C,hCA,_,hC0⟩ := hChart α c v qStar omega hd ha
  have hScA : AnalyticAt ℝ sc b :=
    restartFourLeadingFamilyWithQuadratic_analyticAt hd
      (restartFourCurrentActualBeta_analyticAt hd) (restartFourCurrentActualQTwo_analyticAt hd)
  have hScZero := restartFourLeadingFamilyWithQuadratic_eventually_equilibrium_zero hd
    (restartFourCurrentActualBeta d hd) (restartFourCurrentActualQTwo d hd)
  have hQ := restartFour_eventually_parameter_mem hd
  let f := fun q ↦ (q,cSc q)
  have hf : ContinuousAt f d.qStar :=
    continuousAt_id.prodMk (restartFourLeadingEquilibrium_analyticAt hd).continuousAt
  have hfB : f d.qStar = b := rfl
  have hfC : ContinuousAt (fun q ↦ (f q,(0 : ℝ))) d.qStar := hf.prodMk continuousAt_const
  have hCc : ContinuousAt (fun q : ℝ ↦ C (f q,0)) d.qStar :=
    hCA.continuousAt.comp (x := d.qStar) hfC
  have hSize₀ : ‖C (f d.qStar,0)‖ < prescribedTimeMagnitude := by
    have hAtZero : C (b,0) = K d.qStar (cSc d.qStar) := hC0.self_of_nhds
    rw [hfB,hAtZero]
    change ‖prescribedScalarToWeightChartAtZero d d.qStar (restartFourLeadingEquilibrium d d.qStar)‖ < _
    rw [prescribedScalarToWeightChartAtZero_center]
    exact hn
  have hSize : ∀ᶠ q in 𝓝 d.qStar, ‖C (f q,0)‖ < prescribedTimeMagnitude :=
    hCc.norm.eventually (Iio_mem_nhds hSize₀)
  have hCN : ∀ᶠ x in 𝓝 b, ∀ᶠ y in 𝓝 x, C (y,0) = K y.1 y.2 :=
    eventually_mem_nhds_iff.2 hC0
  have hFN : ∀ᶠ x in 𝓝 b, ∀ᶠ y in 𝓝 x,
      wt (y.1, K y.1 y.2) = fderiv ℝ (K y.1) y.2 (sc y) :=
    eventually_mem_nhds_iff.2 hField
  filter_upwards [hQ,hScZero,hf.eventually hScA.eventually_analyticAt,
    hfC.eventually hCA.eventually_analyticAt, hf.eventually hCN,hf.eventually hFN,hSize] with q hq hsc0 hsA hcA hceq hline hsize
  let z := cSc q
  let gSc := fun w ↦ sc (q,w)
  let gWt := fun w ↦ wt (q,w)
  let u := fun w : Fin 7 → ℝ ↦ (q,w)
  let uC := fun w : Fin 7 → ℝ ↦ ((q,w),(0 : ℝ))
  have hu : AnalyticAt ℝ u z := analyticAt_const.prod analyticAt_id
  have huC : AnalyticAt ℝ uC z := hu.prod analyticAt_const
  have huG : AnalyticAt ℝ gSc z := hsA.comp (f := u) hu
  have hE : (C ∘ uC) =ᶠ[𝓝 z] K q := hu.continuousAt.eventually hceq
  have hK : AnalyticAt ℝ (K q) z := (hcA.comp (f := uC) huC).congr hE
  let D := fderiv ℝ (K q)
  have hDA : AnalyticAt ℝ D z := hK.fderiv
  have hCenter : K q z = prescribedWeightedCenter d q :=
    prescribedScalarToWeightChartAtZero_center d q
  have hwtD : DifferentiableAt ℝ wt (q,K q z) := by
    rw [hCenter]
    apply ((prescribedLeadingWeightFieldDerivativeBounds α c v qStar omega hd q hq
      (prescribedWeightedCenter d q) ?_ ?_).1.differentiableAt (by norm_num))
    · change |α q - α q| ≤ _
      rw [sub_self,abs_zero]
      exact (zpow_pos (by norm_num) _).le
    · have hAtZero : C (f q,0) = K q z := hceq.self_of_nhds
      rw [hAtZero,hCenter] at hsize
      exact hsize.le
  have huAt : AnalyticAt ℝ u (K q z) := analyticAt_const.prod analyticAt_id
  have hwD : DifferentiableAt ℝ gWt (K q z) :=
    hwtD.comp _ huAt.differentiableAt
  have he : (fun w ↦ gWt (K q w)) =ᶠ[𝓝 z] (fun w ↦ D w (gSc w)) :=
    hu.continuousAt.eventually hline
  have hzero : gSc z = 0 := hsc0
  have hvis : (fun w ↦ p (K q w)) =ᶠ[𝓝 z] p := by
    filter_upwards [] with w
    rfl
  have ⟨hJ,hP⟩ := prescribedWeightJacobianConjugacy _ _ (K q) D gSc gWt p p z
    (fderiv ℝ gSc z) (fderiv ℝ gWt (K q z)) (fderiv ℝ D z) hzero
    hK.differentiableAt.hasFDerivAt hDA.differentiableAt.hasFDerivAt
    huG.differentiableAt.hasFDerivAt hwD.hasFDerivAt he hvis
  have hg0 : gWt (K q z) = D z (gSc z) := he.self_of_nhds
  rw [hzero, map_zero] at hg0
  rw [hCenter] at hg0 hJ
  exact ⟨hg0,hJ,hP⟩

end ForsytheCG
