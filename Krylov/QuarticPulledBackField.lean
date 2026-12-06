module
public import Krylov.QuarticBranchCharts
public import Krylov.QuarticBranchChartsContract

@[expose] public section
noncomputable section

namespace KrylovAnalysis.QuarticBranch
open ForsytheCG ProofProject Filter Set
open scoped Topology

local notation "E" => (Fin 7 → ℝ)
local notation "d₄" => restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified

/-- The weight field expressed in the explicit limiting scalar chart. -/
def pulledBackWeightField (q : ℝ) (z : E) : E :=
  Ring.inverse (fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ q) z)
    (prescribedLeadingWeightField d₄ (q,prescribedScalarToWeightChartAtZero d₄ q z))

theorem chartDifferentialAnalytic {q : ℝ} (hq : q ∈ restartFourQInterval)
    {z : E} (ha : z 0 ∈ restartFourAlphaInterval) :
    AnalyticAt ℝ (fun x : ℝ × E ↦ fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ x.1) x.2) (q,z) := by
  let C := Function.uncurry (prescribedScalarToWeightChartAtZero d₄)
  have hC : AnalyticAt ℝ C (q,z) := chartJointAnalytic hq ha
  let P : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (.inr ℝ ℝ E)
  refine ((P.analyticAt _).comp hC.fderiv).congr ?_
  filter_upwards [hC.eventually_analyticAt] with x hx
  let i := fun w : E ↦ (x.1,w)
  have hi : HasFDerivAt i (.inr ℝ ℝ E) x.2 := hasFDerivAt_prodMk_right ..
  exact (hx.differentiableAt.hasFDerivAt.comp _ hi).fderiv.symm

/-- Real analyticity of the field in the parameter and all state variables on the
weight strip inside the certified interval for the scalar coordinate. -/
theorem pulledBackFieldAnalytic {q : ℝ} (hq : q ∈ restartFourQInterval)
    {z : E} (ha : z 0 ∈ restartFourAlphaInterval)
    (hw : |z 0 - (d₄).alpha q| ≤ supplementDyadic (-24)) :
    AnalyticAt ℝ (Function.uncurry pulledBackWeightField) (q,z) := by
  let L := fun x : ℝ × E ↦ fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ x.1) x.2
  let C := Function.uncurry (prescribedScalarToWeightChartAtZero d₄)
  have hL : AnalyticAt ℝ L (q,z) := chartDifferentialAnalytic hq ha
  have hU : IsUnit (L (q,z)) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    (chartDifferentialBijective hq ha)
  have hi : AnalyticAt ℝ (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (L (q,z)) :=
    analyticAt_inverse (𝕜 := ℝ) hU.unit
  have hI : AnalyticAt ℝ (Ring.inverse ∘ L) (q,z) := hi.comp hL
  have hC : AnalyticAt ℝ C (q,z) := chartJointAnalytic hq ha
  have hW := prescribedAnalyticWeightField (d₄).alpha (d₄).amplitude (d₄).tangent
    (d₄).qStar (d₄).omegaStar prescribedBranchCertificate q hq (C (q,z)) hw
  have hWC := hW.comp (f := fun x : ℝ × E ↦ (x.1,C x)) (analyticAt_fst.prod hC)
  exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).analyticAt_bilinear _ |>.comp (hI.prod hWC)

theorem pulledBackFieldIdentity {q : ℝ} (hq : q ∈ restartFourQInterval)
    {z : E} (ha : z 0 ∈ restartFourAlphaInterval) :
    prescribedLeadingWeightField d₄ (q,prescribedScalarToWeightChartAtZero d₄ q z) =
      fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ q) z (pulledBackWeightField q z) := by
  let L := fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ q) z
  let w := prescribedLeadingWeightField d₄ (q,prescribedScalarToWeightChartAtZero d₄ q z)
  have hU : IsUnit L := ContinuousLinearMap.isUnit_iff_bijective.mpr
    (chartDifferentialBijective hq ha)
  exact (congrArg (fun A : E →L[ℝ] E ↦ A w) (Ring.mul_inverse_cancel L hU)).symm

theorem eqPulledBackOfIdentity {q : ℝ} (hq : q ∈ restartFourQInterval) (S : E → E)
    (h : ∀ᶠ z in 𝓝 (restartFourLeadingEquilibrium d₄ q),
      prescribedLeadingWeightField d₄ (q,prescribedScalarToWeightChartAtZero d₄ q z) =
        fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ q) z (S z)) :
    S =ᶠ[𝓝 (restartFourLeadingEquilibrium d₄ q)] pulledBackWeightField q := by
  have ha := restartFourCriticalAlpha_mem_interior restartFourCriticalAlphaBounds_certified hq
  have hai : ∀ᶠ z in 𝓝 (restartFourLeadingEquilibrium d₄ q), z 0 ∈ restartFourAlphaInterval :=
    (continuous_apply 0).continuousAt.tendsto.eventually
      (mem_of_superset (Ioo_mem_nhds ha.1 ha.2) Ioo_subset_Icc_self)
  filter_upwards [h,hai] with z hz hza
  apply (chartDifferentialBijective hq hza).1
  exact hz.symm.trans (pulledBackFieldIdentity hq hza)

/-- At the critical parameter the joint germ of the explicitly pulled-back
field is the scalar field obtained from the polynomial factor recursion. -/
theorem pulledBackFieldCriticalGerm :
    Function.uncurry pulledBackWeightField =ᶠ[𝓝 ((d₄).qStar,restartFourLeadingEquilibrium d₄ (d₄).qStar)]
      prescribedScalarLeadingField prescribedBranchCertificate := by
  let d := d₄
  let b := (d.qStar,restartFourLeadingEquilibrium d d.qStar)
  have hd : IsRestartFourAlgebraicHopfCertificate d := prescribedBranchCertificate
  have hreg := prescribedScalarToWeightChartRegularity d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd
  have hh := prescribedLocalLeadingWeightIdentityFromChart prescribedActualChartAtZero
    d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd prescribedBranchAlphaInterior
    (prescribedWeightedCenterBelowTimeMagnitude restartFourCriticalAlphaBounds_certified
      (d := d) rfl hd d.qStar hd.2.2.2.2.2.2.1) hreg
  have hq : ∀ᶠ x : ℝ × E in 𝓝 b, x.1 ∈ restartFourQInterval :=
    continuousAt_fst.eventually (restartFour_eventually_parameter_mem hd)
  have ha0 := prescribedBranchAlphaInterior
  have hc : ContinuousAt (fun x : ℝ × E ↦ x.2 0) b := (continuous_apply 0).continuousAt.comp continuousAt_snd
  have ha : ∀ᶠ x : ℝ × E in 𝓝 b, x.2 0 ∈ restartFourAlphaInterval := hc.eventually
    (mem_of_superset (Ioo_mem_nhds ha0.1 ha0.2) Ioo_subset_Icc_self)
  filter_upwards [hh,hq,ha] with x hx hxq hxa
  apply (chartDifferentialBijective hxq hxa).1
  exact (pulledBackFieldIdentity hxq hxa).symm.trans hx

theorem coordinateFields : KrylovTheorems.QuarticCoordinateFields :=
  ⟨fun _ hq _ ha ↦ ⟨chartJointAnalytic hq ha,chartDifferentialBijective hq ha,
    pulledBackFieldIdentity hq ha,pulledBackFieldAnalytic hq ha⟩,
   prescribedBranchCertificate,pulledBackFieldCriticalGerm⟩

end KrylovAnalysis.QuarticBranch

#print axioms KrylovAnalysis.QuarticBranch.pulledBackFieldAnalytic
#print axioms KrylovAnalysis.QuarticBranch.eqPulledBackOfIdentity
#print axioms KrylovAnalysis.QuarticBranch.pulledBackFieldCriticalGerm
#print axioms KrylovAnalysis.QuarticBranch.coordinateFields
