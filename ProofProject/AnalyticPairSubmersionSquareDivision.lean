module

public import ProofProject.AnalyticPairCoordinateSquareDivision
public import ProofProject.AnalyticPairSquareChartTransport
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section


/-!
# Analytic pair-square division through a submersion chart

Two analytic scalar normals with surjective joint derivative form the last
two coordinates of a local analytic chart.  Pulling the coordinate division
theorem through that chart promotes a zero value and zero full first jet on
their common zero set to ordinary square membership in the analytic local
ring.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 5000000

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

private theorem analyticPairSquareMembershipAt_of_explicit
    {f z s quad cross opposite : E → ℝ}
    (hf : AnalyticAt ℝ f 0) (hz : AnalyticAt ℝ z 0)
    (hs : AnalyticAt ℝ s 0)
    (hquad : AnalyticAt ℝ quad 0)
    (hcross : AnalyticAt ℝ cross 0)
    (hopposite : AnalyticAt ℝ opposite 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      f x = z x ^ 2 * quad x + z x * s x * cross x +
        s x ^ 2 * opposite x) :
    AnalyticPairSquareMembershipAt f z s 0 := by
  refine ⟨hf, hz, hs, ?_⟩
  rw [mem_span_pair_sq_iff]
  refine ⟨analyticGermOfFun 0 quad hquad,
    analyticGermOfFun 0 cross hcross,
    analyticGermOfFun 0 opposite hopposite, ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hdecomp] with x hx
  simpa only [analyticGermOfFun_coe, Filter.Germ.coe_pow,
    Filter.Germ.coe_mul, Filter.Germ.coe_add, Function.comp_apply] using hx

/-- Analytic pair-square membership from a regular pair of scalar normals
and collision-safe zero first jets along their common fixed sheet. -/
theorem analyticPairSquareMembershipAt_of_pair_submersion
    {normalS normalZ f : E → ℝ}
    (hnormalS : AnalyticAt ℝ normalS 0)
    (hnormalZ : AnalyticAt ℝ normalZ 0)
    (hnormalS0 : normalS 0 = 0)
    (hnormalZ0 : normalZ 0 = 0)
    (hsurj : Function.Surjective
      ((fderiv ℝ normalS 0).prod (fderiv ℝ normalZ 0)))
    (hf : AnalyticAt ℝ f 0)
    (hzero : ∀ᶠ x in nhds 0,
      normalS x = 0 → normalZ x = 0 →
        f x = 0 ∧ HasFDerivAt f
          (0 : E →L[ℝ] ℝ) x) :
    AnalyticPairSquareMembershipAt f normalZ normalS 0 := by
  let LS : E →L[ℝ] ℝ := fderiv ℝ normalS 0
  let LZ : E →L[ℝ] ℝ := fderiv ℝ normalZ 0
  let L : E →L[ℝ] ℝ × ℝ := LS.prod LZ
  have hLrange : L.range = ⊤ := by
    exact LinearMap.range_eq_top.mpr hsurj
  obtain ⟨rightInv, hrightInv⟩ :=
    L.exists_rightInverse_of_surjective hLrange
  let projectionAmbient : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E - rightInv.comp L
  have hprojectionKernel : ∀ x : E,
      projectionAmbient x ∈ LinearMap.ker L.toLinearMap := by
    intro x
    rw [LinearMap.mem_ker]
    have happ := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦
      T (L x)) hrightInv
    have hsec : L (rightInv (L x)) = L x := by
      simpa using happ
    dsimp only [projectionAmbient]
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    exact sub_eq_zero.mpr hsec.symm
  let projection : E →L[ℝ] LinearMap.ker L.toLinearMap :=
    projectionAmbient.codRestrict (LinearMap.ker L.toLinearMap)
      hprojectionKernel
  let split : E →L[ℝ]
      (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    (projection.prod LS).prod LZ
  have hsplit_injective : Function.Injective split := by
    intro x y hxy
    have hproj : projection x = projection y :=
      congrArg (fun q ↦ q.1.1) hxy
    have hL : L x = L y := by
      apply Prod.ext
      · exact congrArg (fun q ↦ q.1.2) hxy
      · exact congrArg
          (fun q : (LinearMap.ker L.toLinearMap × ℝ) × ℝ ↦ q.2) hxy
    have hambient : projectionAmbient x = projectionAmbient y :=
      Subtype.ext_iff.mp hproj
    dsimp only [projectionAmbient] at hambient
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] at hambient
    rw [hL] at hambient
    exact sub_left_injective hambient
  have hsplit_surjective : Function.Surjective split := by
    rintro ⟨⟨k, sv⟩, zv⟩
    let value : ℝ × ℝ := (sv, zv)
    let x : E := (k : E) + rightInv value
    have hkL : L (k : E) = 0 := k.property
    have hrightInvValue : L (rightInv value) = value := by
      have happ := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦
        T value) hrightInv
      simpa using happ
    have hLx : L x = value := by
      simp only [x, map_add, hkL, hrightInvValue, zero_add]
    have hprojectionX : projection x = k := by
      apply Subtype.ext
      change projectionAmbient x = (k : E)
      dsimp only [projectionAmbient]
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, x, hLx]
      abel
    refine ⟨x, ?_⟩
    apply Prod.ext
    · apply Prod.ext
      · exact hprojectionX
      · exact congrArg (fun q : ℝ × ℝ ↦ q.1) hLx
    · exact congrArg (fun q : ℝ × ℝ ↦ q.2) hLx
  let splitLinearEquiv : E ≃ₗ[ℝ]
      (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    LinearEquiv.ofBijective split.toLinearMap
      ⟨hsplit_injective, hsplit_surjective⟩
  let splitEquiv : E ≃L[ℝ]
      (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    splitLinearEquiv.toContinuousLinearEquiv
  let chart : E → (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    fun x ↦ ((projection x, normalS x), normalZ x)
  have hchart : AnalyticAt ℝ chart 0 :=
    ((projection.analyticAt 0).prod hnormalS).prod hnormalZ
  have hchart0 : chart 0 = 0 := by
    simp [chart, hnormalS0, hnormalZ0]
  have hchartDerivSplit : HasFDerivAt chart split 0 := by
    exact (projection.hasFDerivAt.prodMk
      hnormalS.hasStrictFDerivAt.hasFDerivAt).prodMk
        hnormalZ.hasStrictFDerivAt.hasFDerivAt
  have hsplitEquivMap :
      (splitEquiv : E →L[ℝ]
        (LinearMap.ker L.toLinearMap × ℝ) × ℝ) = split := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hchartDeriv : HasFDerivAt chart
      (splitEquiv : E →L[ℝ]
        (LinearMap.ker L.toLinearMap × ℝ) × ℝ) 0 := by
    simpa only [hsplitEquivMap] using hchartDerivSplit
  have hchartC : ContDiffAt ℝ ⊤ chart 0 := hchart.contDiffAt
  let inverse : (LinearMap.ker L.toLinearMap × ℝ) × ℝ → E :=
    hchartC.localInverse hchartDeriv (by simp)
  have hinverse0 : inverse 0 = 0 := by
    have h := hchartC.localInverse_apply_image hchartDeriv (by simp)
    simpa only [inverse, hchart0] using h
  have hinverse : AnalyticAt ℝ inverse 0 := by
    let e := hchartC.toOpenPartialHomeomorph chart hchartDeriv (by simp)
    have hx : (0 : E) ∈ e.source :=
      hchartC.mem_toOpenPartialHomeomorph_source hchartDeriv (by simp)
    have hderiv : fderiv ℝ chart 0 =
        (splitEquiv : E →L[ℝ]
          (LinearMap.ker L.toLinearMap × ℝ) × ℝ) :=
      hchartDeriv.fderiv
    have hinv := e.analyticAt_symm' hx hchart hderiv
    have he0 : e 0 = 0 := by
      change chart 0 = 0
      exact hchart0
    rw [he0] at hinv
    simpa only [inverse, e, ContDiffAt.toOpenPartialHomeomorph,
      ContDiffAt.localInverse, HasStrictFDerivAt.localInverse_def] using hinv
  have hstrict := hchartC.hasStrictFDerivAt' hchartDeriv (by simp)
  have hleft : ∀ᶠ x in nhds (0 : E), inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hright : ∀ᶠ z in nhds
      (0 : (LinearMap.ker L.toLinearMap × ℝ) × ℝ),
      chart (inverse z) = z := by
    have h := hstrict.eventually_right_inverse
    rw [hchart0] at h
    simpa only [inverse, ContDiffAt.localInverse] using h

  let Coord := (LinearMap.ker L.toLinearMap × ℝ) × ℝ
  let pulled : Coord → ℝ := f ∘ inverse
  have hpulled : AnalyticAt ℝ pulled 0 := by
    have hout : AnalyticAt ℝ f (inverse 0) := by
      rw [hinverse0]
      exact hf
    exact hout.comp hinverse
  have hinverseT : Tendsto inverse (nhds (0 : Coord)) (nhds (0 : E)) := by
    simpa only [hinverse0] using hinverse.continuousAt.tendsto
  have hzeroInverse := hinverseT.eventually hzero
  have hinverseAround : ∀ᶠ z in nhds (0 : Coord),
      DifferentiableAt ℝ inverse z :=
    hinverse.eventually_analyticAt.mono fun _ hz ↦ hz.differentiableAt
  let corner : LinearMap.ker L.toLinearMap → Coord :=
    fun p ↦ ((p, 0), 0)
  have hcornerT : Tendsto corner (nhds 0) (nhds (0 : Coord)) := by
    have hc : ContinuousAt corner 0 := by
      dsimp only [corner]
      fun_prop
    have hcorner0 : corner 0 = (0 : Coord) := by
      ext <;> simp [corner]
    simpa only [hcorner0] using hc.tendsto
  have hrightCorner := hcornerT.eventually hright
  have hzeroCorner := hcornerT.eventually hzeroInverse
  have hinverseCorner := hcornerT.eventually hinverseAround
  have hcornerJets : ∀ᶠ p in nhds (0 : LinearMap.ker L.toLinearMap),
      pulled ((p, 0), 0) = 0 ∧
        HasFDerivAt pulled (0 : Coord →L[ℝ] ℝ) ((p, 0), 0) := by
    filter_upwards [hrightCorner, hzeroCorner, hinverseCorner] with
      p hr hz hdiff
    have hs0 : normalS (inverse ((p, 0), 0)) = 0 := by
      have h := congrArg (fun q ↦ q.1.2) hr
      simpa only [chart] using h
    have hz0 : normalZ (inverse ((p, 0), 0)) = 0 := by
      have h := congrArg Prod.snd hr
      simpa only [chart] using h
    obtain ⟨hvalue, hderiv⟩ := hz hs0 hz0
    refine ⟨hvalue, ?_⟩
    have hcomp := hderiv.comp ((p, 0), 0) hdiff.hasFDerivAt
    simpa only [pulled, ContinuousLinearMap.zero_comp] using hcomp
  have hcornerValue : ∀ᶠ p in nhds (0 : LinearMap.ker L.toLinearMap),
      pulled ((p, 0), 0) = 0 := hcornerJets.mono fun _ hp ↦ hp.1
  have hlinearZ : ∀ᶠ p in nhds (0 : LinearMap.ker L.toLinearMap),
      fderiv ℝ pulled ((p, 0), 0) (0, 1) = 0 := by
    filter_upwards [hcornerJets] with p hp
    rw [hp.2.fderiv]
    rfl
  let insertFace : (LinearMap.ker L.toLinearMap × ℝ) → Coord :=
    fun ps ↦ (ps, 0)
  let face : (LinearMap.ker L.toLinearMap × ℝ) → ℝ :=
    pulled ∘ insertFace
  have hlinearS : ∀ᶠ p in nhds (0 : LinearMap.ker L.toLinearMap),
      fderiv ℝ face (p, 0) (0, 1) = 0 := by
    filter_upwards [hcornerJets] with p hp
    have hinsertDiff : DifferentiableAt ℝ
        (fun ps : LinearMap.ker L.toLinearMap × ℝ ↦
          (ps, (0 : ℝ))) (p, 0) := by
      fun_prop
    have hcomp := hp.2.comp (p, 0) hinsertDiff.hasFDerivAt
    have hfaceDeriv : HasFDerivAt face
        (0 : (LinearMap.ker L.toLinearMap × ℝ) →L[ℝ] ℝ)
        (p, 0) := by
      simpa only [face, insertFace, pulled,
        ContinuousLinearMap.zero_comp] using hcomp
    rw [hfaceDeriv.fderiv]
    rfl
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdecomp⟩ :=
    exists_analyticAt_pair_sq_decomposition_last_two
      hpulled hcornerValue hlinearS hlinearZ
  let pulledZ : Coord → ℝ := normalZ ∘ inverse
  let pulledS : Coord → ℝ := normalS ∘ inverse
  have hpulledZ : AnalyticAt ℝ pulledZ 0 := by
    have hout : AnalyticAt ℝ normalZ (inverse 0) := by
      rw [hinverse0]
      exact hnormalZ
    exact hout.comp hinverse
  have hpulledS : AnalyticAt ℝ pulledS 0 := by
    have hout : AnalyticAt ℝ normalS (inverse 0) := by
      rw [hinverse0]
      exact hnormalS
    exact hout.comp hinverse
  have hactualDecomp : ∀ᶠ z in nhds (0 : Coord),
      pulled z = pulledZ z ^ 2 * quad z +
        pulledZ z * pulledS z * cross z +
        pulledS z ^ 2 * opposite z := by
    filter_upwards [hdecomp, hright] with z hd hr
    change pulled z = z.2 ^ 2 * quad z +
        z.2 * z.1.2 * cross z + z.1.2 ^ 2 * opposite z at hd
    have hs : pulledS z = z.1.2 := by
      have h := congrArg (fun q ↦ q.1.2) hr
      simpa only [pulledS, chart, Function.comp_apply] using h
    have hz : pulledZ z = z.2 := by
      have h := congrArg Prod.snd hr
      simpa only [pulledZ, chart, Function.comp_apply] using h
    simpa only [hs, hz] using hd
  have hpulledMem : AnalyticPairSquareMembershipAt
      pulled pulledZ pulledS 0 :=
    analyticPairSquareMembershipAt_of_explicit hpulled hpulledZ hpulledS
      hquad hcross hopposite hactualDecomp
  exact hpulledMem.of_analyticLocalRightInverse
    hchart hchart0 hleft hf hnormalZ hnormalS

end

end ProofProject
