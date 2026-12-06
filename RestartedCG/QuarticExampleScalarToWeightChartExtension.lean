module

public import RestartedCG.QuarticExampleScalarToWeightChartExtensionStatement
public import RestartedCG.QuarticExampleScalarToWeightChartFace
public import RestartedCG.QuarticExampleScalarToWeightChartWeights
public import ProofProject.AnalyticHadamardFirstDivisionAt

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

private theorem rawExterior (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (pt : PrescribedScalarTimePoint) (g : Fin 2) :
    prescribedUnscaledAffineWeightChart hd pt (prescribedChartExterior g) =
      pt.2^2 * prescribedLogCoordinateMass d pt.1 g := by
  have h := restartFourCurrentRescaledPhysicalPoint_external d pt g
  fin_cases g <;> exact h

private theorem quotientValue
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f Q : X × ℝ → ℝ} (x : X)
    (hq : AnalyticAt ℝ Q (x,0)) (he : ∀ᶠ p in 𝓝 (x,(0 : ℝ)), f p = p.2 * Q p) :
    Q (x,0) = deriv (fun t : ℝ ↦ f (x,t)) 0 := by
  have hEmb : AnalyticAt ℝ (fun t : ℝ ↦ (x,t)) 0 := analyticAt_const.prod analyticAt_id
  have hP : AnalyticAt ℝ (fun t : ℝ ↦ Q (x,t)) 0 := hq.comp hEmb
  have h' := (hasDerivAt_id (0 : ℝ)).mul hP.differentiableAt.hasDerivAt
  have ht : (fun t : ℝ ↦ f (x,t)) =ᶠ[𝓝 (0 : ℝ)] (id * (fun t : ℝ ↦ Q (x,t))) :=
    hEmb.continuousAt.eventually he
  simpa [id] using (h'.congr_of_eventuallyEq ht).deriv.symm

set_option maxHeartbeats 1100000 in
theorem prescribedScalarToWeightChartExtension : PrescribedScalarToWeightChartExtension := by
  intro α c v qStar omega d hd b
  let f := prescribedUnscaledAffineWeightChart hd
  let N := prescribedCoreNormalChartIndex
  have hA := prescribedScalarToWeightChartWeightsAnalytic α c v qStar omega hd
  have hf : AnalyticAt ℝ f (b,0) := hA.2.1
  have hab (i : Fin 7) : AnalyticAt ℝ (fun pt ↦ f pt i) (b,0) :=
    ((ContinuousLinearMap.proj i : (Fin 7 → ℝ) →L[ℝ] ℝ).analyticAt _).comp hf
  have hFace := prescribedScalarToWeightChartFace α c v qStar omega hd
  have hFaceN (i : Fin 4) : ∀ᶠ x in 𝓝 b, f (x,0) (N i) = 0 := by
    filter_upwards [hFace] with x hx
    rw [show f (x,0) = prescribedRawSheet (x.2 0) from hx]
    fin_cases i <;> rfl
  have hDiv (i : Fin 4) :
      ∃ Q : PrescribedScalarTimePoint → ℝ, AnalyticAt ℝ Q (b,0) ∧
        ∀ᶠ pt in 𝓝 (b,(0 : ℝ)), f pt (N i) = pt.2 * Q pt :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at (hab (N i)) (hFaceN i)
  choose Q hQA hQE using hDiv
  let C (pt : PrescribedScalarTimePoint) := ![f pt 0,
    Q 0 pt, Q 1 pt, Q 2 pt, Q 3 pt, prescribedLogCoordinateMass d pt.1 0, prescribedLogCoordinateMass d pt.1 1]
  let M := fun pt : PrescribedScalarTimePoint ↦ (pt.1.1,pt.1.2)
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hM (g : Fin 2) :
      AnalyticAt ℝ (fun pt : PrescribedScalarTimePoint ↦ prescribedLogCoordinateMass d pt.1 g) (b,0) := by
    have ha := (analyticAt_pi_iff.1 (hd.2.2.2.1 _ hq)) g
    let qProj := fun pt : PrescribedScalarTimePoint ↦ pt.1.1
    have hqA : AnalyticAt ℝ qProj (b,0) := analyticAt_fst.comp analyticAt_fst
    have hProj : AnalyticAt ℝ (fun pt : PrescribedScalarTimePoint ↦ pt.1.2 (prescribedChartExterior g)) (b,0) :=
      ((ContinuousLinearMap.proj (prescribedChartExterior g) : (Fin 7 → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        (analyticAt_snd.comp analyticAt_fst)
    have hAmp : AnalyticAt ℝ (fun pt : PrescribedScalarTimePoint ↦ d.amplitude pt.1.1 g) (b,0) :=
      AnalyticAt.comp (x := (b,(0 : ℝ))) (g := fun q ↦ d.amplitude q g) (f := qProj) ha hqA
    exact hAmp.mul (analyticAt_rexp.comp hProj)
  refine ⟨C, ?_, ?_, ?_⟩
  · apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact hab 0
    · exact hQA 0
    · exact hQA 1
    · exact hQA 2
    · exact hQA 3
    · exact hM 0
    · exact hM 1
  · have hE : ∀ᶠ pt in 𝓝 (b,(0 : ℝ)), ∀ i, f pt (N i) = pt.2 * Q i pt := Filter.eventually_all.2 hQE
    filter_upwards [hE] with pt hpt
    intro n hn ht
    have hEig := hA.2.2.2 pt.1.1 pt.1.2 n hn
    have hpt' : ((pt.1.1,pt.1.2),(n : ℝ)⁻¹) = pt := by exact Prod.ext rfl ht.symm
    rw [hpt'] at hEig
    rw [← hEig]
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hNorm (i : Fin 4) : C pt (N i) = prescribedWeightScale n (f pt) (N i) := by
      have hl : prescribedWeightScale n (f pt) (N i) = (n : ℝ) * f pt (N i) := by
        fin_cases i <;> rfl
      have hr : C pt (N i) = Q i pt := by fin_cases i <;> rfl
      rw [hl, hr, hpt i, ht]
      field_simp [hn₀]
    have hExt (g : Fin 2) : C pt (prescribedChartExterior g) =
        prescribedWeightScale n (f pt) (prescribedChartExterior g) := by
      have hl : prescribedWeightScale n (f pt) (prescribedChartExterior g) =
          (n : ℝ)^2 * f pt (prescribedChartExterior g) := by fin_cases g <;> rfl
      have hr : C pt (prescribedChartExterior g) = prescribedLogCoordinateMass d pt.1 g := by
        fin_cases g <;> rfl
      rw [hl, hr, show f pt (prescribedChartExterior g) = _ from rawExterior d hd pt g, ht]
      field_simp [hn₀]
    funext j
    fin_cases j
    · rfl
    · exact hNorm 0
    · exact hNorm 1
    · exact hNorm 2
    · exact hNorm 3
    · exact hExt 0
    · exact hExt 1
  · have hzero (i : Fin 4) : ∀ᶠ x in 𝓝 b,
        Q i (x,0) = deriv (fun t : ℝ ↦ f (x,t) (N i)) 0 := by
      have hnear := eventually_mem_nhds_iff.2 (hQE i)
      have hEmb : ContinuousAt (fun x : ℝ × (Fin 7 → ℝ) ↦ (x,(0 : ℝ))) b := by fun_prop
      filter_upwards [hEmb.eventually (hQA i).eventually_analyticAt,hEmb.eventually hnear] with x hq hfact
      exact quotientValue x hq hfact
    filter_upwards [hFace, Filter.eventually_all.2 hzero] with x hA' hZ
    refine ⟨?_, fun i ↦ ?_, fun g ↦ ?_⟩
    · exact congrFun hA' 0
    · fin_cases i <;> exact hZ _
    · fin_cases g <;> rfl

end ForsytheCG
