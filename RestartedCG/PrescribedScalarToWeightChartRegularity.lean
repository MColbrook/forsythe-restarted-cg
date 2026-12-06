module

public import RestartedCG.PrescribedScalarToWeightChartRegularityStatement
public import RestartedCG.QuarticExampleScalarToWeightChartWeights
public import RestartedCG.QuarticExampleLiteralFixedSheet
public import RestartedCG.QuarticExampleRawCoefficientFormula
public import RestartedCG.QuarticExampleSecondPhase
public import RestartedCG.QuarticExampleSpectralDerivatives
public import RestartedCG.PrescribedNewtonParameterInterval

@[expose] public section


open Filter Set Polynomial
open scoped Topology BigOperators

namespace ForsytheCG

open ProofProject

private theorem logInputMass {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (q : ℝ) (z : Fin 7 → ℝ)
    (h : restartFourCurrentIntrinsicScalarChartToWeight hd q z 0 ≠ 0) :
    (∑ i, restartFourCurrentIntrinsicScalarChartToWeight hd q z i) = 1 := by
  let u := restartFourCurrentIntrinsicScalarToRawState d q z
  let y := restartFourCurrentPhaseCoordinateInverse hd q (restartFourIntrinsicPhaseState u)
  let A := generalMonicPolynomial 4 y.2
  let c := restartFourPhaseCoefficientWeight d q y.1 A
  let m := 1-u 5-u 6
  have he : restartFourCurrentIntrinsicScalarChartToWeight hd q z =
      ![m*c 0,m*c 1,m*c 2,m*c 3,m*c 4,m*c 5,u 5,u 6] := rfl
  have hn : (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q y.1 A i) ≠ 0 := by
    intro hz
    apply h
    rw [he]
    change m*c 0 = 0
    simp [c,restartFourPhaseCoefficientWeight,restartFourPhaseCoefficientNormalizer,hz]
  have hC : (∑ i, c i) = 1 := restartFourPhaseCoefficientWeight_sum_eq_one hn
  rw [he]
  have hSum : (∑ i : Fin 8, (![m*c 0,m*c 1,m*c 2,m*c 3,m*c 4,m*c 5,u 5,u 6] : Fin 8 → ℝ) i) =
      (∑ i : Fin 6, m*c i)+u 5+u 6 := by
    have hAppend :
        (![m*c 0,m*c 1,m*c 2,m*c 3,m*c 4,m*c 5,u 5,u 6] : Fin 8 → ℝ) =
          Fin.append (fun i : Fin 6 ↦ m*c i) (![u 5,u 6] : Fin 2 → ℝ) := by
      funext i
      fin_cases i <;> rfl
    rw [hAppend]
    let f : Fin 8 → ℝ := Fin.append (fun i : Fin 6 ↦ m*c i) (![u 5,u 6] : Fin 2 → ℝ)
    have hs : (∑ i : Fin 8, f i) =
        (∑ i : Fin 6, f (Fin.castAdd 2 i))+(∑ i : Fin 2, f (Fin.natAdd 6 i)) :=
      Fin.sum_univ_add (a := 6) (b := 2) f
    change (∑ i, f i) = _
    rw [hs]
    simp only [f,Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [hSum,← Finset.mul_sum,hC,mul_one]
  unfold m
  ring

set_option maxHeartbeats 2400000 in
theorem prescribedScalarToWeightChartRegularity : PrescribedScalarToWeightChartRegularity := by
  intro α c v qStar omega d hd
  let q := d.qStar
  let p := (q,restartFourLeadingEquilibrium d q)
  let U := fun x : ℝ × (Fin 7 → ℝ) ↦ restartFourCurrentIntrinsicScalarChartToWeight hd x.1 x.2
  let V := restartFourCurrentNextWeight hd
  let wP := restartFourEmbeddedWeightP d q (d.alpha q)
  let wQ := restartFourEmbeddedWeightQ d q (d.alpha q)
  let lam := fun x : ℝ × (Fin 7 → ℝ) ↦ restartFourSelectedSpectrum d x.1
  let Mu := fun x : ℝ × (Fin 7 → ℝ) ↦ fun i ↦ prescribedParametricNode i x.1
  let emb : Fin 4 → Fin 8 := Fin.castAdd 4
  have hq : q ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hA : |d.alpha q-d.alpha q| ≤ supplementDyadic (-24) := by
    rw [sub_self,abs_zero]
    exact (zpow_pos (by norm_num) _).le
  have hdelta : 0 < supplementDyadic (-20) := zpow_pos (by norm_num) _
  have hP (i : Fin 6) :=
    hdelta.trans (prescribedCoreWeightMargin d hd q hq (d.alpha q) hA i)
  have hQ (i : Fin 6) :=
    hdelta.trans (prescribedSecondCoreWeightMargin d hd q hq (d.alpha q) hA i)
  have hp0 (i : Fin 8) : 0 ≤ wP i := by
    fin_cases i <;> simp [wP,restartFourEmbeddedWeightP] <;>
      first | exact (hP 0).le | exact (hP 1).le | exact (hP 2).le |
        exact (hP 3).le | exact (hP 4).le | exact (hP 5).le
  have hq0 (i : Fin 8) : 0 ≤ wQ i := by
    fin_cases i <;> simp [wQ,restartFourEmbeddedWeightQ] <;>
      first | exact (hQ 0).le | exact (hQ 1).le | exact (hQ 2).le |
        exact (hQ 3).le | exact (hQ 4).le | exact (hQ 5).le
  have hpe (i : Fin 4) : 0 < wP (emb i) := by
    fin_cases i <;> simp [emb,wP,restartFourEmbeddedWeightP] <;>
      first | exact hP 0 | exact hP 1 | exact hP 2 | exact hP 3
  have hqe (i : Fin 4) : 0 < wQ (emb i) := by
    fin_cases i <;> simp [emb,wQ,restartFourEmbeddedWeightQ] <;>
      first | exact hQ 0 | exact hQ 1 | exact hQ 2 | exact hQ 3
  have hNodes (x : ℝ × (Fin 7 → ℝ)) : Mu x = fun i ↦ lam x i+5 := by
    funext i
    fin_cases i <;> rfl
  have hCore := (restartFourDataOf_coreRoot_strictMono α c v qStar omega hq).injective
  have hSub : Function.Injective (lam p ∘ emb) := by
    have hEq : lam p ∘ emb = restartFourCoreRoot d q ∘ Fin.castAdd 2 := by
      funext i
      fin_cases i <;> rfl
    rw [hEq]
    exact hCore.comp (Fin.castAdd_injective 4 2)
  have hSub' : Function.Injective (Mu p ∘ emb) := by
    rw [hNodes]
    intro i j hi
    exact hSub (add_right_cancel hi)
  have hNodePos (i : Fin 8) : 0 < Mu p i :=
    zero_lt_one.trans (prescribedSpectralDerivativeBounds q hq i).1.1
  have hDet (w : Fin 8 → ℝ) (h0 : ∀ i, 0 ≤ w i) (he : ∀ j, 0 < w (emb j)) :
      (finiteMomentGram 4 (lam p) w).det ≠ 0 ∧
      (finiteMomentGram 4 (Mu p) w).det ≠ 0 ∧ (prescribedJointGram (q,w)).det ≠ 0 := by
    refine ⟨finiteMomentGram_det_ne_zero_of_positive_subsystem _ w emb hSub h0 he,
      finiteMomentGram_det_ne_zero_of_positive_subsystem _ w emb hSub' h0 he,?_⟩
    rw [prescribedJointGram_eq_raw]
    exact finiteMomentGram_det_ne_zero_of_positive_subsystem _ (fun i ↦ w i*Mu p i) emb hSub'
      (fun i ↦ mul_nonneg (h0 i) (hNodePos i).le) (fun i ↦ mul_pos (he i) (hNodePos _))
  obtain ⟨hPC,hPS,hPG⟩ := hDet wP hp0 hpe
  obtain ⟨hQC,hQS,hQG⟩ := hDet wQ hq0 hqe
  have hFac := restartFourDataOf_Fminus_eq_H_mul_Delta α c v qStar omega hq
  have hMonicP : (canonicalMonicPolynomial 4 (lam p) wP) = restartFourP :=
    (restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP hFac hCore hPC).symm
  have hMonicQ : (canonicalMonicPolynomial 4 (lam p) wQ) = restartFourQ q :=
    (restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ hFac hCore hQC).symm
  have hP5 : restartFourP.eval (-5) ≠ 0 := by
    norm_num [restartFourP,restartFourPRoot,Fin.prod_univ_succ,eval_prod]
  have hQ5 : (restartFourQ q).eval (-5) ≠ 0 := by
    have hq' := hq.1
    change -1851888497035 / 1000000000000 ≤ q at hq'
    have hneq : (-5 : ℝ)-q ≠ 0 := by intro h; linarith
    simp only [restartFourQ,eval_mul,eval_sub,eval_X,eval_C,eval_prod,ne_eq,mul_eq_zero,not_or]
    refine ⟨hneq,?_⟩
    norm_num [restartFourQFixedRoot,Fin.prod_univ_succ]
  have hUa : AnalyticAt ℝ U p := restartFourCurrentIntrinsicScalarChartToWeight_joint_analyticAt hd
  have hVa : AnalyticAt ℝ V p := restartFourCurrentNextWeight_analyticAt hd
  have hUb : U p = wP := restartFourCurrentIntrinsicScalarChartToWeight_base hd
  have hVb : V p = wQ := restartFourCurrentNextWeight_base hd
  have hLam (i : Fin 8) : AnalyticAt ℝ (fun x ↦ lam x i) p := by
    change AnalyticAt ℝ ((fun q ↦ restartFourSelectedSpectrum d q i) ∘
      (fun x : ℝ × (Fin 7 → ℝ) ↦ x.1)) p
    exact AnalyticAt.comp (f := fun x : ℝ × (Fin 7 → ℝ) ↦ x.1) (x := p)
      (restartFourSelectedSpectrum_analyticAt_of_certificate hd i) analyticAt_fst
  have hMu (i : Fin 8) : AnalyticAt ℝ (fun x ↦ Mu x i) p := by
    have he : (fun x ↦ Mu x i) = fun x ↦ lam x i+5 := funext fun x ↦ congrFun (hNodes x) i
    rw [he]
    exact (hLam i).add analyticAt_const
  have hLift (w : ℝ × (Fin 7 → ℝ) → Fin 8 → ℝ) (hw : AnalyticAt ℝ w p)
      (h₀ : PrescribedRawCanonicalRegular d q (w p)) :
      ∀ᶠ x in 𝓝 p, PrescribedRawCanonicalRegular d x.1 (w x) := by
    have hw' (i : Fin 8) : AnalyticAt ℝ (fun x ↦ w x i) p := by
      let π : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      change AnalyticAt ℝ (π ∘ w) p
      exact AnalyticAt.comp (f := w) (g := π) (x := p) (π.analyticAt _) hw
    let ww := fun x i ↦ w x i*Mu x i
    have hww (i : Fin 8) : AnalyticAt ℝ (fun x ↦ ww x i) p := (hw' i).mul (hMu i)
    have hGC := (analyticAt_finiteMomentGram_comp_det 4 lam w hLam hw').continuousAt.eventually_ne h₀.centeredGram
    have hGS := (analyticAt_finiteMomentGram_comp_det 4 Mu w hMu hw').continuousAt.eventually_ne h₀.shiftedGram
    have hRaw (x : ℝ × (Fin 7 → ℝ)) :
        prescribedJointGram (x.1,w x) = finiteMomentGram 4 (Mu x) (ww x) :=
      prescribedJointGram_eq_raw x.1 (w x)
    have hG₀ : (finiteMomentGram 4 (Mu p) (ww p)).det ≠ 0 := by rw [← hRaw]; exact h₀.rawGram
    have hGA := (analyticAt_finiteMomentGram_comp_det 4 Mu ww hMu hww).continuousAt.eventually_ne hG₀
    have hF₀ := (analyticAt_canonicalMonicPolynomial_comp_eval 4 lam w (fun _ ↦ 0) hLam hw'
      analyticAt_const h₀.centeredGram).continuousAt.eventually_ne h₀.centeredEval
    have hF₅ := (analyticAt_canonicalMonicPolynomial_comp_eval 4 lam w (fun _ ↦ -5) hLam hw'
      analyticAt_const h₀.centeredGram).continuousAt.eventually_ne h₀.shiftedEval
    filter_upwards [hGC,hGS,hGA,hF₀,hF₅] with x hC hS hG hf₀ hf₅
    exact ⟨hC,hS,by rwa [hRaw],hf₀,hf₅⟩
  have hUReg : ∀ᶠ x in 𝓝 p, PrescribedRawCanonicalRegular d x.1 (U x) := by
    apply hLift U hUa
    rw [hUb]
    exact ⟨hPC,hPS,hPG,by rw [hMonicP]; exact restartFourP_eval_zero_ne,
      by rw [hMonicP]; exact hP5⟩
  have hVReg : ∀ᶠ x in 𝓝 p, PrescribedRawCanonicalRegular d x.1 (V x) := by
    apply hLift V hVa
    rw [hVb]
    exact ⟨hQC,hQS,hQG,by rw [hMonicQ]; exact restartFourQ_eval_zero_ne_of_mem hq,
      by rw [hMonicQ]; exact hQ5⟩
  have hUm : ∀ᶠ x in 𝓝 p, (∑ i, U x i) = 1 := by
    have hFirst : U p 0 ≠ 0 := by rw [hUb]; exact (hpe 0).ne'
    have hh : ContinuousAt (fun x ↦ U x 0) p := by
      let π : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      change ContinuousAt (π ∘ U) p
      exact π.continuous.continuousAt.comp hUa.continuousAt
    exact (hh.eventually_ne hFirst).mono (fun x hx ↦ logInputMass hd x.1 x.2 hx)
  let b : ((ℝ × (Fin 7 → ℝ)) × ℝ) := (p,0)
  let Y := restartFourCurrentRescaledPhysicalPoint d
  have hY : Tendsto Y (𝓝 b) (𝓝 p) := by
    have hb : Y b = p := restartFourCurrentRescaledPhysicalPoint_base d
    have ha : AnalyticAt ℝ Y b := restartFourCurrentRescaledPhysicalPoint_analyticAt hd
    have hh : Tendsto Y (𝓝 b) (𝓝 (Y b)) := ha.continuousAt
    rwa [hb] at hh
  have hqi : q ∈ interior restartFourQInterval :=
    prescribedNewtonParameterInterval d hd
      ⟨sub_le_self _ (zpow_pos (by norm_num) _).le,le_add_of_nonneg_right (zpow_pos (by norm_num) _).le⟩
  have hqE : ∀ᶠ pt in 𝓝 b, pt.1.1 ∈ restartFourQInterval := by
    have hCont : ContinuousAt (fun pt : (ℝ × (Fin 7 → ℝ)) × ℝ ↦ pt.1.1) b :=
      (continuous_fst.comp continuous_fst).continuousAt
    have hh := hCont.preimage_mem_nhds (isOpen_interior.mem_nhds hqi)
    exact (Filter.eventually_of_mem hh (fun _ hx ↦ interior_subset hx))
  have hTube := hqE.and ((hY.eventually hUm).and ((hY.eventually hUReg).and (hY.eventually hVReg)))
  unfold PrescribedScalarToWeightChartRegularGerm
  refine hTube.mono (fun pt ⟨hqi',hm,hU,hV⟩ n hn ht ↦ ?_)
  have hDis : Y pt =
      (pt.1.1,restartFourLogExternalToPhysical d pt.1.1 (restartFourLogChartScale d pt.1.1 n pt.1.2)) := by
    have hpt : pt = ((pt.1.1,pt.1.2),(n : ℝ)⁻¹) := Prod.ext (Prod.ext rfl rfl) ht
    exact (congrArg Y hpt).trans (restartFourCurrentRescaledPhysicalPoint_discrete d pt.1.1 hn pt.1.2)
  have ha : U (Y pt) =
      restartFourCurrentIntrinsicLogChartToWeight hd pt.1.1 (restartFourLogChartScale d pt.1.1 n pt.1.2) := by
    rw [hDis]
    rfl
  have hb : V (Y pt) = generalSquaredWeightMap 4 (restartFourSelectedSpectrum d pt.1.1)
      (restartFourCurrentIntrinsicLogChartToWeight hd pt.1.1 (restartFourLogChartScale d pt.1.1 n pt.1.2)) := by
    rw [hDis]
    rfl
  change (∑ i, U (Y pt) i) = 1 at hm
  change PrescribedRawCanonicalRegular d (Y pt).1 (U (Y pt)) at hU
  change PrescribedRawCanonicalRegular d (Y pt).1 (V (Y pt)) at hV
  have hYq : (Y pt).1 = pt.1.1 := by
    have hp := congrArg (fun y : ℝ × (Fin 7 → ℝ) ↦ y.1) hDis
    exact hp
  rw [ha] at hm
  rw [hYq,ha] at hU
  rw [hYq,hb] at hV
  exact ⟨hqi',hm,hU,hV⟩

end ForsytheCG
