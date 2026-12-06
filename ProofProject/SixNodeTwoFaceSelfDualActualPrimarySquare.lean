module

public import ProofProject.PuncturedLinearAmplitudeExtension
public import ProofProject.SixNodeSignedSourceRootOuterRegularizedAnalytic
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineActual
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticCoefficientSquare
public import ProofProject.SixNodeTwoFaceCubicGcdAnalyticGeneratorChange
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticInverse
public import ProofProject.SixNodeTwoFaceCubicGcdColonActual
public import ProofProject.AnalyticPairSquareGeneratorChange
public import ProofProject.AnalyticPairSquareChartTransport

@[expose] public section


/-!
# Actual-primary squares at a self-dual two-face collision

The root-outer quotient has a zero full first jet on the punctured
common-zero locus. In the signed four-line chart both missing
amplitudes are linear coordinates. Continuity extends the jet over
their coordinate hyperplanes, and analytic four-line division promotes the
result to an ordinary square in the actual current-normal ideal.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

/-- Pull a punctured two-face zero jet back to one allocation line and extend
it through both missing-amplitude hyperplanes. -/
private theorem eventually_fourLinePullback_zeroJets_of_two_puncturedAmplitudes
    {T A : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (phi : SixNodeCubicGcdFourLineSource → ((T × ℝ) × ℝ))
    (f z s : ((T × ℝ) × ℝ) → ℝ)
    (hphi : ContDiffAt ℝ 3 phi 0)
    (hphi₀ : phi 0 = 0)
    (hf : ContDiffAt ℝ 3 f 0)
    (hcorner : ∀ᶠ p in nhds (0 : ((T × ℝ) × ℝ)),
      z p = 0 → s p = 0 → p.1.2 ≠ 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0)
    (insert : A → SixNodeCubicGcdFourLineSource)
    (hinsert : Tendsto insert (nhds 0) (nhds 0))
    (hinsertContinuous : Continuous insert)
    (hzero : ∀ᶠ a in nhds 0,
      z (phi (insert a)) = 0 ∧ s (phi (insert a)) = 0)
    (amp₀ amp₁ : A →L[ℝ] ℝ) (e₀ e₁ : A)
    (h₀₀ : amp₀ e₀ = 1) (h₀₁ : amp₁ e₀ = 0)
    (h₁₀ : amp₀ e₁ = 0) (h₁₁ : amp₁ e₁ = 1)
    (hamp₀ : ∀ᶠ a in nhds 0, (phi (insert a)).1.2 = amp₀ a)
    (hamp₁ : ∀ᶠ a in nhds 0, (phi (insert a)).2 = amp₁ a) :
    ∀ᶠ a in nhds 0,
      (f ∘ phi) (insert a) = 0 ∧
        fderiv ℝ (f ∘ phi) (insert a) = 0 := by
  let F : SixNodeCubicGcdFourLineSource → ℝ := f ∘ phi
  have hF : ContDiffAt ℝ 3 F 0 := by
    have hout : ContDiffAt ℝ 3 f (phi 0) := by
      simpa only [hphi₀] using hf
    exact hout.comp 0 hphi
  have hphiT : Tendsto phi (nhds 0) (nhds 0) := by
    simpa only [hphi₀] using hphi.continuousAt.tendsto
  have hphiAlongT : Tendsto (fun a ↦ phi (insert a)) (nhds 0) (nhds 0) :=
    hphiT.comp hinsert
  have hcornerAlong := hphiAlongT.eventually hcorner
  have hfLocal : ∀ᶠ p in nhds (0 : ((T × ℝ) × ℝ)),
      DifferentiableAt ℝ f p :=
    (hf.eventually (by norm_num)).mono fun _ hp ↦
      hp.differentiableAt (by norm_num)
  have hfAlong := hphiAlongT.eventually hfLocal
  have hphiLocal : ∀ᶠ x in nhds 0, DifferentiableAt ℝ phi x :=
    (hphi.eventually (by norm_num)).mono fun _ hp ↦
      hp.differentiableAt (by norm_num)
  have hphiAlong := hinsert.eventually hphiLocal
  let G : A → ℝ × (SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) :=
    fun a ↦ (F (insert a), fderiv ℝ F (insert a))
  have hpunctured : ∀ᶠ a in nhds 0,
      amp₀ a ≠ 0 → amp₁ a ≠ 0 → G a = 0 := by
    filter_upwards [hcornerAlong, hfAlong, hphiAlong, hzero, hamp₀, hamp₁]
        with a hc hfd hpd hz ha₀ ha₁
    intro hne₀ hne₁
    obtain ⟨hfzero, hfderiv⟩ :=
      hc hz.1 hz.2 (ha₀.symm ▸ hne₀) (ha₁.symm ▸ hne₁)
    have hcomp := hfd.hasFDerivAt.comp (insert a) hpd.hasFDerivAt
    have hFderiv : fderiv ℝ F (insert a) = 0 := by
      rw [hcomp.fderiv, hfderiv]
      exact ContinuousLinearMap.zero_comp _
    exact Prod.ext hfzero hFderiv
  have hFlocal : ∀ᶠ x in nhds 0, ContDiffAt ℝ 2 F x :=
    (hF.of_le (by norm_num)).eventually (by norm_num)
  have hFlocalAlong := hinsert.eventually hFlocal
  have hG : ∀ᶠ a in nhds 0, ContinuousAt G a := by
    filter_upwards [hFlocalAlong] with a hFa
    exact (hFa.continuousAt.comp hinsertContinuous.continuousAt).prodMk
      ((hFa.continuousAt_fderiv (by norm_num)).comp
        hinsertContinuous.continuousAt)
  have hGzero :=
    eventually_eq_zero_of_eventually_eq_zero_of_two_linear_punctured
      G amp₀ amp₁ e₀ e₁ h₀₀ h₀₁ h₁₀ h₁₁ hG hpunctured
  exact hGzero.mono fun _ ha ↦ Prod.ext_iff.mp ha

private noncomputable def twoFaceFourLineAmplitudeZero :
    SixNodeFourLineParameter →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)

private noncomputable def twoFaceFourLineAmplitudeOne :
    SixNodeFourLineParameter →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 1).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)

private def twoFaceFourLineAmplitudeZeroDirection :
    SixNodeFourLineParameter := (![1, 0], 0)

private def twoFaceFourLineAmplitudeOneDirection :
    SixNodeFourLineParameter := (![0, 1], 0)

private theorem twoFaceFourLineAmplitude_normalization :
    twoFaceFourLineAmplitudeZero twoFaceFourLineAmplitudeZeroDirection = 1 ∧
      twoFaceFourLineAmplitudeOne twoFaceFourLineAmplitudeZeroDirection = 0 ∧
      twoFaceFourLineAmplitudeZero twoFaceFourLineAmplitudeOneDirection = 0 ∧
      twoFaceFourLineAmplitudeOne twoFaceFourLineAmplitudeOneDirection = 1 := by
  simp [twoFaceFourLineAmplitudeZero, twoFaceFourLineAmplitudeOne,
    twoFaceFourLineAmplitudeZeroDirection,
    twoFaceFourLineAmplitudeOneDirection]

private theorem analyticPairSquareMembershipAt_of_explicit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f z s quad cross opposite : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hz : AnalyticAt ℝ z x₀)
    (hs : AnalyticAt ℝ s x₀)
    (hquad : AnalyticAt ℝ quad x₀)
    (hcross : AnalyticAt ℝ cross x₀)
    (hopposite : AnalyticAt ℝ opposite x₀)
    (hdecomp : ∀ᶠ x in nhds x₀,
      f x = z x ^ 2 * quad x + z x * s x * cross x +
        s x ^ 2 * opposite x) :
    AnalyticPairSquareMembershipAt f z s x₀ := by
  refine ⟨hf, hz, hs, ?_⟩
  rw [mem_span_pair_sq_iff]
  refine ⟨analyticGermOfFun x₀ quad hquad,
    analyticGermOfFun x₀ cross hcross,
    analyticGermOfFun x₀ opposite hopposite, ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hdecomp] with x hx
  simpa only [analyticGermOfFun_coe, Filter.Germ.coe_pow,
    Filter.Germ.coe_mul, Filter.Germ.coe_add, Function.comp_apply] using hx

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- At a self-dual cubic-GCD corner, the lower regularized genuine-root
remainder belongs to the ordinary square of the actual lower current-normal
ideal. -/
theorem analyticPairSquareMembershipAt_lowerRawRegularizedRemainder_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base) :
    AnalyticPairSquareMembershipAt
      (sixNodeSignedEndpointLowerRawRegularizedRemainder
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let phi : SixNodeCubicGcdFourLineSource → Raw :=
    d.twoFaceLowerRawFourLineChart
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let psi : Raw → SixNodeCubicGcdFourLineSource :=
    d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let f : Raw → ℝ := sixNodeSignedEndpointLowerRawRegularizedRemainder
    lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  have hphiA : AnalyticAt ℝ phi 0 :=
    d.twoFaceLowerRawFourLineChart_analyticAt
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hphi : ContDiffAt ℝ 3 phi 0 :=
    (hphiA.contDiffAt : ContDiffAt ℝ ⊤ phi 0).of_le (by norm_num)
  have hphi₀ : phi 0 = 0 :=
    d.twoFaceLowerRawFourLineChart_zero
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hf : AnalyticAt ℝ f 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawRegularizedRemainder
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hfixed
  have hz : AnalyticAt ℝ z 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hs : AnalyticAt ℝ s 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hcorner : ∀ᶠ p : Raw in nhds 0,
      z p = 0 → s p = 0 → p.1.2 ≠ 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    simpa only [Raw, f, z, s] using
      eventually_sixNodeSignedEndpointLowerRawRegularizedRemainder_punctured_jet
        (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
          hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hampRaw := d.eventually_twoFaceFourLineChart_amplitudes
    hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hamp₀ : ∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
      (phi x).1.2 = x.1.1.1 0 := by
    filter_upwards [hampRaw] with x hx
    have hx₀ := congrArg Prod.fst hx
    simpa only [phi, twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply] using hx₀
  have hamp₁ : ∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
      (phi x).2 = x.1.1.1 1 := by
    filter_upwards [hampRaw] with x hx
    have hx₁ := congrArg Prod.snd hx
    simpa only [phi, twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply] using hx₁
  let insertAD : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource :=
    fun kt ↦ (((kt.1, 0), kt.2), kt.2)
  let insertAC : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource :=
    fun kt ↦ (((kt.1, kt.2), 0), kt.2)
  let insertBD : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource :=
    fun kt ↦ (((kt.1, 0), kt.2), 0)
  let insertBC : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource :=
    fun kt ↦ (((kt.1, kt.2), 0), 0)
  have insertionData (insert : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource) (hinsert₀ : insert 0 = 0)
      (hinsertC : Continuous insert) :
      Tendsto insert (nhds 0) (nhds 0) := by
    have ht : Tendsto insert (nhds (0 : SixNodeFourLineParameter))
        (nhds (insert 0)) := hinsertC.continuousAt.tendsto
    rw [hinsert₀] at ht
    exact ht
  have hADc : Continuous insertAD := by fun_prop
  have hACc : Continuous insertAC := by fun_prop
  have hBDc : Continuous insertBD := by fun_prop
  have hBCc : Continuous insertBC := by fun_prop
  have hADT : Tendsto insertAD (nhds 0) (nhds 0) :=
    insertionData insertAD (by rfl) hADc
  have hACT : Tendsto insertAC (nhds 0) (nhds 0) :=
    insertionData insertAC (by rfl) hACc
  have hBDT : Tendsto insertBD (nhds 0) (nhds 0) :=
    insertionData insertBD (by rfl) hBDc
  have hBCT : Tendsto insertBC (nhds 0) (nhds 0) :=
    insertionData insertBC (by rfl) hBCc
  have hzeroAD : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
      z (phi (insertAD kt)) = 0 ∧ s (phi (insertAD kt)) = 0 := by
    simpa only [z, s, phi, insertAD, twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointLowerRawColonPack] using
        d.eventually_twoFaceFourLineAD_currentMovingNormals_zero
          hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hdetNext hfixed hPzero hself
  have hzeroAC : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
      z (phi (insertAC kt)) = 0 ∧ s (phi (insertAC kt)) = 0 := by
    simpa only [z, s, phi, insertAC, twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointLowerRawColonPack] using
        d.eventually_twoFaceFourLineAC_currentMovingNormals_zero
          hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hdetNext hfixed hPzero hself
  have hzeroBD : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
      z (phi (insertBD kt)) = 0 ∧ s (phi (insertBD kt)) = 0 := by
    simpa only [z, s, phi, insertBD, twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointLowerRawColonPack] using
        d.eventually_twoFaceFourLineBD_currentMovingNormals_zero
          hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hdetNext hfixed hPzero hself
  have hzeroBC : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
      z (phi (insertBC kt)) = 0 ∧ s (phi (insertBC kt)) = 0 := by
    simpa only [z, s, phi, insertBC, twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointLowerRawColonPack] using
        d.eventually_twoFaceFourLineBC_currentMovingNormals_zero
          hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hdetNext hfixed hPzero hself
  obtain ⟨hn₀₀, hn₀₁, hn₁₀, hn₁₁⟩ :=
    twoFaceFourLineAmplitude_normalization
  have makeJets
      (insert : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource)
      (hinsertT : Tendsto insert (nhds 0) (nhds 0))
      (hinsertC : Continuous insert)
      (hzero : ∀ᶠ kt in nhds 0,
        z (phi (insert kt)) = 0 ∧ s (phi (insert kt)) = 0)
      (hampInsert₀ : ∀ᶠ kt in nhds 0,
        (phi (insert kt)).1.2 = twoFaceFourLineAmplitudeZero kt)
      (hampInsert₁ : ∀ᶠ kt in nhds 0,
        (phi (insert kt)).2 = twoFaceFourLineAmplitudeOne kt) :
      ∀ᶠ kt in nhds 0,
        (f ∘ phi) (insert kt) = 0 ∧
          fderiv ℝ (f ∘ phi) (insert kt) = 0 :=
    eventually_fourLinePullback_zeroJets_of_two_puncturedAmplitudes
      phi f z s hphi hphi₀
        ((hf.contDiffAt : ContDiffAt ℝ ⊤ f 0).of_le (by norm_num)) hcorner
        insert hinsertT hinsertC hzero
          twoFaceFourLineAmplitudeZero twoFaceFourLineAmplitudeOne
            twoFaceFourLineAmplitudeZeroDirection
              twoFaceFourLineAmplitudeOneDirection
                hn₀₀ hn₀₁ hn₁₀ hn₁₁ hampInsert₀ hampInsert₁
  have amplitudeData
      (insert : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource)
      (hinsertT : Tendsto insert (nhds 0) (nhds 0))
      (hcoord₀ : ∀ kt, (insert kt).1.1.1 0 = kt.1 0)
      (hcoord₁ : ∀ kt, (insert kt).1.1.1 1 = kt.1 1) :
      (∀ᶠ kt in nhds 0,
        (phi (insert kt)).1.2 = twoFaceFourLineAmplitudeZero kt) ∧
      (∀ᶠ kt in nhds 0,
        (phi (insert kt)).2 = twoFaceFourLineAmplitudeOne kt) := by
    constructor
    · filter_upwards [hinsertT.eventually hamp₀] with kt hk
      rw [hcoord₀] at hk
      simpa [twoFaceFourLineAmplitudeZero] using hk
    · filter_upwards [hinsertT.eventually hamp₁] with kt hk
      rw [hcoord₁] at hk
      simpa [twoFaceFourLineAmplitudeOne] using hk
  obtain ⟨hampAD₀, hampAD₁⟩ := amplitudeData insertAD hADT
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hampAC₀, hampAC₁⟩ := amplitudeData insertAC hACT
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hampBD₀, hampBD₁⟩ := amplitudeData insertBD hBDT
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hampBC₀, hampBC₁⟩ := amplitudeData insertBC hBCT
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hjetAD := makeJets insertAD hADT hADc hzeroAD hampAD₀ hampAD₁
  have hjetAC := makeJets insertAC hACT hACc hzeroAC hampAC₀ hampAC₁
  have hjetBD := makeJets insertBD hBDT hBDc hzeroBD hampBD₀ hampBD₁
  have hjetBC := makeJets insertBC hBCT hBCc hzeroBC hampBC₀ hampBC₁
  let F : SixNodeCubicGcdFourLineSource → ℝ := f ∘ phi
  have hFA : AnalyticAt ℝ F 0 := by
    exact AnalyticAt.comp_of_eq hf hphiA hphi₀
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hsourceSquare⟩ :=
    exists_analyticAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) hFA
        (hjetAD.mono fun _ h ↦ h.1) (hjetAD.mono fun _ h ↦ h.2)
        (hjetAC.mono fun _ h ↦ h.1) (hjetAC.mono fun _ h ↦ h.2)
        (hjetBD.mono fun _ h ↦ h.1) (hjetBD.mono fun _ h ↦ h.2)
        (hjetBC.mono fun _ h ↦ h.1) (hjetBC.mono fun _ h ↦ h.2)
  obtain ⟨coeff, hcoeff⟩ :=
    d.nonempty_analyticTwoFaceFourLineCurrentNormalCoefficientData_determinant_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  obtain ⟨primaryLower, primaryUpper, oppositeLower, oppositeUpper,
      hprimaryLower, hprimaryUpper, hoppositeLower, hoppositeUpper,
      hprimaryEq, hoppositeEq⟩ :=
    coeff.exists_reverse_generator_change hcoeff
  have hprimaryEq' : ∀ᶠ x in nhds 0,
      sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator x =
        primaryLower x * (z ∘ phi) x +
          primaryUpper x * (s ∘ phi) x := by
    simpa only [z, s, phi, Function.comp_apply,
      twoFaceLowerRawFourLineChart,
      twoFaceFourLineCurrentLowerNormal,
      twoFaceFourLineCurrentUpperNormal,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointLowerRawColonPack] using hprimaryEq
  have hoppositeEq' : ∀ᶠ x in nhds 0,
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator x =
        oppositeLower x * (z ∘ phi) x +
          oppositeUpper x * (s ∘ phi) x := by
    simpa only [z, s, phi, Function.comp_apply,
      twoFaceLowerRawFourLineChart,
      twoFaceFourLineCurrentLowerNormal,
      twoFaceFourLineCurrentUpperNormal,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointLowerRawColonPack] using hoppositeEq
  obtain ⟨quad', cross', opposite', hquad', hcross', hopposite',
      hsourceSquare'⟩ :=
    exists_analyticAt_pair_sq_decomposition_of_reverse_generator_change
      hquad hcross hopposite hprimaryLower hprimaryUpper hoppositeLower
        hoppositeUpper hsourceSquare hprimaryEq' hoppositeEq'
  have hsourceMembership : AnalyticPairSquareMembershipAt
      F (z ∘ phi) (s ∘ phi) 0 :=
    analyticPairSquareMembershipAt_of_explicit hFA
      (AnalyticAt.comp_of_eq hz hphiA hphi₀)
      (AnalyticAt.comp_of_eq hs hphiA hphi₀)
        hquad' hcross' hopposite' hsourceSquare'
  have hpsi : AnalyticAt ℝ psi 0 :=
    d.twoFaceLowerRawFourLineChartInverse_analyticAt hr₀r₁ hr₀r₂ hr₁r₂
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hpsi₀ : psi 0 = 0 :=
    d.twoFaceLowerRawFourLineChartInverse_zero hr₀r₁ hr₀r₂ hr₁r₂
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hright : ∀ᶠ p : Raw in nhds 0, phi (psi p) = p :=
    d.eventually_twoFaceLowerRawFourLineChart_rightInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed
  exact hsourceMembership.of_analyticLocalRightInverse
    hpsi hpsi₀ hright hf hz hs

/-- At a self-dual cubic-GCD corner, the upper regularized genuine-root
remainder belongs to the ordinary square of the actual upper current-normal
ideal. -/
theorem analyticPairSquareMembershipAt_upperRawRegularizedRemainder_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base) :
    AnalyticPairSquareMembershipAt
      (sixNodeSignedEndpointUpperRawRegularizedRemainder
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let rawPhi : SixNodeCubicGcdFourLineSource → Raw :=
    d.twoFaceLowerRawFourLineChart
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let swap : Raw → Raw :=
    sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
  let phi : SixNodeCubicGcdFourLineSource → Raw := swap ∘ rawPhi
  let rawPsi : Raw → SixNodeCubicGcdFourLineSource :=
    d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let psi : Raw → SixNodeCubicGcdFourLineSource := rawPsi ∘ swap
  let f : Raw → ℝ := sixNodeSignedEndpointUpperRawRegularizedRemainder
    lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hrawPhiA : AnalyticAt ℝ rawPhi 0 :=
    d.twoFaceLowerRawFourLineChart_analyticAt
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hrawPhi₀ : rawPhi 0 = 0 :=
    d.twoFaceLowerRawFourLineChart_zero
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hswapA : AnalyticAt ℝ swap 0 :=
    analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
  have hswap₀ : swap 0 = 0 :=
    sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero
  have hphiA : AnalyticAt ℝ phi 0 := by
    exact AnalyticAt.comp_of_eq hswapA hrawPhiA hrawPhi₀
  have hphi : ContDiffAt ℝ 3 phi 0 :=
    (hphiA.contDiffAt : ContDiffAt ℝ ⊤ phi 0).of_le (by norm_num)
  have hphi₀ : phi 0 = 0 := by
    simp only [phi, Function.comp_apply, hrawPhi₀, hswap₀]
  have hf : AnalyticAt ℝ f 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawRegularizedRemainder
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hfixed
  have hz : AnalyticAt ℝ z 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hs : AnalyticAt ℝ s 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hcorner : ∀ᶠ p : Raw in nhds 0,
      z p = 0 → s p = 0 → p.1.2 ≠ 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    simpa only [Raw, f, z, s] using
      eventually_sixNodeSignedEndpointUpperRawRegularizedRemainder_punctured_jet
        (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
          hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hampRaw := d.eventually_twoFaceFourLineChart_amplitudes
    hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hamp₀ : ∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
      (phi x).1.2 = x.1.1.1 1 := by
    filter_upwards [hampRaw] with x hx
    have hx₁ := congrArg Prod.snd hx
    simpa only [phi, rawPhi, swap, Function.comp_apply,
      twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap] using hx₁
  have hamp₁ : ∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
      (phi x).2 = x.1.1.1 0 := by
    filter_upwards [hampRaw] with x hx
    have hx₀ := congrArg Prod.fst hx
    simpa only [phi, rawPhi, swap, Function.comp_apply,
      twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap] using hx₀
  let insertAD : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource :=
    fun kt ↦ (((kt.1, 0), kt.2), kt.2)
  let insertAC : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource :=
    fun kt ↦ (((kt.1, kt.2), 0), kt.2)
  let insertBD : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource :=
    fun kt ↦ (((kt.1, 0), kt.2), 0)
  let insertBC : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource :=
    fun kt ↦ (((kt.1, kt.2), 0), 0)
  have insertionData (insert : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource) (hinsert₀ : insert 0 = 0)
      (hinsertC : Continuous insert) :
      Tendsto insert (nhds 0) (nhds 0) := by
    have ht : Tendsto insert (nhds (0 : SixNodeFourLineParameter))
        (nhds (insert 0)) := hinsertC.continuousAt.tendsto
    rw [hinsert₀] at ht
    exact ht
  have hADc : Continuous insertAD := by fun_prop
  have hACc : Continuous insertAC := by fun_prop
  have hBDc : Continuous insertBD := by fun_prop
  have hBCc : Continuous insertBC := by fun_prop
  have hADT : Tendsto insertAD (nhds 0) (nhds 0) :=
    insertionData insertAD (by rfl) hADc
  have hACT : Tendsto insertAC (nhds 0) (nhds 0) :=
    insertionData insertAC (by rfl) hACc
  have hBDT : Tendsto insertBD (nhds 0) (nhds 0) :=
    insertionData insertBD (by rfl) hBDc
  have hBCT : Tendsto insertBC (nhds 0) (nhds 0) :=
    insertionData insertBC (by rfl) hBCc
  have hzeroAD : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
      z (phi (insertAD kt)) = 0 ∧ s (phi (insertAD kt)) = 0 := by
    have hline := d.eventually_twoFaceFourLineAD_currentMovingNormals_zero
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
        hdetNext hfixed hPzero hself
    filter_upwards [hline] with kt hkt
    simpa only [z, s, phi, rawPhi, swap, Function.comp_apply, insertAD,
      twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointUpperRawColonPack] using hkt.symm
  have hzeroAC : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
      z (phi (insertAC kt)) = 0 ∧ s (phi (insertAC kt)) = 0 := by
    have hline := d.eventually_twoFaceFourLineAC_currentMovingNormals_zero
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
        hdetNext hfixed hPzero hself
    filter_upwards [hline] with kt hkt
    simpa only [z, s, phi, rawPhi, swap, Function.comp_apply, insertAC,
      twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointUpperRawColonPack] using hkt.symm
  have hzeroBD : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
      z (phi (insertBD kt)) = 0 ∧ s (phi (insertBD kt)) = 0 := by
    have hline := d.eventually_twoFaceFourLineBD_currentMovingNormals_zero
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
        hdetNext hfixed hPzero hself
    filter_upwards [hline] with kt hkt
    simpa only [z, s, phi, rawPhi, swap, Function.comp_apply, insertBD,
      twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointUpperRawColonPack] using hkt.symm
  have hzeroBC : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
      z (phi (insertBC kt)) = 0 ∧ s (phi (insertBC kt)) = 0 := by
    have hline := d.eventually_twoFaceFourLineBC_currentMovingNormals_zero
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
        hdetNext hfixed hPzero hself
    filter_upwards [hline] with kt hkt
    simpa only [z, s, phi, rawPhi, swap, Function.comp_apply, insertBC,
      twoFaceLowerRawFourLineChart,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointUpperRawColonPack] using hkt.symm
  obtain ⟨hn₀₀, hn₀₁, hn₁₀, hn₁₁⟩ :=
    twoFaceFourLineAmplitude_normalization
  have makeJets
      (insert : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource)
      (hinsertT : Tendsto insert (nhds 0) (nhds 0))
      (hinsertC : Continuous insert)
      (hzero : ∀ᶠ kt in nhds 0,
        z (phi (insert kt)) = 0 ∧ s (phi (insert kt)) = 0)
      (hampInsert₀ : ∀ᶠ kt in nhds 0,
        (phi (insert kt)).1.2 = twoFaceFourLineAmplitudeOne kt)
      (hampInsert₁ : ∀ᶠ kt in nhds 0,
        (phi (insert kt)).2 = twoFaceFourLineAmplitudeZero kt) :
      ∀ᶠ kt in nhds 0,
        (f ∘ phi) (insert kt) = 0 ∧
          fderiv ℝ (f ∘ phi) (insert kt) = 0 :=
    eventually_fourLinePullback_zeroJets_of_two_puncturedAmplitudes
      phi f z s hphi hphi₀
        ((hf.contDiffAt : ContDiffAt ℝ ⊤ f 0).of_le (by norm_num)) hcorner
        insert hinsertT hinsertC hzero
          twoFaceFourLineAmplitudeOne twoFaceFourLineAmplitudeZero
            twoFaceFourLineAmplitudeOneDirection
              twoFaceFourLineAmplitudeZeroDirection
                hn₁₁ hn₁₀ hn₀₁ hn₀₀ hampInsert₀ hampInsert₁
  have amplitudeData
      (insert : SixNodeFourLineParameter → SixNodeCubicGcdFourLineSource)
      (hinsertT : Tendsto insert (nhds 0) (nhds 0))
      (hcoord₀ : ∀ kt, (insert kt).1.1.1 0 = kt.1 0)
      (hcoord₁ : ∀ kt, (insert kt).1.1.1 1 = kt.1 1) :
      (∀ᶠ kt in nhds 0,
        (phi (insert kt)).1.2 = twoFaceFourLineAmplitudeOne kt) ∧
      (∀ᶠ kt in nhds 0,
        (phi (insert kt)).2 = twoFaceFourLineAmplitudeZero kt) := by
    constructor
    · filter_upwards [hinsertT.eventually hamp₀] with kt hk
      rw [hcoord₁] at hk
      simpa [twoFaceFourLineAmplitudeOne] using hk
    · filter_upwards [hinsertT.eventually hamp₁] with kt hk
      rw [hcoord₀] at hk
      simpa [twoFaceFourLineAmplitudeZero] using hk
  obtain ⟨hampAD₀, hampAD₁⟩ := amplitudeData insertAD hADT
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hampAC₀, hampAC₁⟩ := amplitudeData insertAC hACT
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hampBD₀, hampBD₁⟩ := amplitudeData insertBD hBDT
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hampBC₀, hampBC₁⟩ := amplitudeData insertBC hBCT
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hjetAD := makeJets insertAD hADT hADc hzeroAD hampAD₀ hampAD₁
  have hjetAC := makeJets insertAC hACT hACc hzeroAC hampAC₀ hampAC₁
  have hjetBD := makeJets insertBD hBDT hBDc hzeroBD hampBD₀ hampBD₁
  have hjetBC := makeJets insertBC hBCT hBCc hzeroBC hampBC₀ hampBC₁
  let F : SixNodeCubicGcdFourLineSource → ℝ := f ∘ phi
  have hFA : AnalyticAt ℝ F 0 := by
    exact AnalyticAt.comp_of_eq hf hphiA hphi₀
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hsourceSquare⟩ :=
    exists_analyticAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) hFA
        (hjetAD.mono fun _ h ↦ h.1) (hjetAD.mono fun _ h ↦ h.2)
        (hjetAC.mono fun _ h ↦ h.1) (hjetAC.mono fun _ h ↦ h.2)
        (hjetBD.mono fun _ h ↦ h.1) (hjetBD.mono fun _ h ↦ h.2)
        (hjetBC.mono fun _ h ↦ h.1) (hjetBC.mono fun _ h ↦ h.2)
  obtain ⟨coeff, hcoeff⟩ :=
    d.nonempty_analyticTwoFaceFourLineCurrentNormalCoefficientData_determinant_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  obtain ⟨primaryLower, primaryUpper, oppositeLower, oppositeUpper,
      hprimaryLower, hprimaryUpper, hoppositeLower, hoppositeUpper,
      hprimaryEq, hoppositeEq⟩ :=
    coeff.exists_reverse_generator_change hcoeff
  have hprimaryEq' : ∀ᶠ x in nhds 0,
      sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator x =
        primaryUpper x * (z ∘ phi) x +
          primaryLower x * (s ∘ phi) x := by
    filter_upwards [hprimaryEq] with x hx
    simp only [z, s, phi, rawPhi, swap, Function.comp_apply,
      twoFaceLowerRawFourLineChart,
      twoFaceFourLineCurrentLowerNormal,
      twoFaceFourLineCurrentUpperNormal,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointUpperRawColonPack] at hx ⊢
    rw [hx]
    ring
  have hoppositeEq' : ∀ᶠ x in nhds 0,
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator x =
        oppositeUpper x * (z ∘ phi) x +
          oppositeLower x * (s ∘ phi) x := by
    filter_upwards [hoppositeEq] with x hx
    simp only [z, s, phi, rawPhi, swap, Function.comp_apply,
      twoFaceLowerRawFourLineChart,
      twoFaceFourLineCurrentLowerNormal,
      twoFaceFourLineCurrentUpperNormal,
      sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointUpperRawColonPack] at hx ⊢
    rw [hx]
    ring
  obtain ⟨quad', cross', opposite', hquad', hcross', hopposite',
      hsourceSquare'⟩ :=
    exists_analyticAt_pair_sq_decomposition_of_reverse_generator_change
      hquad hcross hopposite hprimaryUpper hprimaryLower hoppositeUpper
        hoppositeLower hsourceSquare hprimaryEq' hoppositeEq'
  have hsourceMembership : AnalyticPairSquareMembershipAt
      F (z ∘ phi) (s ∘ phi) 0 :=
    analyticPairSquareMembershipAt_of_explicit hFA
      (AnalyticAt.comp_of_eq hz hphiA hphi₀)
      (AnalyticAt.comp_of_eq hs hphiA hphi₀)
        hquad' hcross' hopposite' hsourceSquare'
  have hrawPsiA : AnalyticAt ℝ rawPsi 0 :=
    d.twoFaceLowerRawFourLineChartInverse_analyticAt hr₀r₁ hr₀r₂ hr₁r₂
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hrawPsi₀ : rawPsi 0 = 0 :=
    d.twoFaceLowerRawFourLineChartInverse_zero hr₀r₁ hr₀r₂ hr₁r₂
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hpsi : AnalyticAt ℝ psi 0 := by
    exact AnalyticAt.comp_of_eq hrawPsiA hswapA hswap₀
  have hpsi₀ : psi 0 = 0 := by
    simp only [psi, Function.comp_apply, hswap₀, hrawPsi₀]
  have hswapT : Tendsto swap (nhds 0) (nhds 0) := by
    simpa only [hswap₀] using hswapA.continuousAt.tendsto
  have hrawRight := hswapT.eventually
    (d.eventually_twoFaceLowerRawFourLineChart_rightInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed)
  have hright : ∀ᶠ p : Raw in nhds 0, phi (psi p) = p := by
    filter_upwards [hrawRight] with p hp
    simpa only [phi, psi, rawPhi, rawPsi, swap, Function.comp_apply,
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_involutive] using
        congrArg (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
          (gamma := gamma) (beta := beta)) hp
  exact hsourceMembership.of_analyticLocalRightInverse
    hpsi hpsi₀ hright hf hz hs

end SixNodeCubicGcdSplitRootData

end

end ProofProject
