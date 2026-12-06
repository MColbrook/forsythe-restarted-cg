module

public import ProofProject.PuncturedLinearAmplitudeExtension
public import ProofProject.SixNodeOneFaceCubicGcdFourLineActual
public import ProofProject.SixNodeOneFaceCubicGcdFixedForwardConditional
public import ProofProject.SixNodeOneFaceRootOuterRegularizedJet
public import ProofProject.SixNodeOneFaceRetainedRootNormalizedJet
public import ProofProject.FourLineAllBranchSquareDivision
public import ProofProject.AnalyticFourLineSquareDivision
public import ProofProject.SixNodeEndpointRegularizedPrincipalAnalytic
public import ProofProject.SixNodeOneFaceCubicGcdFourLineAnalyticChart

@[expose] public section


/-!
# Actual-primary ordinary squares at a one-face self-dual collision

The signed four-line chart keeps the missing amplitude as a source
coordinate. The deleted-root regularized jet is known away from its zero
hyperplane; continuity extends it across that hyperplane on each of the four
allocation lines. The retained-root jet already holds on the whole
corner. Four-line Hadamard division then gives the ordinary squares needed
for the actual-primary colons.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The signed four-line chart preserves its amplitude coordinate. -/
theorem eventually_oneFaceFourLineChart_snd_eq_passiveAmplitude
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 = x.1.1.1 1 := by
  have hcoord := d.eventually_oneFacePKSignedCoordinateMap_oneFaceRootKChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hto : Tendsto sixNodeOneFaceCubicGcdFourLineToRootK
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt sixNodeOneFaceCubicGcdFourLineToRootK
        (0 : SixNodeCubicGcdFourLineSource) :=
      (contDiff_sixNodeOneFaceCubicGcdFourLineToRootK 1).continuous.continuousAt
    have ht := hc.tendsto
    rw [sixNodeOneFaceCubicGcdFourLineToRootK_zero] at ht
    exact ht
  have hpull := hto.eventually hcoord
  filter_upwards [hpull] with x hx
  have hsnd := congrArg Prod.snd hx
  simpa only [oneFaceFourLineChart, oneFaceRootKStateMap,
    sixNodeOneFacePKSignedCoordinateMap,
    sixNodeOneFaceCubicGcdFourLineToRootK] using hsnd

/-- Pull a punctured one-face zero jet back to an allocation line and extend
it through the single missing-amplitude hyperplane. -/
private theorem eventually_fourLinePullback_zeroJets_of_puncturedAmplitude
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {alpha : Fin 6}
    (phi : SixNodeCubicGcdFourLineSource →
      SixNodeOneFaceWeightChartSpace alpha)
    (f z s : SixNodeOneFaceWeightChartSpace alpha → ℝ)
    (hphi : ContDiffAt ℝ 3 phi 0)
    (hphi₀ : phi 0 = sixNodeOneFaceWeightChartOrigin alpha)
    (hf : ContDiffAt ℝ 3 f (sixNodeOneFaceWeightChartOrigin alpha))
    (hcorner : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0)
    (insert : A → SixNodeCubicGcdFourLineSource)
    (hinsert : Tendsto insert (nhds 0) (nhds 0))
    (hinsertContinuous : Continuous insert)
    (hzero : ∀ᶠ a in nhds 0,
      z (phi (insert a)) = 0 ∧ s (phi (insert a)) = 0)
    (amp : A →L[ℝ] ℝ) (e : A) (he : amp e = 1)
    (hamp : ∀ᶠ a in nhds 0, (phi (insert a)).2 = amp a) :
    ∀ᶠ a in nhds 0,
      (f ∘ phi) (insert a) = 0 ∧
        fderiv ℝ (f ∘ phi) (insert a) = 0 := by
  let F : SixNodeCubicGcdFourLineSource → ℝ := f ∘ phi
  have hF : ContDiffAt ℝ 3 F 0 := by
    have hout : ContDiffAt ℝ 3 f (phi 0) := by
      simpa only [hphi₀] using hf
    exact hout.comp 0 hphi
  have hphiT : Tendsto phi (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
    simpa only [hphi₀] using hphi.continuousAt.tendsto
  have hphiAlongT : Tendsto (fun a ↦ phi (insert a)) (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) :=
    hphiT.comp hinsert
  have hcornerAlong := hphiAlongT.eventually hcorner
  have hfLocal : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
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
  have hpunctured : ∀ᶠ a in nhds 0, amp a ≠ 0 → G a = 0 := by
    filter_upwards [hcornerAlong, hfAlong, hphiAlong, hzero, hamp] with
        a hc hfd hpd hz hs
    intro ha
    obtain ⟨hfzero, hfderiv⟩ := hc hz.1 hz.2 (hs.symm ▸ ha)
    have hcomp := hfd.hasFDerivAt.comp (insert a) hpd.hasFDerivAt
    have hFderiv : fderiv ℝ F (insert a) = 0 := by
      rw [hcomp.fderiv, hfderiv]
      exact ContinuousLinearMap.zero_comp _
    apply Prod.ext
    · exact hfzero
    · exact hFderiv
  have hFlocal : ∀ᶠ x in nhds 0, ContDiffAt ℝ 2 F x :=
    (hF.of_le (by norm_num)).eventually (by norm_num)
  have hFlocalAlong := hinsert.eventually hFlocal
  have hG : ∀ᶠ a in nhds 0, ContinuousAt G a := by
    filter_upwards [hFlocalAlong] with a hFa
    exact (hFa.continuousAt.comp hinsertContinuous.continuousAt).prodMk
      ((hFa.continuousAt_fderiv (by norm_num)).comp
        hinsertContinuous.continuousAt)
  have hGzero :=
    eventually_eq_zero_of_eventually_eq_zero_of_linear_punctured
      G amp e he hG hpunctured
  exact hGzero.mono fun a ha ↦ by
    exact Prod.ext_iff.mp ha

/-- The upper retained-root remainder is analytic at a lower-deleted base. -/
private theorem lowerDeleted_upperRetainedRemainder_analyticAt
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0) :
    AnalyticAt ℝ (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      sixNodeOneFaceUpperRootGapNormalizedIncrement lam base alpha pivot p -
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p *
          sixNodeOneFaceUpperRootRegularizedPrincipal
            lam base alpha pivot p)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  have hq : AnalyticAt ℝ
      (sixNodeOneFaceUpperRootGapNormalizedIncrement
        lam base alpha pivot) origin :=
    (analyticAt_sixNodeOneFaceUpperRootGapNormalizedIncrement
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext
      henergyNext hfixed hK horder hupperGap)
  have hz : AnalyticAt ℝ
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) origin :=
    (analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext
      henergyNext hK horder).2
  have hW : AnalyticAt ℝ
      (sixNodeOneFaceWeight base alpha pivot) origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  obtain ⟨hrho, hsigma⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  have hroots := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : AnalyticAt ℝ (fun p ↦
      (sixNodeOneFaceWeight base alpha pivot p,
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p,
          sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p))) origin :=
    hW.prod (hrho.prod hsigma)
  have hstate₀ :
      (sixNodeOneFaceWeight base alpha pivot origin,
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin,
          sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin)) =
        (base, (lam alpha, sigma₀)) := by
    exact Prod.ext (sixNodeOneFaceWeight_origin base alpha pivot)
      (Prod.ext hroots.1 hroots.2)
  have hL : AnalyticAt ℝ
      (sixNodeOneFaceUpperRootRegularizedPrincipal
        lam base alpha pivot) origin := by
    have hout := analyticAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    have hout' : AnalyticAt ℝ
        (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
          sixNodeUpperRootRegularizedPrincipalCoefficient
            lam p.1 p.2.1 p.2.2)
        (sixNodeOneFaceWeight base alpha pivot origin,
          (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin,
            sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin)) := by
      rw [hstate₀]
      exact hout
    have hcomp : AnalyticAt ℝ
        ((fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
            sixNodeUpperRootRegularizedPrincipalCoefficient
              lam p.1 p.2.1 p.2.2) ∘
          fun p ↦
            (sixNodeOneFaceWeight base alpha pivot p,
              (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p,
                sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)))
          origin :=
      AnalyticAt.comp
        (f := fun p ↦
          (sixNodeOneFaceWeight base alpha pivot p,
            (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p,
              sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)))
        hout' hstate
    change AnalyticAt ℝ (fun p ↦
      sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight base alpha pivot p)
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)) origin
    simpa only [Function.comp_def] using hcomp
  exact hq.sub (hz.mul hL)

/-- At a lower-deleted self-dual one-face point, the deleted lower-root
remainder and retained upper-root remainder both lie in the ordinary square
of the four-line complete-intersection ideal. -/
theorem exists_oneFaceLowerDeletedFourLineActualPrimary_pair_sq_decompositions
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀)
    (hsigma : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ( ∃ lowerQuad lowerCross lowerOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
      ContDiffAt ℝ 0 lowerQuad 0 ∧
      ContDiffAt ℝ 0 lowerCross 0 ∧
      ContDiffAt ℝ 0 lowerOpposite 0 ∧
      ∀ᶠ x in nhds 0,
        sixNodeOneFaceLowerRootRegularizedRemainder lam base alpha pivot
            (d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
              hdet henergyPos.ne' hfixed x) =
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x ^ 2 * lowerQuad x +
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x *
              sixNodeOneFaceCubicGcdFourLineOppositeGenerator x * lowerCross x +
          sixNodeOneFaceCubicGcdFourLineOppositeGenerator x ^ 2 *
            lowerOpposite x) ∧
    ( ∃ upperQuad upperCross upperOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
      AnalyticAt ℝ upperQuad 0 ∧
      AnalyticAt ℝ upperCross 0 ∧
      AnalyticAt ℝ upperOpposite 0 ∧
      ∀ᶠ x in nhds 0,
        (sixNodeOneFaceUpperRootGapNormalizedIncrement lam base alpha pivot
            (d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
              hdet henergyPos.ne' hfixed x) -
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
              (d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
                hdet henergyPos.ne' hfixed x) *
            sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot
              (d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
                hdet henergyPos.ne' hfixed x)) =
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x ^ 2 * upperQuad x +
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x *
              sixNodeOneFaceCubicGcdFourLineOppositeGenerator x * upperCross x +
          sixNodeOneFaceCubicGcdFourLineOppositeGenerator x ^ 2 *
            upperOpposite x) := by
  let phi : SixNodeCubicGcdFourLineSource →
      SixNodeOneFaceWeightChartSpace alpha :=
    d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
      hdet henergyPos.ne' hfixed
  let lower : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceLowerRootRegularizedRemainder lam base alpha pivot
  let upper : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeOneFaceUpperRootGapNormalizedIncrement lam base alpha pivot p -
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p *
        sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot p
  let z : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  have hphi : ContDiffAt ℝ 3 phi 0 :=
    (d.oneFaceFourLineChart_contDiffAt_twelve hord.injective hap
      hbaseAlpha hsum hdet henergyPos.ne' hfixed).of_le (by norm_num)
  have hphiNine : ContDiffAt ℝ 9 phi 0 :=
    (d.oneFaceFourLineChart_contDiffAt_twelve hord.injective hap
      hbaseAlpha hsum hdet henergyPos.ne' hfixed).of_le (by norm_num)
  have hphiA : AnalyticAt ℝ phi 0 :=
    d.oneFaceFourLineChart_analyticAt hord.injective hap hbaseAlpha hsum
      hdet henergyPos.ne' hfixed
  have hphi₀ : phi 0 = sixNodeOneFaceWeightChartOrigin alpha :=
    d.oneFaceFourLineChart_zero hord.injective hap hbaseAlpha hsum hdet
      henergyPos.ne' hfixed
  have hlower : ContDiffAt ℝ 9 lower
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    exact (contDiffAt_sixNodeOneFaceLowerRootRegularizedRemainder
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos
        hdetNext henergyNext hfixed hP hK horder hsigma).of_le (by norm_num)
  have hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma).ne'
  have hupperA : AnalyticAt ℝ upper
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    exact lowerDeleted_upperRetainedRemainder_analyticAt
      hord hdet henergyPos.ne' hdetNext henergyNext hfixed hK horder
        hupperGap
  have hupper : ContDiffAt ℝ 9 upper
      (sixNodeOneFaceWeightChartOrigin alpha) :=
    hupperA.contDiffAt.of_le
      (show (9 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hlowerCorner : ∀ᶠ p in nhds
      (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        lower p = 0 ∧ fderiv ℝ lower p = 0 := by
    simpa only [lower, z, s] using
      eventually_sixNodeOneFaceLowerRootRegularizedRemainder_punctured_jet
        (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
          hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
            hK horder hsigma
  have hupperCornerRaw :=
    eventually_sixNodeOneFaceUpperRootGapNormalizedRemainder_corner_jet
      (alpha := alpha) (pivot := pivot) hord.injective hap hbaseAlpha hsum
        hdet henergyPos.ne' hdetNext henergyNext hfixed hK horder hupperGap
  have hupperCorner : ∀ᶠ p in nhds
      (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        upper p = 0 ∧ fderiv ℝ upper p = 0 := by
    filter_upwards [hupperCornerRaw] with p hp
    intro hz hs _
    exact hp hs hz
  let insertAC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, kt.2), 0), kt.2)
  let insertAD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, 0), kt.2), kt.2)
  let insertBD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, 0), kt.2), 0)
  let insertBC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, kt.2), 0), 0)
  have hinsertAC : Tendsto insertAC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAC 0 := by dsimp only [insertAC]; fun_prop
    have ht := h.tendsto
    rw [show insertAC 0 = 0 by ext <;> simp [insertAC]] at ht
    exact ht
  have hinsertAD : Tendsto insertAD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAD 0 := by dsimp only [insertAD]; fun_prop
    have ht := h.tendsto
    rw [show insertAD 0 = 0 by ext <;> simp [insertAD]] at ht
    exact ht
  have hinsertBD : Tendsto insertBD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBD 0 := by dsimp only [insertBD]; fun_prop
    have ht := h.tendsto
    rw [show insertBD 0 = 0 by ext <;> simp [insertBD]] at ht
    exact ht
  have hinsertBC : Tendsto insertBC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBC 0 := by dsimp only [insertBC]; fun_prop
    have ht := h.tendsto
    rw [show insertBC 0 = 0 by ext <;> simp [insertBC]] at ht
    exact ht
  have hinsertACContinuous : Continuous insertAC := by
    dsimp only [insertAC]
    fun_prop
  have hinsertADContinuous : Continuous insertAD := by
    dsimp only [insertAD]
    fun_prop
  have hinsertBDContinuous : Continuous insertBD := by
    dsimp only [insertBD]
    fun_prop
  have hinsertBCContinuous : Continuous insertBC := by
    dsimp only [insertBC]
    fun_prop
  have hnormalAC := d.eventually_oneFaceFourLineAC_factorNormal_zero
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hdetNext hfixed
      hPzero hself
  have hnormalAD := d.eventually_oneFaceFourLineAD_factorNormal_zero
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hdetNext hfixed
      hPzero hself
  have hnormalBD := d.eventually_oneFaceFourLineBD_factorNormal_zero
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hdetNext hfixed
      hPzero hself
  have hnormalBC := d.eventually_oneFaceFourLineBC_factorNormal_zero
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hdetNext hfixed
      hPzero hself
  have hampPhi := d.eventually_oneFaceFourLineChart_snd_eq_passiveAmplitude
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hfixed
  let amp : ((Fin 2 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
  let e : ((Fin 2 → ℝ) × ℝ) := (![0, 1], 0)
  have he : amp e = 1 := by simp [amp, e]
  have makeZero {insert : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource}
      (hnormal : ∀ᶠ a in nhds 0,
        sixNodeExplicitFactorNormal lam
          (sixNodeOneFaceWeight base alpha pivot (phi (insert a))) = 0) :
      ∀ᶠ a in nhds 0, z (phi (insert a)) = 0 ∧
        s (phi (insert a)) = 0 := by
    filter_upwards [hnormal] with a hn
    constructor <;> simp [z, s, sixNodeOneFaceCurrentLowerMovingNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, hn]
  have makeAmp {insert : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource}
      (hi : ∀ a, (insert a).1.1.1 1 = amp a)
      (hinsert : Tendsto insert (nhds 0) (nhds 0)) :
      ∀ᶠ a in nhds 0, (phi (insert a)).2 = amp a := by
    have hpull := hinsert.eventually hampPhi
    filter_upwards [hpull] with a ha
    exact ha.trans (hi a)
  have hzeroAC := makeZero (by simpa only [phi, insertAC] using hnormalAC)
  have hzeroAD := makeZero (by simpa only [phi, insertAD] using hnormalAD)
  have hzeroBD := makeZero (by simpa only [phi, insertBD] using hnormalBD)
  have hzeroBC := makeZero (by simpa only [phi, insertBC] using hnormalBC)
  have hampAC := makeAmp (insert := insertAC) (by intro a; rfl) hinsertAC
  have hampAD := makeAmp (insert := insertAD) (by intro a; rfl) hinsertAD
  have hampBD := makeAmp (insert := insertBD) (by intro a; rfl) hinsertBD
  have hampBC := makeAmp (insert := insertBC) (by intro a; rfl) hinsertBC
  have lowerJets {insert : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource}
      (hi : Tendsto insert (nhds 0) (nhds 0))
      (hic : Continuous insert)
      (hz : ∀ᶠ a in nhds 0, z (phi (insert a)) = 0 ∧
        s (phi (insert a)) = 0)
      (ha : ∀ᶠ a in nhds 0, (phi (insert a)).2 = amp a) :
      ∀ᶠ a in nhds 0,
        (lower ∘ phi) (insert a) = 0 ∧
          fderiv ℝ (lower ∘ phi) (insert a) = 0 :=
    eventually_fourLinePullback_zeroJets_of_puncturedAmplitude
      phi lower z s hphi hphi₀ (hlower.of_le (by norm_num)) hlowerCorner
        insert hi hic hz amp e he ha
  have upperJets {insert : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource}
      (hi : Tendsto insert (nhds 0) (nhds 0))
      (hic : Continuous insert)
      (hz : ∀ᶠ a in nhds 0, z (phi (insert a)) = 0 ∧
        s (phi (insert a)) = 0)
      (ha : ∀ᶠ a in nhds 0, (phi (insert a)).2 = amp a) :
      ∀ᶠ a in nhds 0,
        (upper ∘ phi) (insert a) = 0 ∧
          fderiv ℝ (upper ∘ phi) (insert a) = 0 :=
    eventually_fourLinePullback_zeroJets_of_puncturedAmplitude
      phi upper z s hphi hphi₀ (hupper.of_le (by norm_num)) hupperCorner
        insert hi hic hz amp e he ha
  have hjetsLAC := lowerJets hinsertAC hinsertACContinuous hzeroAC hampAC
  have hjetsLAD := lowerJets hinsertAD hinsertADContinuous hzeroAD hampAD
  have hjetsLBD := lowerJets hinsertBD hinsertBDContinuous hzeroBD hampBD
  have hjetsLBC := lowerJets hinsertBC hinsertBCContinuous hzeroBC hampBC
  have hjetsUAC := upperJets hinsertAC hinsertACContinuous hzeroAC hampAC
  have hjetsUAD := upperJets hinsertAD hinsertADContinuous hzeroAD hampAD
  have hjetsUBD := upperJets hinsertBD hinsertBDContinuous hzeroBD hampBD
  have hjetsUBC := upperJets hinsertBC hinsertBCContinuous hzeroBC hampBC
  have hlowerSmooth : ContDiffAt ℝ 9 (lower ∘ phi) 0 :=
    by
      have hout : ContDiffAt ℝ 9 lower (phi 0) := by
        rw [hphi₀]
        exact hlower
      exact hout.comp 0 hphiNine
  have hupperSmooth : AnalyticAt ℝ (upper ∘ phi) 0 := by
    have hout : AnalyticAt ℝ upper (phi 0) := by
      rw [hphi₀]
      exact hupperA
    exact hout.comp hphiA
  have hparameterZero : ((0 : Fin 2 → ℝ), (0 : ℝ)) =
      (0 : (Fin 2 → ℝ) × ℝ) := rfl
  obtain ⟨lowerQuad, lowerCross, lowerOpposite,
      hlowerQuad, hlowerCross, hlowerOpposite, hlowerDecomp⟩ :=
    exists_contDiffAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) (p₀ := 0) hlowerSmooth
      (by simpa only [insertAD, hparameterZero] using hjetsLAD.mono fun _ h ↦ h.1)
      (by simpa only [insertAD, hparameterZero] using hjetsLAD.mono fun _ h ↦ h.2)
      (by simpa only [insertAC, hparameterZero] using hjetsLAC.mono fun _ h ↦ h.1)
      (by simpa only [insertAC, hparameterZero] using hjetsLAC.mono fun _ h ↦ h.2)
      (by simpa only [insertBD, hparameterZero] using hjetsLBD.mono fun _ h ↦ h.1)
      (by simpa only [insertBD, hparameterZero] using hjetsLBD.mono fun _ h ↦ h.2)
      (by simpa only [insertBC, hparameterZero] using hjetsLBC.mono fun _ h ↦ h.1)
      (by simpa only [insertBC, hparameterZero] using hjetsLBC.mono fun _ h ↦ h.2)
  obtain ⟨upperQuad, upperCross, upperOpposite,
      hupperQuad, hupperCross, hupperOpposite, hupperDecomp⟩ :=
    exists_analyticAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) hupperSmooth
      (by simpa only [insertAD, hparameterZero] using hjetsUAD.mono fun _ h ↦ h.1)
      (by simpa only [insertAD, hparameterZero] using hjetsUAD.mono fun _ h ↦ h.2)
      (by simpa only [insertAC, hparameterZero] using hjetsUAC.mono fun _ h ↦ h.1)
      (by simpa only [insertAC, hparameterZero] using hjetsUAC.mono fun _ h ↦ h.2)
      (by simpa only [insertBD, hparameterZero] using hjetsUBD.mono fun _ h ↦ h.1)
      (by simpa only [insertBD, hparameterZero] using hjetsUBD.mono fun _ h ↦ h.2)
      (by simpa only [insertBC, hparameterZero] using hjetsUBC.mono fun _ h ↦ h.1)
      (by simpa only [insertBC, hparameterZero] using hjetsUBC.mono fun _ h ↦ h.2)
  refine ⟨⟨lowerQuad, lowerCross, lowerOpposite, hlowerQuad,
      hlowerCross, hlowerOpposite, ?_⟩,
    ⟨upperQuad, upperCross, upperOpposite, hupperQuad,
      hupperCross, hupperOpposite, ?_⟩⟩
  · change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
      nhds (((0, 0), 0), 0), _
    simpa only [lower, phi, Function.comp_apply,
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hlowerDecomp
  · change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
      nhds (0 : SixNodeCubicGcdFourLineSource), _
    simpa only [upper, phi, Function.comp_apply,
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hupperDecomp

/-- The lower retained-root remainder is analytic at an upper-deleted base. -/
private theorem upperDeleted_lowerRetainedRemainder_analyticAt
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0) :
    AnalyticAt ℝ (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      sixNodeOneFaceLowerRootGapNormalizedIncrement lam base alpha pivot p -
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p *
          sixNodeOneFaceLowerRootRegularizedPrincipal
            lam base alpha pivot p)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  have hq : AnalyticAt ℝ
      (sixNodeOneFaceLowerRootGapNormalizedIncrement
        lam base alpha pivot) origin :=
    (analyticAt_sixNodeOneFaceLowerRootGapNormalizedIncrement
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext
        henergyNext hfixed hK horder hlowerGap)
  have hz : AnalyticAt ℝ
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot) origin :=
    (analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext
        henergyNext hK horder).1
  have hW : AnalyticAt ℝ
      (sixNodeOneFaceWeight base alpha pivot) origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  obtain ⟨hrho, hsigma⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  have hroots := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate : AnalyticAt ℝ (fun p ↦
      (sixNodeOneFaceWeight base alpha pivot p,
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p,
          sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p))) origin :=
    hW.prod (hrho.prod hsigma)
  have hstate₀ :
      (sixNodeOneFaceWeight base alpha pivot origin,
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin,
          sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin)) =
        (base, (rho₀, lam alpha)) := by
    exact Prod.ext (sixNodeOneFaceWeight_origin base alpha pivot)
      (Prod.ext hroots.1 hroots.2)
  have hL : AnalyticAt ℝ
      (sixNodeOneFaceLowerRootRegularizedPrincipal
        lam base alpha pivot) origin := by
    have hout := analyticAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    have hout' : AnalyticAt ℝ
        (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
          sixNodeLowerRootRegularizedPrincipalCoefficient
            lam p.1 p.2.1 p.2.2)
        (sixNodeOneFaceWeight base alpha pivot origin,
          (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin,
            sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin)) := by
      rw [hstate₀]
      exact hout
    have hcomp : AnalyticAt ℝ
        ((fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
            sixNodeLowerRootRegularizedPrincipalCoefficient
              lam p.1 p.2.1 p.2.2) ∘
          fun p ↦
            (sixNodeOneFaceWeight base alpha pivot p,
              (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p,
                sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)))
          origin :=
      AnalyticAt.comp
        (f := fun p ↦
          (sixNodeOneFaceWeight base alpha pivot p,
            (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p,
              sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)))
        hout' hstate
    change AnalyticAt ℝ (fun p ↦
      sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (sixNodeOneFaceWeight base alpha pivot p)
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)) origin
    simpa only [Function.comp_def] using hcomp
  exact hq.sub (hz.mul hL)

/-- Reflected upper-deleted one-face self-dual ordinary squares. -/
theorem exists_oneFaceUpperDeletedFourLineActualPrimary_pair_sq_decompositions
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha)
    (hrho : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ( ∃ lowerQuad lowerCross lowerOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
      AnalyticAt ℝ lowerQuad 0 ∧
      AnalyticAt ℝ lowerCross 0 ∧
      AnalyticAt ℝ lowerOpposite 0 ∧
      ∀ᶠ x in nhds 0,
        (sixNodeOneFaceLowerRootGapNormalizedIncrement lam base alpha pivot
            (d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
              hdet henergyPos.ne' hfixed x) -
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
              (d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
                hdet henergyPos.ne' hfixed x) *
            sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot
              (d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
                hdet henergyPos.ne' hfixed x)) =
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x ^ 2 * lowerQuad x +
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x *
              sixNodeOneFaceCubicGcdFourLineOppositeGenerator x * lowerCross x +
          sixNodeOneFaceCubicGcdFourLineOppositeGenerator x ^ 2 *
            lowerOpposite x) ∧
    ( ∃ upperQuad upperCross upperOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
      ContDiffAt ℝ 0 upperQuad 0 ∧
      ContDiffAt ℝ 0 upperCross 0 ∧
      ContDiffAt ℝ 0 upperOpposite 0 ∧
      ∀ᶠ x in nhds 0,
        sixNodeOneFaceUpperRootRegularizedRemainder lam base alpha pivot
            (d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
              hdet henergyPos.ne' hfixed x) =
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x ^ 2 * upperQuad x +
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x *
              sixNodeOneFaceCubicGcdFourLineOppositeGenerator x * upperCross x +
          sixNodeOneFaceCubicGcdFourLineOppositeGenerator x ^ 2 *
            upperOpposite x) := by
  let phi : SixNodeCubicGcdFourLineSource →
      SixNodeOneFaceWeightChartSpace alpha :=
    d.oneFaceFourLineChart hord.injective hap hbaseAlpha hsum
      hdet henergyPos.ne' hfixed
  let lower : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeOneFaceLowerRootGapNormalizedIncrement lam base alpha pivot p -
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p *
        sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot p
  let upper : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceUpperRootRegularizedRemainder lam base alpha pivot
  let z : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : SixNodeOneFaceWeightChartSpace alpha → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  have hphi : ContDiffAt ℝ 3 phi 0 :=
    (d.oneFaceFourLineChart_contDiffAt_twelve hord.injective hap
      hbaseAlpha hsum hdet henergyPos.ne' hfixed).of_le (by norm_num)
  have hphiNine : ContDiffAt ℝ 9 phi 0 :=
    (d.oneFaceFourLineChart_contDiffAt_twelve hord.injective hap
      hbaseAlpha hsum hdet henergyPos.ne' hfixed).of_le (by norm_num)
  have hphiA : AnalyticAt ℝ phi 0 :=
    d.oneFaceFourLineChart_analyticAt hord.injective hap hbaseAlpha hsum
      hdet henergyPos.ne' hfixed
  have hphi₀ : phi 0 = sixNodeOneFaceWeightChartOrigin alpha :=
    d.oneFaceFourLineChart_zero hord.injective hap hbaseAlpha hsum hdet
      henergyPos.ne' hfixed
  have hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho).ne'
  have hlowerA : AnalyticAt ℝ lower
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    exact upperDeleted_lowerRetainedRemainder_analyticAt
      hord hdet henergyPos.ne' hdetNext henergyNext hfixed hK horder
        hlowerGap
  have hlower : ContDiffAt ℝ 9 lower
      (sixNodeOneFaceWeightChartOrigin alpha) :=
    hlowerA.contDiffAt.of_le
      (show (9 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hupper : ContDiffAt ℝ 9 upper
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    exact (contDiffAt_sixNodeOneFaceUpperRootRegularizedRemainder
      (alpha := alpha) (pivot := pivot) hord halpha hdet henergyPos
        hdetNext henergyNext hfixed hP hK horder hrho).of_le (by norm_num)
  have hlowerCornerRaw :=
    eventually_sixNodeOneFaceLowerRootGapNormalizedRemainder_corner_jet
      (alpha := alpha) (pivot := pivot) hord.injective hsum hdet
        henergyPos.ne' hdetNext henergyNext hfixed hK horder hlowerGap
  have hlowerCorner : ∀ᶠ p in nhds
      (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        lower p = 0 ∧ fderiv ℝ lower p = 0 := by
    filter_upwards [hlowerCornerRaw] with p hp
    intro hz hs _
    exact hp hz hs
  have hupperCorner : ∀ᶠ p in nhds
      (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 → p.2 ≠ 0 →
        upper p = 0 ∧ fderiv ℝ upper p = 0 := by
    have h :=
      eventually_sixNodeOneFaceUpperRootRegularizedRemainder_punctured_jet
        (alpha := alpha) (pivot := pivot) hord halpha hap hbaseAlpha
          hbaseRetained hsum hdet henergyPos hdetNext henergyNext hfixed hP
            hK horder hrho
    filter_upwards [h] with p hp
    intro hz hs ha
    exact hp hs hz ha
  let insertAC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, kt.2), 0), kt.2)
  let insertAD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, 0), kt.2), kt.2)
  let insertBD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, 0), kt.2), 0)
  let insertBC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, kt.2), 0), 0)
  have hinsertAC : Tendsto insertAC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAC 0 := by dsimp only [insertAC]; fun_prop
    have ht := h.tendsto
    rw [show insertAC 0 = 0 by ext <;> simp [insertAC]] at ht
    exact ht
  have hinsertAD : Tendsto insertAD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAD 0 := by dsimp only [insertAD]; fun_prop
    have ht := h.tendsto
    rw [show insertAD 0 = 0 by ext <;> simp [insertAD]] at ht
    exact ht
  have hinsertBD : Tendsto insertBD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBD 0 := by dsimp only [insertBD]; fun_prop
    have ht := h.tendsto
    rw [show insertBD 0 = 0 by ext <;> simp [insertBD]] at ht
    exact ht
  have hinsertBC : Tendsto insertBC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBC 0 := by dsimp only [insertBC]; fun_prop
    have ht := h.tendsto
    rw [show insertBC 0 = 0 by ext <;> simp [insertBC]] at ht
    exact ht
  have hinsertACContinuous : Continuous insertAC := by
    dsimp only [insertAC]
    fun_prop
  have hinsertADContinuous : Continuous insertAD := by
    dsimp only [insertAD]
    fun_prop
  have hinsertBDContinuous : Continuous insertBD := by
    dsimp only [insertBD]
    fun_prop
  have hinsertBCContinuous : Continuous insertBC := by
    dsimp only [insertBC]
    fun_prop
  have hnormalAC := d.eventually_oneFaceFourLineAC_factorNormal_zero
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hdetNext hfixed
      hPzero hself
  have hnormalAD := d.eventually_oneFaceFourLineAD_factorNormal_zero
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hdetNext hfixed
      hPzero hself
  have hnormalBD := d.eventually_oneFaceFourLineBD_factorNormal_zero
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hdetNext hfixed
      hPzero hself
  have hnormalBC := d.eventually_oneFaceFourLineBC_factorNormal_zero
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hdetNext hfixed
      hPzero hself
  have hampPhi := d.eventually_oneFaceFourLineChart_snd_eq_passiveAmplitude
    hord.injective hap hbaseAlpha hsum hdet henergyPos.ne' hfixed
  let amp : ((Fin 2 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)
  let e : ((Fin 2 → ℝ) × ℝ) := (![0, 1], 0)
  have he : amp e = 1 := by simp [amp, e]
  have makeZero {insert : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource}
      (hnormal : ∀ᶠ a in nhds 0,
        sixNodeExplicitFactorNormal lam
          (sixNodeOneFaceWeight base alpha pivot (phi (insert a))) = 0) :
      ∀ᶠ a in nhds 0, z (phi (insert a)) = 0 ∧
        s (phi (insert a)) = 0 := by
    filter_upwards [hnormal] with a hn
    constructor <;> simp [z, s, sixNodeOneFaceCurrentLowerMovingNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, hn]
  have makeAmp {insert : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource}
      (hi : ∀ a, (insert a).1.1.1 1 = amp a)
      (hinsert : Tendsto insert (nhds 0) (nhds 0)) :
      ∀ᶠ a in nhds 0, (phi (insert a)).2 = amp a := by
    have hpull := hinsert.eventually hampPhi
    filter_upwards [hpull] with a ha
    exact ha.trans (hi a)
  have hzeroAC := makeZero (by simpa only [phi, insertAC] using hnormalAC)
  have hzeroAD := makeZero (by simpa only [phi, insertAD] using hnormalAD)
  have hzeroBD := makeZero (by simpa only [phi, insertBD] using hnormalBD)
  have hzeroBC := makeZero (by simpa only [phi, insertBC] using hnormalBC)
  have hampAC := makeAmp (insert := insertAC) (by intro a; rfl) hinsertAC
  have hampAD := makeAmp (insert := insertAD) (by intro a; rfl) hinsertAD
  have hampBD := makeAmp (insert := insertBD) (by intro a; rfl) hinsertBD
  have hampBC := makeAmp (insert := insertBC) (by intro a; rfl) hinsertBC
  have lowerJets {insert : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource}
      (hi : Tendsto insert (nhds 0) (nhds 0))
      (hic : Continuous insert)
      (hz : ∀ᶠ a in nhds 0, z (phi (insert a)) = 0 ∧
        s (phi (insert a)) = 0)
      (ha : ∀ᶠ a in nhds 0, (phi (insert a)).2 = amp a) :
      ∀ᶠ a in nhds 0,
        (lower ∘ phi) (insert a) = 0 ∧
          fderiv ℝ (lower ∘ phi) (insert a) = 0 :=
    eventually_fourLinePullback_zeroJets_of_puncturedAmplitude
      phi lower z s hphi hphi₀ (hlower.of_le (by norm_num)) hlowerCorner
        insert hi hic hz amp e he ha
  have upperJets {insert : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource}
      (hi : Tendsto insert (nhds 0) (nhds 0))
      (hic : Continuous insert)
      (hz : ∀ᶠ a in nhds 0, z (phi (insert a)) = 0 ∧
        s (phi (insert a)) = 0)
      (ha : ∀ᶠ a in nhds 0, (phi (insert a)).2 = amp a) :
      ∀ᶠ a in nhds 0,
        (upper ∘ phi) (insert a) = 0 ∧
          fderiv ℝ (upper ∘ phi) (insert a) = 0 :=
    eventually_fourLinePullback_zeroJets_of_puncturedAmplitude
      phi upper z s hphi hphi₀ (hupper.of_le (by norm_num)) hupperCorner
        insert hi hic hz amp e he ha
  have hjetsLAC := lowerJets hinsertAC hinsertACContinuous hzeroAC hampAC
  have hjetsLAD := lowerJets hinsertAD hinsertADContinuous hzeroAD hampAD
  have hjetsLBD := lowerJets hinsertBD hinsertBDContinuous hzeroBD hampBD
  have hjetsLBC := lowerJets hinsertBC hinsertBCContinuous hzeroBC hampBC
  have hjetsUAC := upperJets hinsertAC hinsertACContinuous hzeroAC hampAC
  have hjetsUAD := upperJets hinsertAD hinsertADContinuous hzeroAD hampAD
  have hjetsUBD := upperJets hinsertBD hinsertBDContinuous hzeroBD hampBD
  have hjetsUBC := upperJets hinsertBC hinsertBCContinuous hzeroBC hampBC
  have hlowerSmooth : AnalyticAt ℝ (lower ∘ phi) 0 := by
    have hout : AnalyticAt ℝ lower (phi 0) := by
      rw [hphi₀]
      exact hlowerA
    exact hout.comp hphiA
  have hupperSmooth : ContDiffAt ℝ 9 (upper ∘ phi) 0 := by
    have hout : ContDiffAt ℝ 9 upper (phi 0) := by
      rw [hphi₀]
      exact hupper
    exact hout.comp 0 hphiNine
  have hparameterZero : ((0 : Fin 2 → ℝ), (0 : ℝ)) =
      (0 : (Fin 2 → ℝ) × ℝ) := rfl
  obtain ⟨lowerQuad, lowerCross, lowerOpposite,
      hlowerQuad, hlowerCross, hlowerOpposite, hlowerDecomp⟩ :=
    exists_analyticAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) hlowerSmooth
      (by simpa only [insertAD, hparameterZero] using hjetsLAD.mono fun _ h ↦ h.1)
      (by simpa only [insertAD, hparameterZero] using hjetsLAD.mono fun _ h ↦ h.2)
      (by simpa only [insertAC, hparameterZero] using hjetsLAC.mono fun _ h ↦ h.1)
      (by simpa only [insertAC, hparameterZero] using hjetsLAC.mono fun _ h ↦ h.2)
      (by simpa only [insertBD, hparameterZero] using hjetsLBD.mono fun _ h ↦ h.1)
      (by simpa only [insertBD, hparameterZero] using hjetsLBD.mono fun _ h ↦ h.2)
      (by simpa only [insertBC, hparameterZero] using hjetsLBC.mono fun _ h ↦ h.1)
      (by simpa only [insertBC, hparameterZero] using hjetsLBC.mono fun _ h ↦ h.2)
  obtain ⟨upperQuad, upperCross, upperOpposite,
      hupperQuad, hupperCross, hupperOpposite, hupperDecomp⟩ :=
    exists_contDiffAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) (p₀ := 0) hupperSmooth
      (by simpa only [insertAD, hparameterZero] using hjetsUAD.mono fun _ h ↦ h.1)
      (by simpa only [insertAD, hparameterZero] using hjetsUAD.mono fun _ h ↦ h.2)
      (by simpa only [insertAC, hparameterZero] using hjetsUAC.mono fun _ h ↦ h.1)
      (by simpa only [insertAC, hparameterZero] using hjetsUAC.mono fun _ h ↦ h.2)
      (by simpa only [insertBD, hparameterZero] using hjetsUBD.mono fun _ h ↦ h.1)
      (by simpa only [insertBD, hparameterZero] using hjetsUBD.mono fun _ h ↦ h.2)
      (by simpa only [insertBC, hparameterZero] using hjetsUBC.mono fun _ h ↦ h.1)
      (by simpa only [insertBC, hparameterZero] using hjetsUBC.mono fun _ h ↦ h.2)
  refine ⟨⟨lowerQuad, lowerCross, lowerOpposite, hlowerQuad,
      hlowerCross, hlowerOpposite, ?_⟩,
    ⟨upperQuad, upperCross, upperOpposite, hupperQuad,
      hupperCross, hupperOpposite, ?_⟩⟩
  · change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
      nhds (0 : SixNodeCubicGcdFourLineSource), _
    simpa only [lower, phi, Function.comp_apply,
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hlowerDecomp
  · change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
      nhds (((0, 0), 0), 0), _
    simpa only [upper, phi, Function.comp_apply,
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hupperDecomp

end SixNodeCubicGcdSplitRootData

end

end ProofProject
