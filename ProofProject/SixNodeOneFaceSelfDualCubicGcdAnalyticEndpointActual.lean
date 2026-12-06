module

public import ProofProject.SixNodeOneFaceCubicGcdAnalyticWeightSquare
public import ProofProject.SixNodeOneFaceCubicGcdFixedForwardEndpointPatterns
public import ProofProject.SixNodeOneFaceEndpointIncidence
public import ProofProject.SixNodeOneFaceSelfDualAllocation
public import ProofProject.SixNodeOneFaceEndpointFixedForward
public import ProofProject.SixNodeOneFaceQuadraticGcdFixedForward
public import ProofProject.AnalyticPairIdealChartTransport
public import ProofProject.SixNodeCompletionOneFaceFixedForward
public import ProofProject.SixNodeCompletionLimitSigns
public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceGeometry
public import ProofProject.AnalyticFourLineMonicQuadraticDivisionBoundary

@[expose] public section


/-!
# Direct analytic closure of the one-face self-dual cubic-gcd endpoint

The canonical analytic current-normal square is first pulled to the signed weight chart. Singular horizontal-face division puts the degenerate
pure coefficient in the `(amplitude,current-normal)` ideal, and the proved
four-line regular-sequence calculation cancels the square of the opposite
normal. This is exactly the reduced-colon witness consumed by transverse product identities and by
the existing fixed-forward barrier; no representation-dependent endpoint-jet
provider is needed.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 9000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Colon cancellation for the lower current normal in the standardized
one-face four-line source. -/
theorem analyticPairColonCancellationAt_oneFaceLowerCurrent_of_analyticSquare
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
    {hbaseAlpha : base alpha = 0}
    {hsum : ∑ i : Fin 6, base i = 1}
    {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
    {henergy : threeStepWeightEnergy lam base ≠ 0}
    {hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
    (current : d.OneFaceFourLineAnalyticCurrentNormalSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    AnalyticPairColonCancellationAt
      (d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed ∘
        sixNodeOneFaceFourLineHorizontalLinearEquiv.symm)
      (analyticFourLineHorizontalCoordinate (P := ℝ))
      (d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed ∘
        sixNodeOneFaceFourLineHorizontalLinearEquiv.symm) 0 := by
  let e := sixNodeOneFaceFourLineHorizontalLinearEquiv
  let g := analyticFourLinePrimaryGenerator (P := ℝ)
  let h := analyticFourLineOppositeGenerator (P := ℝ)
  let z := d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
    hlam hap hbaseAlpha hsum hdet henergy hfixed ∘ e.symm
  let s := d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
    hlam hap hbaseAlpha hsum hdet henergy hfixed ∘ e.symm
  let a := current.coefficient.lowerPrimary ∘ e.symm
  let b := current.coefficient.lowerOpposite ∘ e.symm
  let c := current.coefficient.upperPrimary ∘ e.symm
  let q := current.coefficient.upperOpposite ∘ e.symm
  have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
    simpa only [ContinuousLinearEquiv.map_zero] using
      (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
        (nhds (e.symm 0)))
  have hprimary (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator (e.symm x) =
        analyticFourLinePrimaryGenerator x := by
    rfl
  have hopposite (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator (e.symm x) =
        analyticFourLineOppositeGenerator x := by
    rfl
  have hz : z =ᶠ[nhds 0] a * g + b * h := by
    filter_upwards [heT.eventually current.coefficient.lower_eq] with x hx
    dsimp only [z, a, b, g, h, Function.comp_apply]
    rw [hx, hprimary x, hopposite x]
    simp only [Pi.mul_apply, Pi.add_apply]
    simp only [Function.comp_apply]
    ring
  have hs : s =ᶠ[nhds 0] c * g + q * h := by
    filter_upwards [heT.eventually current.coefficient.upper_eq] with x hx
    dsimp only [s, c, q, g, h, Function.comp_apply]
    rw [hx, hprimary x, hopposite x]
    simp only [Pi.mul_apply, Pi.add_apply]
    simp only [Function.comp_apply]
    ring
  have hgA : AnalyticAt ℝ g 0 :=
    analyticAt_analyticFourLinePrimaryGenerator
  have hhA : AnalyticAt ℝ h 0 :=
    analyticAt_analyticFourLineOppositeGenerator
  have haA : AnalyticAt ℝ a 0 := by
    have hout : AnalyticAt ℝ current.coefficient.lowerPrimary
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_lowerPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hbA : AnalyticAt ℝ b 0 := by
    have hout : AnalyticAt ℝ current.coefficient.lowerOpposite
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_lowerOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hcA : AnalyticAt ℝ c 0 := by
    have hout : AnalyticAt ℝ current.coefficient.upperPrimary
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_upperPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hqA : AnalyticAt ℝ q 0 := by
    have hout : AnalyticAt ℝ current.coefficient.upperOpposite
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_upperOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hzA : AnalyticAt ℝ z 0 :=
    ((haA.mul hgA).add (hbA.mul hhA)).congr hz.symm
  have hsA : AnalyticAt ℝ s 0 :=
    ((hcA.mul hgA).add (hqA.mul hhA)).congr hs.symm
  apply analyticPairColonCancellationAt_of_fourLine_generatorChange
    hzA hsA haA hbA hcA hqA hz hs
  simpa only [a, b, c, q, Function.comp_apply,
    ContinuousLinearEquiv.map_zero,
    OneFaceFourLineCurrentNormalCoefficientData.determinant] using
      current.determinant_ne

/-- Reflected colon cancellation for the upper current normal. -/
theorem analyticPairColonCancellationAt_oneFaceUpperCurrent_of_analyticSquare
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
    {hbaseAlpha : base alpha = 0}
    {hsum : ∑ i : Fin 6, base i = 1}
    {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
    {henergy : threeStepWeightEnergy lam base ≠ 0}
    {hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
    (current : d.OneFaceFourLineAnalyticCurrentNormalSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    AnalyticPairColonCancellationAt
      (d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed ∘
        sixNodeOneFaceFourLineHorizontalLinearEquiv.symm)
      (analyticFourLineHorizontalCoordinate (P := ℝ))
      (d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed ∘
        sixNodeOneFaceFourLineHorizontalLinearEquiv.symm) 0 := by
  let e := sixNodeOneFaceFourLineHorizontalLinearEquiv
  let g := analyticFourLinePrimaryGenerator (P := ℝ)
  let h := analyticFourLineOppositeGenerator (P := ℝ)
  let z := d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
    hlam hap hbaseAlpha hsum hdet henergy hfixed ∘ e.symm
  let s := d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
    hlam hap hbaseAlpha hsum hdet henergy hfixed ∘ e.symm
  let a := current.coefficient.upperPrimary ∘ e.symm
  let b := current.coefficient.upperOpposite ∘ e.symm
  let c := current.coefficient.lowerPrimary ∘ e.symm
  let q := current.coefficient.lowerOpposite ∘ e.symm
  have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
    simpa only [ContinuousLinearEquiv.map_zero] using
      (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
        (nhds (e.symm 0)))
  have hprimary (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator (e.symm x) =
        analyticFourLinePrimaryGenerator x := by
    rfl
  have hopposite (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator (e.symm x) =
        analyticFourLineOppositeGenerator x := by
    rfl
  have hz : z =ᶠ[nhds 0] a * g + b * h := by
    filter_upwards [heT.eventually current.coefficient.upper_eq] with x hx
    dsimp only [z, a, b, g, h, Function.comp_apply]
    rw [hx, hprimary x, hopposite x]
    simp only [Pi.mul_apply, Pi.add_apply]
    simp only [Function.comp_apply]
    ring
  have hs : s =ᶠ[nhds 0] c * g + q * h := by
    filter_upwards [heT.eventually current.coefficient.lower_eq] with x hx
    dsimp only [s, c, q, g, h, Function.comp_apply]
    rw [hx, hprimary x, hopposite x]
    simp only [Pi.mul_apply, Pi.add_apply]
    simp only [Function.comp_apply]
    ring
  have hgA : AnalyticAt ℝ g 0 :=
    analyticAt_analyticFourLinePrimaryGenerator
  have hhA : AnalyticAt ℝ h 0 :=
    analyticAt_analyticFourLineOppositeGenerator
  have haA : AnalyticAt ℝ a 0 := by
    have hout : AnalyticAt ℝ current.coefficient.upperPrimary
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_upperPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hbA : AnalyticAt ℝ b 0 := by
    have hout : AnalyticAt ℝ current.coefficient.upperOpposite
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_upperOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hcA : AnalyticAt ℝ c 0 := by
    have hout : AnalyticAt ℝ current.coefficient.lowerPrimary
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_lowerPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hqA : AnalyticAt ℝ q 0 := by
    have hout : AnalyticAt ℝ current.coefficient.lowerOpposite
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_lowerOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hzA : AnalyticAt ℝ z 0 :=
    ((haA.mul hgA).add (hbA.mul hhA)).congr hz.symm
  have hsA : AnalyticAt ℝ s 0 :=
    ((hcA.mul hgA).add (hqA.mul hhA)).congr hs.symm
  apply analyticPairColonCancellationAt_of_fourLine_generatorChange
    hzA hsA haA hbA hcA hqA hz hs
  have hneg :
      current.coefficient.upperPrimary 0 *
          current.coefficient.lowerOpposite 0 -
        current.coefficient.upperOpposite 0 *
          current.coefficient.lowerPrimary 0 =
        -current.coefficient.determinant 0 := by
    simp only [OneFaceFourLineCurrentNormalCoefficientData.determinant]
    ring
  simpa only [a, b, c, q, Function.comp_apply,
    ContinuousLinearEquiv.map_zero, hneg] using
      neg_ne_zero.mpr current.determinant_ne

/-- On an upper-deleted one-face chart, horizontal face division followed by
colon cancellation puts the lower opposite coefficient in the ideal generated
by signed amplitude and the lower current normal. -/
theorem analyticPairIdealMembershipAt_oneFaceLowerOpposite_of_faceDivision
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw)
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
    {hbaseAlpha : base alpha = 0}
    {hsum : ∑ i : Fin 6, base i = 1}
    {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
    {henergy : threeStepWeightEnergy lam base ≠ 0}
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    {hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha)
    (current : d.OneFaceFourLineAnalyticCurrentNormalSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    AnalyticPairIdealMembershipAt
      current.lowerOpposite
      (fun x : SixNodeCubicGcdFourLineSource ↦ x.1.1.1 1)
      (d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  let e := sixNodeOneFaceFourLineHorizontalLinearEquiv
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let f := current.lowerOpposite ∘ e.symm
  let z := d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
    hlam hap hbaseAlpha hsum hdet henergy hfixed ∘ e.symm
  let s := d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
    hlam hap hbaseAlpha hsum hdet henergy hfixed ∘ e.symm
  let a := current.coefficient.lowerPrimary ∘ e.symm
  let b := current.coefficient.lowerOpposite ∘ e.symm
  let F := s ^ 2 * f
  have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
    simpa only [ContinuousLinearEquiv.map_zero] using
      (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
        (nhds (e.symm 0)))
  have hf : AnalyticAt ℝ f 0 := by
    have hout : AnalyticAt ℝ current.lowerOpposite (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.lowerOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have ha : AnalyticAt ℝ a 0 := by
    have hout : AnalyticAt ℝ current.coefficient.lowerPrimary
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_lowerPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hb : AnalyticAt ℝ b 0 := by
    have hout : AnalyticAt ℝ current.coefficient.lowerOpposite
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_lowerOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hzEq : ∀ᶠ x in nhds 0,
      z x = a x * analyticFourLinePrimaryGenerator x +
        b x * analyticFourLineOppositeGenerator x := by
    have hpull := heT.eventually current.coefficient.lower_eq
    filter_upwards [hpull] with x hx
    dsimp only [z, a, b, Function.comp_apply]
    rw [hx]
    change _ = _ *
        sixNodeOneFaceCubicGcdFourLinePrimaryGenerator (e.symm x) +
      _ * sixNodeOneFaceCubicGcdFourLineOppositeGenerator (e.symm x)
    ring
  have hzEqSymm :
      (fun x ↦ a x * analyticFourLinePrimaryGenerator x +
        b x * analyticFourLineOppositeGenerator x) =ᶠ[nhds 0] z := by
    filter_upwards [hzEq] with x hx
    exact hx.symm
  have hz : AnalyticAt ℝ z 0 :=
    ((ha.mul analyticAt_analyticFourLinePrimaryGenerator).add
      (hb.mul analyticAt_analyticFourLineOppositeGenerator)).congr hzEqSymm
  have hs : AnalyticAt ℝ s 0 := by
    let c := current.coefficient.upperPrimary ∘ e.symm
    let q := current.coefficient.upperOpposite ∘ e.symm
    have hc : AnalyticAt ℝ c 0 := by
      have hout : AnalyticAt ℝ current.coefficient.upperPrimary
          (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using
          current.coefficient_upperPrimary_analyticAt
      exact hout.comp (e.symm.analyticAt 0)
    have hq : AnalyticAt ℝ q 0 := by
      have hout : AnalyticAt ℝ current.coefficient.upperOpposite
          (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using
          current.coefficient_upperOpposite_analyticAt
      exact hout.comp (e.symm.analyticAt 0)
    have hsEq : s =ᶠ[nhds 0]
        c * analyticFourLinePrimaryGenerator +
          q * analyticFourLineOppositeGenerator := by
      have hpull := heT.eventually current.coefficient.upper_eq
      filter_upwards [hpull] with x hx
      dsimp only [s, c, q, Function.comp_apply]
      rw [hx]
      change _ = _ *
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator (e.symm x) +
        _ * sixNodeOneFaceCubicGcdFourLineOppositeGenerator (e.symm x)
      simp only [Function.comp_apply]
      ring
    exact ((hc.mul analyticAt_analyticFourLinePrimaryGenerator).add
      (hq.mul analyticAt_analyticFourLineOppositeGenerator)).congr hsEq.symm
  have hF : AnalyticAt ℝ F 0 := (hs.pow 2).mul hf
  have hrow : a 0 ≠ 0 ∨ b 0 ≠ 0 := by
    by_contra h
    simp only [not_or, not_ne_iff] at h
    apply current.determinant_ne
    change current.coefficient.lowerPrimary 0 *
        current.coefficient.upperOpposite 0 -
      current.coefficient.lowerOpposite 0 *
        current.coefficient.upperPrimary 0 = 0
    have ha0 : current.coefficient.lowerPrimary 0 = 0 := by
      simpa only [a, Function.comp_apply,
        ContinuousLinearEquiv.map_zero] using h.1
    have hb0 : current.coefficient.lowerOpposite 0 = 0 := by
      simpa only [b, Function.comp_apply,
        ContinuousLinearEquiv.map_zero] using h.2
    rw [ha0, hb0]
    ring
  have hchartA : AnalyticAt ℝ chart 0 := by
    simpa only [chart] using d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hchart0 : chart 0 = 0 := by
    change d.oneFaceFourLineChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed 0 = 0
    rw [d.oneFaceFourLineChart_zero]
    apply Prod.ext <;> rfl
  have hchartT : Tendsto chart (nhds 0) (nhds 0) := by
    simpa only [hchart0] using hchartA.continuousAt.tendsto
  have hretainedT : Tendsto (fun x ↦ (chart (e.symm x)).1)
      (nhds 0) (nhds 0) := by
    have hfst : ContinuousAt
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1) 0 := by
      fun_prop
    exact hfst.tendsto.comp (hchartT.comp heT)
  have hamp := heT.eventually
    (d.eventually_oneFaceFourLineChart_snd_eq_sourceAmplitude
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  have hinc := hretainedT.eventually
    (eventually_sixNodeOneFaceReturnedLowerMovingNormal_eq_zero_on_zeroAmplitude
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext
        hK hrs hsigma)
  have hsquare := heT.eventually current.lower_square
  have hface : ∀ᶠ x in nhds 0,
      analyticFourLineHorizontalCoordinate x = 0 → z x = 0 → F x = 0 := by
    filter_upwards [hamp, hinc, hsquare] with x hxamp hxinc hxsquare
    intro hy hz0
    have hsourceAmp : (e.symm x).1.1.1 1 = 0 := by
      change x.1.1.1.2 = 0
      exact hy
    have hchartAmp : (chart (e.symm x)).2 = 0 :=
      hxamp.trans hsourceAmp
    have hchartEq : chart (e.symm x) =
        ((chart (e.symm x)).1, 0) := by
      apply Prod.ext
      · rfl
      · exact hchartAmp
    have hcurrentZero :
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          ((chart (e.symm x)).1, 0) = 0 := by
      have hraw : sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (chart (e.symm x)) = 0 := by
        simpa only [z, chart, Function.comp_apply,
          oneFaceFourLineCurrentLowerNormal] using hz0
      rw [hchartEq] at hraw
      exact hraw
    have hreturnedZero := hxinc hcurrentZero
    have hcurrentZeroRaw :
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (chart (e.symm x)) = 0 := by
      rw [hchartEq]
      exact hcurrentZero
    have hreturnedZeroRaw :
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot
          (chart (e.symm x)) = 0 := by
      rw [hchartEq]
      exact hreturnedZero
    have hincrementZero :
        d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (e.symm x) = 0 := by
      unfold oneFaceFourLineLowerIncrement oneFaceFourLineReturnedLowerNormal
        oneFaceFourLineCurrentLowerNormal
      change sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot
          (chart (e.symm x)) -
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (chart (e.symm x)) = 0
      rw [hreturnedZeroRaw, hcurrentZeroRaw]
      ring
    rw [hincrementZero] at hxsquare
    have hz0' : d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed (e.symm x) = 0 := by
      simpa only [z, Function.comp_apply] using hz0
    rw [hz0'] at hxsquare
    have hresidualZero :
        d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
              hlam hap hbaseAlpha hsum hdet henergy hfixed (e.symm x) ^ 2 *
            current.lowerOpposite (e.symm x) = 0 := by
      simpa using hxsquare.symm
    dsimp only [F, s, f, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
    exact hresidualZero
  have hmultiple : AnalyticPairIdealMembershipAt F
      analyticFourLineHorizontalCoordinate z 0 :=
    hdivision F z a b hF hz ha hb hzEq hrow hface
  have hcancel :=
    analyticPairColonCancellationAt_oneFaceLowerCurrent_of_analyticSquare
      d current
  have hstandard : AnalyticPairIdealMembershipAt f
      analyticFourLineHorizontalCoordinate z 0 :=
    hcancel f hf (by simpa only [F] using hmultiple)
  have hstandard' : AnalyticPairIdealMembershipAt
      (current.lowerOpposite ∘ e.symm)
      ((fun x : SixNodeCubicGcdFourLineSource ↦ x.1.1.1 1) ∘ e.symm)
      ((d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) ∘ e.symm) 0 := by
    apply hstandard.congr_eventuallyEq
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
  apply hstandard'.of_analyticLocalRightInverse (e.analyticAt 0)
  · exact e.map_zero
  · exact Filter.Eventually.of_forall fun x ↦ e.symm_apply_apply x

/-- Reflected lower-deleted version: the upper opposite coefficient belongs
to the ideal generated by signed amplitude and the upper current normal. -/
theorem analyticPairIdealMembershipAt_oneFaceUpperOpposite_of_faceDivision
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw)
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
    {hbaseAlpha : base alpha = 0}
    {hsum : ∑ i : Fin 6, base i = 1}
    {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
    {henergy : threeStepWeightEnergy lam base ≠ 0}
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    {hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha)
    (current : d.OneFaceFourLineAnalyticCurrentNormalSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    AnalyticPairIdealMembershipAt
      current.upperOpposite
      (fun x : SixNodeCubicGcdFourLineSource ↦ x.1.1.1 1)
      (d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  let e := sixNodeOneFaceFourLineHorizontalLinearEquiv
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let f := current.upperOpposite ∘ e.symm
  let z := d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
    hlam hap hbaseAlpha hsum hdet henergy hfixed ∘ e.symm
  let s := d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
    hlam hap hbaseAlpha hsum hdet henergy hfixed ∘ e.symm
  let a := current.coefficient.upperPrimary ∘ e.symm
  let b := current.coefficient.upperOpposite ∘ e.symm
  let F := s ^ 2 * f
  have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
    simpa only [ContinuousLinearEquiv.map_zero] using
      (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
        (nhds (e.symm 0)))
  have hf : AnalyticAt ℝ f 0 := by
    have hout : AnalyticAt ℝ current.upperOpposite (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.upperOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have ha : AnalyticAt ℝ a 0 := by
    have hout : AnalyticAt ℝ current.coefficient.upperPrimary
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_upperPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hb : AnalyticAt ℝ b 0 := by
    have hout : AnalyticAt ℝ current.coefficient.upperOpposite
        (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        current.coefficient_upperOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hzEq : ∀ᶠ x in nhds 0,
      z x = a x * analyticFourLinePrimaryGenerator x +
        b x * analyticFourLineOppositeGenerator x := by
    have hpull := heT.eventually current.coefficient.upper_eq
    filter_upwards [hpull] with x hx
    dsimp only [z, a, b, Function.comp_apply]
    rw [hx]
    change _ = _ *
        sixNodeOneFaceCubicGcdFourLinePrimaryGenerator (e.symm x) +
      _ * sixNodeOneFaceCubicGcdFourLineOppositeGenerator (e.symm x)
    ring
  have hzEqSymm :
      (fun x ↦ a x * analyticFourLinePrimaryGenerator x +
        b x * analyticFourLineOppositeGenerator x) =ᶠ[nhds 0] z := by
    filter_upwards [hzEq] with x hx
    exact hx.symm
  have hz : AnalyticAt ℝ z 0 :=
    ((ha.mul analyticAt_analyticFourLinePrimaryGenerator).add
      (hb.mul analyticAt_analyticFourLineOppositeGenerator)).congr hzEqSymm
  have hs : AnalyticAt ℝ s 0 := by
    let c := current.coefficient.lowerPrimary ∘ e.symm
    let q := current.coefficient.lowerOpposite ∘ e.symm
    have hc : AnalyticAt ℝ c 0 := by
      have hout : AnalyticAt ℝ current.coefficient.lowerPrimary
          (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using
          current.coefficient_lowerPrimary_analyticAt
      exact hout.comp (e.symm.analyticAt 0)
    have hq : AnalyticAt ℝ q 0 := by
      have hout : AnalyticAt ℝ current.coefficient.lowerOpposite
          (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using
          current.coefficient_lowerOpposite_analyticAt
      exact hout.comp (e.symm.analyticAt 0)
    have hsEq : s =ᶠ[nhds 0]
        c * analyticFourLinePrimaryGenerator +
          q * analyticFourLineOppositeGenerator := by
      have hpull := heT.eventually current.coefficient.lower_eq
      filter_upwards [hpull] with x hx
      dsimp only [s, c, q, Function.comp_apply]
      rw [hx]
      change _ = _ *
          sixNodeOneFaceCubicGcdFourLinePrimaryGenerator (e.symm x) +
        _ * sixNodeOneFaceCubicGcdFourLineOppositeGenerator (e.symm x)
      simp only [Function.comp_apply]
      ring
    exact ((hc.mul analyticAt_analyticFourLinePrimaryGenerator).add
      (hq.mul analyticAt_analyticFourLineOppositeGenerator)).congr hsEq.symm
  have hF : AnalyticAt ℝ F 0 := (hs.pow 2).mul hf
  have hrow : a 0 ≠ 0 ∨ b 0 ≠ 0 := by
    by_contra h
    simp only [not_or, not_ne_iff] at h
    apply current.determinant_ne
    change current.coefficient.lowerPrimary 0 *
        current.coefficient.upperOpposite 0 -
      current.coefficient.lowerOpposite 0 *
        current.coefficient.upperPrimary 0 = 0
    have ha0 : current.coefficient.upperPrimary 0 = 0 := by
      simpa only [a, Function.comp_apply,
        ContinuousLinearEquiv.map_zero] using h.1
    have hb0 : current.coefficient.upperOpposite 0 = 0 := by
      simpa only [b, Function.comp_apply,
        ContinuousLinearEquiv.map_zero] using h.2
    rw [ha0, hb0]
    ring
  have hchartA : AnalyticAt ℝ chart 0 := by
    simpa only [chart] using d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hchart0 : chart 0 = 0 := by
    change d.oneFaceFourLineChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed 0 = 0
    rw [d.oneFaceFourLineChart_zero]
    apply Prod.ext <;> rfl
  have hchartT : Tendsto chart (nhds 0) (nhds 0) := by
    simpa only [hchart0] using hchartA.continuousAt.tendsto
  have hretainedT : Tendsto (fun x ↦ (chart (e.symm x)).1)
      (nhds 0) (nhds 0) := by
    have hfst : ContinuousAt
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.1) 0 := by
      fun_prop
    exact hfst.tendsto.comp (hchartT.comp heT)
  have hamp := heT.eventually
    (d.eventually_oneFaceFourLineChart_snd_eq_sourceAmplitude
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  have hinc := hretainedT.eventually
    (eventually_sixNodeOneFaceReturnedUpperMovingNormal_eq_zero_on_zeroAmplitude
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext
        hK hrs hrho)
  have hsquare := heT.eventually current.upper_square
  have hface : ∀ᶠ x in nhds 0,
      analyticFourLineHorizontalCoordinate x = 0 → z x = 0 → F x = 0 := by
    filter_upwards [hamp, hinc, hsquare] with x hxamp hxinc hxsquare
    intro hy hz0
    have hsourceAmp : (e.symm x).1.1.1 1 = 0 := by
      change x.1.1.1.2 = 0
      exact hy
    have hchartAmp : (chart (e.symm x)).2 = 0 :=
      hxamp.trans hsourceAmp
    have hchartEq : chart (e.symm x) =
        ((chart (e.symm x)).1, 0) := by
      apply Prod.ext
      · rfl
      · exact hchartAmp
    have hcurrentZero :
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          ((chart (e.symm x)).1, 0) = 0 := by
      have hraw : sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (chart (e.symm x)) = 0 := by
        simpa only [z, chart, Function.comp_apply,
          oneFaceFourLineCurrentUpperNormal] using hz0
      rw [hchartEq] at hraw
      exact hraw
    have hreturnedZero := hxinc hcurrentZero
    have hcurrentZeroRaw :
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (chart (e.symm x)) = 0 := by
      rw [hchartEq]
      exact hcurrentZero
    have hreturnedZeroRaw :
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot
          (chart (e.symm x)) = 0 := by
      rw [hchartEq]
      exact hreturnedZero
    have hincrementZero :
        d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (e.symm x) = 0 := by
      unfold oneFaceFourLineUpperIncrement oneFaceFourLineReturnedUpperNormal
        oneFaceFourLineCurrentUpperNormal
      change sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot
          (chart (e.symm x)) -
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (chart (e.symm x)) = 0
      rw [hreturnedZeroRaw, hcurrentZeroRaw]
      ring
    rw [hincrementZero] at hxsquare
    have hz0' : d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed (e.symm x) = 0 := by
      simpa only [z, Function.comp_apply] using hz0
    rw [hz0'] at hxsquare
    have hresidualZero :
        d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
              hlam hap hbaseAlpha hsum hdet henergy hfixed (e.symm x) ^ 2 *
            current.upperOpposite (e.symm x) = 0 := by
      simpa using hxsquare.symm
    dsimp only [F, s, f, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
    exact hresidualZero
  have hmultiple : AnalyticPairIdealMembershipAt F
      analyticFourLineHorizontalCoordinate z 0 :=
    hdivision F z a b hF hz ha hb hzEq hrow hface
  have hcancel :=
    analyticPairColonCancellationAt_oneFaceUpperCurrent_of_analyticSquare
      d current
  have hstandard : AnalyticPairIdealMembershipAt f
      analyticFourLineHorizontalCoordinate z 0 :=
    hcancel f hf (by simpa only [F] using hmultiple)
  have hstandard' : AnalyticPairIdealMembershipAt
      (current.upperOpposite ∘ e.symm)
      ((fun x : SixNodeCubicGcdFourLineSource ↦ x.1.1.1 1) ∘ e.symm)
      ((d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) ∘ e.symm) 0 := by
    apply hstandard.congr_eventuallyEq
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
  apply hstandard'.of_analyticLocalRightInverse (e.analyticAt 0)
  · exact e.map_zero
  · exact Filter.Eventually.of_forall fun x ↦ e.symm_apply_apply x

/-- Transport a lower reduced-colon witness and the matching analytic square
from the four-line source to the signed weight chart. -/
theorem exists_oneFaceWeightSquare_lowerReducedColon_of_sourceMembership
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
    {hbaseAlpha : base alpha = 0}
    {hsum : ∑ i : Fin 6, base i = 1}
    {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
    {henergy : threeStepWeightEnergy lam base ≠ 0}
    {hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (current : d.OneFaceFourLineAnalyticCurrentNormalSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hsource : AnalyticPairIdealMembershipAt
      current.lowerOpposite
      (fun x : SixNodeCubicGcdFourLineSource ↦ x.1.1.1 1)
      (d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0) :
    ∃ square : SixNodeOneFaceReturnedNormalPairSquareData
        lam base alpha pivot,
      AnalyticPairIdealMembershipAt
        square.lowerResidual
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot) 0 := by
  obtain ⟨square, hlowerEq, _hupperEq⟩ :=
    d.exists_oneFaceWeightSquare_of_analyticCurrentNormalSquareData
      hr₀r₁ hr₀r₂ hr₁r₂ current
  let phi := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let psi := d.oneFaceFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hamp := d.eventually_oneFaceFourLineChart_snd_eq_sourceAmplitude
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hsource' : AnalyticPairIdealMembershipAt
      (square.lowerResidual ∘ phi)
      ((fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) ∘ phi)
      ((sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot) ∘ phi)
      0 := by
    apply hsource.congr_eventuallyEq
    · filter_upwards [hlowerEq] with x hx
      exact hx
    · filter_upwards [hamp] with x hx
      exact hx
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hpsiA : AnalyticAt ℝ psi 0 := by
    simpa only [psi] using d.oneFaceFourLineChartInverse_analyticAt
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hpsi0 : psi 0 = 0 := by
    simpa only [psi] using d.oneFaceFourLineChartInverse_zero
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hright : ∀ᶠ p in nhds 0, phi (psi p) = p := by
    simpa only [phi, psi] using d.eventually_oneFaceFourLineChart_rightInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  exact ⟨square,
    hsource'.of_analyticLocalRightInverse hpsiA hpsi0 hright⟩

/-- Reflected transport of an upper reduced-colon witness to the signed
weight chart. -/
theorem exists_oneFaceWeightSquare_upperReducedColon_of_sourceMembership
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
    {hbaseAlpha : base alpha = 0}
    {hsum : ∑ i : Fin 6, base i = 1}
    {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
    {henergy : threeStepWeightEnergy lam base ≠ 0}
    {hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (current : d.OneFaceFourLineAnalyticCurrentNormalSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hsource : AnalyticPairIdealMembershipAt
      current.upperOpposite
      (fun x : SixNodeCubicGcdFourLineSource ↦ x.1.1.1 1)
      (d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0) :
    ∃ square : SixNodeOneFaceReturnedNormalPairSquareData
        lam base alpha pivot,
      AnalyticPairIdealMembershipAt
        square.upperResidual
        (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) 0 := by
  obtain ⟨square, _hlowerEq, hupperEq⟩ :=
    d.exists_oneFaceWeightSquare_of_analyticCurrentNormalSquareData
      hr₀r₁ hr₀r₂ hr₁r₂ current
  let phi := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let psi := d.oneFaceFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hamp := d.eventually_oneFaceFourLineChart_snd_eq_sourceAmplitude
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hsource' : AnalyticPairIdealMembershipAt
      (square.upperResidual ∘ phi)
      ((fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) ∘ phi)
      ((sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) ∘ phi)
      0 := by
    apply hsource.congr_eventuallyEq
    · filter_upwards [hupperEq] with x hx
      exact hx
    · filter_upwards [hamp] with x hx
      exact hx
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hpsiA : AnalyticAt ℝ psi 0 := by
    simpa only [psi] using d.oneFaceFourLineChartInverse_analyticAt
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hpsi0 : psi 0 = 0 := by
    simpa only [psi] using d.oneFaceFourLineChartInverse_zero
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hright : ∀ᶠ p in nhds 0, phi (psi p) = p := by
    simpa only [phi, psi] using d.eventually_oneFaceFourLineChart_rightInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  exact ⟨square,
    hsource'.of_analyticLocalRightInverse hpsiA hpsi0 hright⟩

/-- The direct analytic square/colon construction closes the upper-deleted
self-dual cubic-gcd endpoint and supplies the raw fixed-forward germ. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_selfDualCubicGcd_of_faceDivision
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    {rho sigma r₀ r₁ r₂ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hm : m < 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha)
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨current⟩ :=
    d.nonempty_oneFaceFourLineAnalyticCurrentNormalSquareData
      hord hap hbaseAlpha hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hself hK hrs
          hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  have hsource :=
    analyticPairIdealMembershipAt_oneFaceLowerOpposite_of_faceDivision
      hdivision d hdetNext henergyNext.ne' hK hrs hsigma current
  obtain ⟨square, hmembership⟩ :=
    d.exists_oneFaceWeightSquare_lowerReducedColon_of_sourceMembership
      hr₀r₁ hr₀r₂ hr₁r₂ current hsource
  obtain ⟨colonAmp, colonPrimary, hcolonAmpA, hcolonPrimaryA, hcolonRaw⟩ :=
    hmembership
  have hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
    rw [hzero]
    exact hcolonAmpA.contDiffAt
  have hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
    rw [hzero]
    exact hcolonPrimaryA.continuousAt
  have hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.lowerResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot p * colonPrimary p := by
    have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
    rw [hzero]
    exact hcolonRaw
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeOneFace_canonicalFixedSheetCubicSigns hord hbaseAlpha
      hbaseRetained hdet henergy hdetNext henergyNext hfixed
  have hPdiag : d.diagonalLeftCubic 0 =
      sixNodeCanonicalCubic lam base := by
    rw [d.diagonalLeftCubic_eq_positiveCubic]
    change d.positiveCubic 0 = _
    exact hPzero
  have hQdiag : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.diagonalRightCubic_zero, hself]
    rw [d.positiveCubic_zero] at hPzero
    exact hPzero
  obtain ⟨p, hpzero, hpderiv, hpsnd, hpdata⟩ :=
    d.exists_sixNodeOneFaceSelfDualEndpointCoprimePath
      hord.injective hbaseAlpha hap hbaseRetained hsum hdet henergy.ne'
        hdetNext hfixed hPdiag hQdiag hK hrs
  obtain ⟨hlowerCoefficient, hupperCoefficient⟩ :=
    sixNodeOneFace_upperDeleted_endpointCoefficientSigns_of_path
      hord halpha hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
        henergyNext hfixed hPsign hQsign hrho hK hrs hsigma p hpzero
          hpderiv hpsnd hpdata square hcolonAmp hcolonPrimary hcolon
  obtain ⟨hlowerCurrent, hupperCurrent⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
        hdetNext henergyNext.ne' hK hrs
  have hnormalZero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
      hdetNext henergyNext.ne' hfixed hK hrs
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_reducedColon
      hbaseAlpha hap hsum hm square hlowerCurrent.continuousAt
        hupperCurrent.continuousAt hnormalZero.1 hnormalZero.2.1 hcolonAmp
          hcolonPrimary hcolon hlowerCoefficient hupperCoefficient

/-- Reflected lower-deleted self-dual cubic-gcd endpoint closure. -/
theorem
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_selfDualCubicGcd_of_faceDivision
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {m : ℝ}
    {rho sigma r₀ r₁ r₂ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hm : m < 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha)
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base) :
    Nonempty (SixNodeOneFaceRawFixedForwardGermData lam base m) := by
  obtain ⟨current⟩ :=
    d.nonempty_oneFaceFourLineAnalyticCurrentNormalSquareData
      hord hap hbaseAlpha hbaseRetained hsum hdet henergy.ne'
        hdetNext henergyNext.ne' hfixed hself hK hrs
          hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  have hsource :=
    analyticPairIdealMembershipAt_oneFaceUpperOpposite_of_faceDivision
      hdivision d hdetNext henergyNext.ne' hK hrs hrho current
  obtain ⟨square, hmembership⟩ :=
    d.exists_oneFaceWeightSquare_upperReducedColon_of_sourceMembership
      hr₀r₁ hr₀r₂ hr₁r₂ current hsource
  obtain ⟨colonAmp, colonPrimary, hcolonAmpA, hcolonPrimaryA, hcolonRaw⟩ :=
    hmembership
  have hcolonAmp : ContDiffAt ℝ 2 colonAmp
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
    rw [hzero]
    exact hcolonAmpA.contDiffAt
  have hcolonPrimary : ContinuousAt colonPrimary
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
    rw [hzero]
    exact hcolonPrimaryA.continuousAt
  have hcolon : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      square.upperResidual p = p.2 * colonAmp p +
        sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot p * colonPrimary p := by
    have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
    rw [hzero]
    exact hcolonRaw
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeOneFace_canonicalFixedSheetCubicSigns hord hbaseAlpha
      hbaseRetained hdet henergy hdetNext henergyNext hfixed
  have hPdiag : d.diagonalLeftCubic 0 =
      sixNodeCanonicalCubic lam base := by
    rw [d.diagonalLeftCubic_eq_positiveCubic]
    change d.positiveCubic 0 = _
    exact hPzero
  have hQdiag : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.diagonalRightCubic_zero, hself]
    rw [d.positiveCubic_zero] at hPzero
    exact hPzero
  obtain ⟨p, hpzero, hpderiv, hpsnd, hpdata⟩ :=
    d.exists_sixNodeOneFaceSelfDualEndpointCoprimePath
      hord.injective hbaseAlpha hap hbaseRetained hsum hdet henergy.ne'
        hdetNext hfixed hPdiag hQdiag hK hrs
  obtain ⟨hupperCoefficient, hlowerCoefficient⟩ :=
    sixNodeOneFace_lowerDeleted_endpointCoefficientSigns_of_path
      hord halpha hbaseAlpha hap hbaseRetained hsum hdet henergy hdetNext
        henergyNext hfixed hPsign hQsign hsigma hK hrs hrho p hpzero
          hpderiv hpsnd hpdata square hcolonAmp hcolonPrimary hcolon
  obtain ⟨hlowerCurrent, hupperCurrent⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
        hdetNext henergyNext.ne' hK hrs
  have hnormalZero := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy.ne'
      hdetNext henergyNext.ne' hfixed hK hrs
  exact
    nonempty_sixNodeOneFaceRawFixedForwardGermData_of_reflectedReducedColon
      hbaseAlpha hap hsum hm square hlowerCurrent.continuousAt
        hupperCurrent.continuousAt hnormalZero.1 hnormalZero.2.1 hcolonAmp
          hcolonPrimary hcolon hupperCoefficient hlowerCoefficient

end SixNodeCubicGcdSplitRootData

/-- Direct analytic face division closes the self-dual one-face branch at
every six-node completion cluster. -/
theorem
    sixNodeCompletionOneFaceSelfDualFixedForwardProvider_of_faceDivision
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw) :
    SixNodeCompletionOneFaceSelfDualFixedForwardProvider
      hlam completion hcard := by
  intro N rhoSeq sigmaSeq rhoReturn sigmaReturn factorData base _hw
    cluster hunique hlimitSelf m hm
  rcases hunique with ⟨zeroIndex, hzeroIndex, hzeroUnique⟩
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by omega) (N + n)
  have hcubicSelf :
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) =
        sixNodeCanonicalCubic mu base := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hlimitSelf.symm
  have henergyPos : 0 < threeStepWeightEnergy mu base := by
    rw [cluster.energy_eq]
    exact completion.energy_pos
  have hPsign : SixNodeFixedSheetCubicSigns mu
      (sixNodeCanonicalCubic mu base) := by
    rw [cluster.cubic_eq]
    exact completion.ordered_sixNode_limit_fixedSheetSigns
      hlam hblock hnonzero hcard
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, hPzero⟩ :=
    exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
      hord henergyPos cluster.fixedSheet hcubicSelf hPsign
  have hr₀r₁lt : r₀ < r₁ :=
    hr₀.2.trans (hord.2.1.trans hr₁.1)
  have hr₁r₂lt : r₁ < r₂ :=
    hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
  have hr₀r₁ : r₀ ≠ r₁ := ne_of_lt hr₀r₁lt
  have hr₁r₂ : r₁ ≠ r₂ := ne_of_lt hr₁r₂lt
  have hr₀r₂ : r₀ ≠ r₂ := ne_of_lt (hr₀r₁lt.trans hr₁r₂lt)
  have hrs : cluster.lowerRoot < cluster.upperRoot :=
    cluster.lowerRoot_mem.2.trans_lt
      ((hmono (by decide)).trans_le cluster.upperRoot_mem.1)
  have hretained {alpha : Fin 6} (hbaseAlpha : base alpha = 0) :
      ∀ i, i ≠ alpha → 0 < base i := by
    intro i hia
    apply lt_of_le_of_ne (cluster.weight_nonneg i)
    intro hzero
    apply hia
    exact (hzeroUnique i hzero.symm).trans
      (hzeroUnique alpha hbaseAlpha).symm
  have closeLowerAt {alpha : Fin 6}
      (halpha : alpha = 1 ∨ alpha = 2)
      (hbaseAlpha : base alpha = 0) (hap : alpha ≠ (0 : Fin 6))
      (hsigma : cluster.upperRoot ∈ Ioo (mu 3) (mu 4))
      (hrho : cluster.lowerRoot = mu alpha) :
      Nonempty (SixNodeClusterSubsequenceFixedForwardData
        factorData base m) := by
    obtain ⟨germ⟩ :=
      split.nonempty_sixNodeOneFaceRawFixedForwardGermData_of_lowerDeleted_selfDualCubicGcd_of_faceDivision
        hdivision (pivot := (0 : Fin 6)) hord halpha hbaseAlpha hap
          (hretained hbaseAlpha) cluster.weight_sum hm cluster.det_ne
            henergyPos cluster.next_det_ne cluster.next_energy_pos
              cluster.fixedSheet hcubicSelf hsigma cluster.recovered_eq hrs
                hrho hr₀r₁ hr₀r₂ hr₁r₂ hPzero
    exact
      SixNodeClusterSubsequenceFixedForwardData.nonempty_of_oneFaceRawGerm
        hord factorData (fun n ↦ (hwSimplex n).2)
          (fun n i ↦ (hwSimplex n).1 i) germ
  have closeUpperAt {alpha : Fin 6}
      (halpha : alpha = 3 ∨ alpha = 4)
      (hbaseAlpha : base alpha = 0) (hap : alpha ≠ (0 : Fin 6))
      (hrho : cluster.lowerRoot ∈ Ioo (mu 1) (mu 2))
      (hsigma : cluster.upperRoot = mu alpha) :
      Nonempty (SixNodeClusterSubsequenceFixedForwardData
        factorData base m) := by
    obtain ⟨germ⟩ :=
      split.nonempty_sixNodeOneFaceRawFixedForwardGermData_of_upperDeleted_selfDualCubicGcd_of_faceDivision
        hdivision (pivot := (0 : Fin 6)) hord halpha hbaseAlpha hap
          (hretained hbaseAlpha) cluster.weight_sum hm cluster.det_ne
            henergyPos cluster.next_det_ne cluster.next_energy_pos
              cluster.fixedSheet hcubicSelf hrho cluster.recovered_eq hrs
                hsigma hr₀r₁ hr₀r₂ hr₁r₂ hPzero
    exact
      SixNodeClusterSubsequenceFixedForwardData.nonempty_of_oneFaceRawGerm
        hord factorData (fun n ↦ (hwSimplex n).2)
          (fun n i ↦ (hwSimplex n).1 i) germ
  rcases cluster.uniqueZero_face_dichotomy hord
      ⟨zeroIndex, hzeroIndex, hzeroUnique⟩ with
      hlowerDeleted | hupperDeleted
  · rcases hlowerDeleted.1 with hlower1 | hlower2
    · exact closeLowerAt (Or.inl rfl)
        ((cluster.zero_iff 1).2 (Or.inl hlower1.symm)) (by decide)
          hlowerDeleted.2 hlower1
    · exact closeLowerAt (Or.inr rfl)
        ((cluster.zero_iff 2).2 (Or.inl hlower2.symm)) (by decide)
          hlowerDeleted.2 hlower2
  · rcases hupperDeleted.2 with hupper3 | hupper4
    · exact closeUpperAt (Or.inl rfl)
        ((cluster.zero_iff 3).2 (Or.inr hupper3.symm)) (by decide)
          hupperDeleted.1 hupper3
    · exact closeUpperAt (Or.inr rfl)
        ((cluster.zero_iff 4).2 (Or.inr hupper4.symm)) (by decide)
          hupperDeleted.1 hupper4

/-- The direct analytic endpoint construction, together with the already
closed coprime and proper-GCD strata, supplies the full one-face provider. -/
theorem sixNodeCompletionOneFaceFixedForwardProvider_of_faceDivision
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw) :
    SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard := by
  apply sixNodeCompletionOneFaceFixedForwardProvider_of_selfDual
    hlam hnonzero completion hcard
  exact
    sixNodeCompletionOneFaceSelfDualFixedForwardProvider_of_faceDivision
      hlam hblock hnonzero completion hcard hdivision

/-- A monic-quadratic analytic division theorem closes every one-face
completion branch through the direct endpoint construction. -/
theorem sixNodeCompletionOneFaceFixedForwardProvider_of_monicQuadratic
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hdivision : AnalyticFourLineMonicQuadraticDivisionLawFor ℝ) :
    SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard :=
  sixNodeCompletionOneFaceFixedForwardProvider_of_faceDivision
    hlam hblock hnonzero completion hcard
      (analyticFourLineHorizontalReducedFaceDivisionLaw_of_monicQuadratic
        hdivision)

end

end ProofProject
