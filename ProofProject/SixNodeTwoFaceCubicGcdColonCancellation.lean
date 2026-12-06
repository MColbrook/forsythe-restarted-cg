module

public import ProofProject.AnalyticFourLineColonCancellation
public import ProofProject.AnalyticPairColonChartTransport
public import ProofProject.SixNodeTwoFaceCubicGcdAnalyticGeneratorChange
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticInverse
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnCoefficientReflection

@[expose] public section


/-!
# Concrete cancellation on the two-face cubic-gcd chart

The two passive signed amplitudes are put, in turn, into the distinguished
horizontal coordinate of the generic four-line regular sequence. The
analytic current-normal coefficient matrix supplies the invertible generator
change, and the analytic local inverse transports cancellation to the lower
and upper raw coordinate orders.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 9000000

/-- Standardize the two passive amplitudes with the upper amplitude as the
distinguished horizontal coordinate. -/
noncomputable def sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      AnalyticFourLineHorizontalSource (P := ℝ) :=
  ({
    toFun := fun x ↦
      ((((x.1.1.1 0, x.1.1.1 1), x.1.1.2), x.1.2), x.2)
    invFun := fun x ↦
      (((![x.1.1.1.1, x.1.1.1.2], x.1.1.2), x.1.2), x.2)
    left_inv := by
      intro x
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · funext i
            fin_cases i <;> simp
          · rfl
        · rfl
      · rfl
    right_inv := by intro x; rfl
    map_add' := by
      intro x y
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> rfl
          · rfl
        · rfl
      · rfl
    map_smul' := by
      intro c x
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> rfl
          · rfl
        · rfl
      · rfl
  } : SixNodeCubicGcdFourLineSource ≃ₗ[ℝ]
      AnalyticFourLineHorizontalSource (P := ℝ)).toContinuousLinearEquiv

/-- Standardize the two passive amplitudes with the lower amplitude as the
distinguished horizontal coordinate. -/
noncomputable def sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      AnalyticFourLineHorizontalSource (P := ℝ) :=
  ({
    toFun := fun x ↦
      ((((x.1.1.1 1, x.1.1.1 0), x.1.1.2), x.1.2), x.2)
    invFun := fun x ↦
      (((![x.1.1.1.2, x.1.1.1.1], x.1.1.2), x.1.2), x.2)
    left_inv := by
      intro x
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · funext i
            fin_cases i <;> simp
          · rfl
        · rfl
      · rfl
    right_inv := by intro x; rfl
    map_add' := by
      intro x y
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> rfl
          · rfl
        · rfl
      · rfl
    map_smul' := by
      intro c x
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> rfl
          · rfl
        · rfl
      · rfl
  } : SixNodeCubicGcdFourLineSource ≃ₗ[ℝ]
      AnalyticFourLineHorizontalSource (P := ℝ)).toContinuousLinearEquiv

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- The signed endpoint amplitudes in the four-line chart are eventually
the two passive coordinates. -/
theorem eventually_twoFaceFourLineChart_amplitudes
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
      (d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed x).2 =
          (x.1.1.1 0, x.1.1.1 1) := by
  let state := fun x : SixNodeCubicGcdFourLineSource ↦
    d.twoFaceRootAmplitudeStateMap
      (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude x)
  have hstateA : AnalyticAt ℝ state 0 := by
    have hrootA : AnalyticAt ℝ
        sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0 :=
      sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv.analyticAt 0
    have houter : AnalyticAt ℝ d.twoFaceRootAmplitudeStateMap
        (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0) := by
      simpa only [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude_zero] using
        d.twoFaceRootAmplitudeStateMap_analyticAt
    exact houter.comp hrootA
  have hstate0 : state 0 = 0 := by
    simp [state]
  have hstateT : Tendsto state (nhds 0) (nhds 0) := by
    simpa only [hstate0] using hstateA.continuousAt.tendsto
  have hright := hstateT.eventually
    (eventually_sixNodeTwoFacePSignedCoordinateMap_inverse
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
  filter_upwards [hright] with x hx
  have hamp := congrArg Prod.snd hx
  simpa only [state, twoFaceFourLineChart, twoFaceRootAmplitudeChart,
    twoFaceRootAmplitudeStateMap,
    sixNodeTwoFacePSignedCoordinateMap,
    sixNodeTwoFaceCubicGcdFourLineToRootAmplitude] using hamp

/-- Lower-current-primary colon cancellation after any passive-coordinate
standardization which leaves the two four-line generators unchanged. -/
theorem analyticPairColonCancellationAt_lowerCurrent_of_standardization
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (e : SixNodeCubicGcdFourLineSource ≃L[ℝ]
      AnalyticFourLineHorizontalSource (P := ℝ))
    (hprimary : ∀ x,
      sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator (e.symm x) =
        analyticFourLinePrimaryGenerator x)
    (hopposite : ∀ x,
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator (e.symm x) =
        analyticFourLineOppositeGenerator x)
    (coeff : AnalyticTwoFaceFourLineCurrentNormalCoefficientData d
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (hcoeff : coeff.data.determinant 0 ≠ 0) :
    AnalyticPairColonCancellationAt
      (d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
          e.symm)
      (analyticFourLineHorizontalCoordinate (P := ℝ))
      (d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
          e.symm) 0 := by
  let g := analyticFourLinePrimaryGenerator (P := ℝ)
  let h := analyticFourLineOppositeGenerator (P := ℝ)
  let z := d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘ e.symm
  let s := d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘ e.symm
  let a := coeff.data.lowerPrimary ∘ e.symm
  let b := coeff.data.lowerOpposite ∘ e.symm
  let c := coeff.data.upperPrimary ∘ e.symm
  let q := coeff.data.upperOpposite ∘ e.symm
  have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
    simpa only [ContinuousLinearEquiv.map_zero] using
      (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
        (nhds (e.symm 0)))
  have hz : z =ᶠ[nhds 0] a * g + b * h := by
    filter_upwards [heT.eventually coeff.data.lower_eq] with x hx
    dsimp only [z, a, b, g, h, Function.comp_apply]
    rw [hx, hprimary x, hopposite x]
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    ring
  have hs : s =ᶠ[nhds 0] c * g + q * h := by
    filter_upwards [heT.eventually coeff.data.upper_eq] with x hx
    dsimp only [s, c, q, g, h, Function.comp_apply]
    rw [hx, hprimary x, hopposite x]
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    ring
  have hgA : AnalyticAt ℝ g 0 :=
    analyticAt_analyticFourLinePrimaryGenerator
  have hhA : AnalyticAt ℝ h 0 :=
    analyticAt_analyticFourLineOppositeGenerator
  have haA : AnalyticAt ℝ a 0 := by
    have hout : AnalyticAt ℝ coeff.data.lowerPrimary (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        coeff.lowerPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hbA : AnalyticAt ℝ b 0 := by
    have hout : AnalyticAt ℝ coeff.data.lowerOpposite (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        coeff.lowerOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hcA : AnalyticAt ℝ c 0 := by
    have hout : AnalyticAt ℝ coeff.data.upperPrimary (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        coeff.upperPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hqA : AnalyticAt ℝ q 0 := by
    have hout : AnalyticAt ℝ coeff.data.upperOpposite (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        coeff.upperOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hzA : AnalyticAt ℝ z 0 :=
    ((haA.mul hgA).add (hbA.mul hhA)).congr hz.symm
  have hsA : AnalyticAt ℝ s 0 :=
    ((hcA.mul hgA).add (hqA.mul hhA)).congr hs.symm
  apply analyticPairColonCancellationAt_of_fourLine_generatorChange
    hzA hsA haA hbA hcA hqA hz hs
  simpa only [a, b, c, q, Function.comp_apply,
    ContinuousLinearEquiv.map_zero,
    TwoFaceFourLineCurrentNormalCoefficientData.determinant] using hcoeff

/-- Upper-current-primary colon cancellation after any passive-coordinate
standardization which leaves the two four-line generators unchanged. -/
theorem analyticPairColonCancellationAt_upperCurrent_of_standardization
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (e : SixNodeCubicGcdFourLineSource ≃L[ℝ]
      AnalyticFourLineHorizontalSource (P := ℝ))
    (hprimary : ∀ x,
      sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator (e.symm x) =
        analyticFourLinePrimaryGenerator x)
    (hopposite : ∀ x,
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator (e.symm x) =
        analyticFourLineOppositeGenerator x)
    (coeff : AnalyticTwoFaceFourLineCurrentNormalCoefficientData d
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (hcoeff : coeff.data.determinant 0 ≠ 0) :
    AnalyticPairColonCancellationAt
      (d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
          e.symm)
      (analyticFourLineHorizontalCoordinate (P := ℝ))
      (d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
          e.symm) 0 := by
  let g := analyticFourLinePrimaryGenerator (P := ℝ)
  let h := analyticFourLineOppositeGenerator (P := ℝ)
  let z := d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘ e.symm
  let s := d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘ e.symm
  let a := coeff.data.upperPrimary ∘ e.symm
  let b := coeff.data.upperOpposite ∘ e.symm
  let c := coeff.data.lowerPrimary ∘ e.symm
  let q := coeff.data.lowerOpposite ∘ e.symm
  have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
    simpa only [ContinuousLinearEquiv.map_zero] using
      (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
        (nhds (e.symm 0)))
  have hz : z =ᶠ[nhds 0] a * g + b * h := by
    filter_upwards [heT.eventually coeff.data.upper_eq] with x hx
    dsimp only [z, a, b, g, h, Function.comp_apply]
    rw [hx, hprimary x, hopposite x]
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    ring
  have hs : s =ᶠ[nhds 0] c * g + q * h := by
    filter_upwards [heT.eventually coeff.data.lower_eq] with x hx
    dsimp only [s, c, q, g, h, Function.comp_apply]
    rw [hx, hprimary x, hopposite x]
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    ring
  have hgA : AnalyticAt ℝ g 0 :=
    analyticAt_analyticFourLinePrimaryGenerator
  have hhA : AnalyticAt ℝ h 0 :=
    analyticAt_analyticFourLineOppositeGenerator
  have haA : AnalyticAt ℝ a 0 := by
    have hout : AnalyticAt ℝ coeff.data.upperPrimary (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        coeff.upperPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hbA : AnalyticAt ℝ b 0 := by
    have hout : AnalyticAt ℝ coeff.data.upperOpposite (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        coeff.upperOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hcA : AnalyticAt ℝ c 0 := by
    have hout : AnalyticAt ℝ coeff.data.lowerPrimary (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        coeff.lowerPrimary_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hqA : AnalyticAt ℝ q 0 := by
    have hout : AnalyticAt ℝ coeff.data.lowerOpposite (e.symm 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        coeff.lowerOpposite_analyticAt
    exact hout.comp (e.symm.analyticAt 0)
  have hzA : AnalyticAt ℝ z 0 :=
    ((haA.mul hgA).add (hbA.mul hhA)).congr hz.symm
  have hsA : AnalyticAt ℝ s 0 :=
    ((hcA.mul hgA).add (hqA.mul hhA)).congr hs.symm
  apply analyticPairColonCancellationAt_of_fourLine_generatorChange
    hzA hsA haA hbA hcA hqA hz hs
  have hneg :
      coeff.data.upperPrimary 0 * coeff.data.lowerOpposite 0 -
          coeff.data.upperOpposite 0 * coeff.data.lowerPrimary 0 =
        -coeff.data.determinant 0 := by
    simp only [TwoFaceFourLineCurrentNormalCoefficientData.determinant]
    ring
  simpa only [a, b, c, q, Function.comp_apply,
    ContinuousLinearEquiv.map_zero, hneg] using neg_ne_zero.mpr hcoeff

theorem lowerHorizontalLinearEquiv_symm_primaryGenerator
    (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
    sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator
        (sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv.symm x) =
      analyticFourLinePrimaryGenerator x := by
  rfl

theorem lowerHorizontalLinearEquiv_symm_oppositeGenerator
    (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
    sixNodeTwoFaceCubicGcdFourLineOppositeGenerator
        (sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv.symm x) =
      analyticFourLineOppositeGenerator x := by
  rfl

theorem upperHorizontalLinearEquiv_symm_primaryGenerator
    (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
    sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator
        (sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv.symm x) =
      analyticFourLinePrimaryGenerator x := by
  rfl

theorem upperHorizontalLinearEquiv_symm_oppositeGenerator
    (x : AnalyticFourLineHorizontalSource (P := ℝ)) :
    sixNodeTwoFaceCubicGcdFourLineOppositeGenerator
        (sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv.symm x) =
      analyticFourLineOppositeGenerator x := by
  rfl

/-- Lower raw chart with the generic horizontal four-line source as
domain. -/
def twoFaceLowerRawHorizontalFourLineChart
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    AnalyticFourLineHorizontalSource (P := ℝ) →
      SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta :=
  d.twoFaceLowerRawFourLineChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
    sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv.symm

/-- Selected local inverse of the lower standardized raw chart. -/
noncomputable def twoFaceLowerRawHorizontalFourLineChartInverse
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →
      AnalyticFourLineHorizontalSource (P := ℝ) :=
  sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv ∘
    d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed

/-- Upper raw chart. It is the lower raw chart followed by the
involution which exchanges the two signed amplitudes. -/
def twoFaceUpperRawHorizontalFourLineChart
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    AnalyticFourLineHorizontalSource (P := ℝ) →
      SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta :=
  sixNodeSignedEndpointTwoFaceReturnCoefficientSwap ∘
    d.twoFaceLowerRawFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
      sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv.symm

/-- Selected local inverse of the upper standardized raw chart. -/
noncomputable def twoFaceUpperRawHorizontalFourLineChartInverse
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →
      AnalyticFourLineHorizontalSource (P := ℝ) :=
  sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv ∘
    d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
      sixNodeSignedEndpointTwoFaceReturnCoefficientSwap

/-- The concrete analytic current-normal coefficient matrix, together with
its nonzero base determinant, gives both exact raw colon statements. -/
theorem analyticPairColonCancellationAt_rawCurrentNormals_of_coefficientData
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (coeff : AnalyticTwoFaceFourLineCurrentNormalCoefficientData d
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (hcoeff : coeff.data.determinant 0 ≠ 0) :
    AnalyticPairColonCancellationAt
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot)
        (fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦ p.2)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) 0 ∧
      AnalyticPairColonCancellationAt
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot)
        (fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦ p.2)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) 0 := by
  constructor
  · let e := sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv
    let chart := d.twoFaceLowerRawHorizontalFourLineChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    let inv := d.twoFaceLowerRawHorizontalFourLineChartInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
        hdet henergy hfixed
    have hsource := d.analyticPairColonCancellationAt_lowerCurrent_of_standardization
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed e
        lowerHorizontalLinearEquiv_symm_primaryGenerator
        lowerHorizontalLinearEquiv_symm_oppositeGenerator coeff hcoeff
    have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
          (nhds (e.symm 0)))
    have hamp := heT.eventually
      (d.eventually_twoFaceFourLineChart_amplitudes
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    have hyEq :
        ((fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
            p.2) ∘ chart) =ᶠ[nhds 0]
          analyticFourLineHorizontalCoordinate := by
      filter_upwards [hamp] with x hx
      have hx' := congrArg Prod.snd hx
      have hcoord : (e.symm x).1.1.1 1 = x.1.1.1.2 := by
        rfl
      rw [hcoord] at hx'
      simpa only [chart, twoFaceLowerRawHorizontalFourLineChart,
        Function.comp_apply, twoFaceLowerRawFourLineChart,
        sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
        e, sixNodeTwoFaceFourLineLowerHorizontalLinearEquiv,
        analyticFourLineHorizontalCoordinate] using hx'
    have hsEq :
        (sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot ∘ chart) =ᶠ[nhds 0]
          (d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
              e.symm) := by
      filter_upwards [] with x
      rfl
    have hzEq :
        (sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot ∘ chart) =ᶠ[nhds 0]
          (d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
              e.symm) := by
      filter_upwards [] with x
      rfl
    have hcolonPull := hsource.congr_eventuallyEq hsEq hyEq hzEq
    have hchartA : AnalyticAt ℝ chart 0 := by
      have houter := d.twoFaceLowerRawFourLineChart_analyticAt
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
      have houter' : AnalyticAt ℝ
          (d.twoFaceLowerRawFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
          (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using houter
      simpa only [chart, twoFaceLowerRawHorizontalFourLineChart] using
        houter'.comp (e.symm.analyticAt 0)
    have hinvA : AnalyticAt ℝ inv 0 := by
      have hinner := d.twoFaceLowerRawFourLineChartInverse_analyticAt
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
          hdet henergy hfixed
      have houter : AnalyticAt ℝ e
          (d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0) :=
        e.analyticAt _
      simpa only [inv, twoFaceLowerRawHorizontalFourLineChartInverse] using
        houter.comp hinner
    have hchart0 : chart 0 = 0 := by
      simp [chart, twoFaceLowerRawHorizontalFourLineChart]
    have hinv0 : inv 0 = 0 := by
      simp [inv, twoFaceLowerRawHorizontalFourLineChartInverse]
    have hright : chart ∘ inv =ᶠ[nhds 0] id := by
      have hraw := d.eventually_twoFaceLowerRawFourLineChart_rightInverse
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
          hdet henergy hfixed
      filter_upwards [hraw] with p hp
      simpa only [chart, inv, twoFaceLowerRawHorizontalFourLineChart,
        twoFaceLowerRawHorizontalFourLineChartInverse, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply, id_eq] using hp
    exact analyticPairColonCancellationAt_of_comp_chart
      hchartA hinvA hchart0 hinv0 hright hcolonPull

  · let e := sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv
    let chart := d.twoFaceUpperRawHorizontalFourLineChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    let inv := d.twoFaceUpperRawHorizontalFourLineChartInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
        hdet henergy hfixed
    have hsource := d.analyticPairColonCancellationAt_upperCurrent_of_standardization
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed e
        upperHorizontalLinearEquiv_symm_primaryGenerator
        upperHorizontalLinearEquiv_symm_oppositeGenerator coeff hcoeff
    have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
      simpa only [ContinuousLinearEquiv.map_zero] using
        (e.symm.continuousAt.tendsto : Tendsto e.symm (nhds 0)
          (nhds (e.symm 0)))
    have hamp := heT.eventually
      (d.eventually_twoFaceFourLineChart_amplitudes
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    have hyEq :
        ((fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
            p.2) ∘ chart) =ᶠ[nhds 0]
          analyticFourLineHorizontalCoordinate := by
      filter_upwards [hamp] with x hx
      have hx' := congrArg Prod.fst hx
      have hcoord : (e.symm x).1.1.1 0 = x.1.1.1.2 := by
        rfl
      rw [hcoord] at hx'
      simpa only [chart, twoFaceUpperRawHorizontalFourLineChart,
        Function.comp_apply, twoFaceLowerRawFourLineChart,
        sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply,
        sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
        e, sixNodeTwoFaceFourLineUpperHorizontalLinearEquiv,
        analyticFourLineHorizontalCoordinate] using hx'
    have hsEq :
        (sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot ∘ chart) =ᶠ[nhds 0]
          (d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
              e.symm) := by
      filter_upwards [] with x
      rfl
    have hzEq :
        (sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot ∘ chart) =ᶠ[nhds 0]
          (d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
              e.symm) := by
      filter_upwards [] with x
      rfl
    have hcolonPull := hsource.congr_eventuallyEq hsEq hyEq hzEq
    have hchartA : AnalyticAt ℝ chart 0 := by
      have hraw := d.twoFaceLowerRawFourLineChart_analyticAt
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
      have hraw' : AnalyticAt ℝ
          (d.twoFaceLowerRawFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
          (e.symm 0) := by
        simpa only [ContinuousLinearEquiv.map_zero] using hraw
      have hinner := hraw'.comp (e.symm.analyticAt 0)
      have hswap : AnalyticAt ℝ
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
            (gamma := gamma) (beta := beta))
          ((d.twoFaceLowerRawFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
              e.symm) 0) := by
        simpa only [Function.comp_apply, ContinuousLinearEquiv.map_zero,
          d.twoFaceLowerRawFourLineChart_zero] using
            (analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
              (gamma := gamma) (beta := beta))
      simpa only [chart, twoFaceUpperRawHorizontalFourLineChart,
        Function.comp_def] using hswap.comp hinner
    have hinvA : AnalyticAt ℝ inv 0 := by
      have hswap := analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
        (gamma := gamma) (beta := beta)
      have hraw := d.twoFaceLowerRawFourLineChartInverse_analyticAt
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
          hdet henergy hfixed
      have hrawAt : AnalyticAt ℝ
          (d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
            (gamma := gamma) (beta := beta) 0) := by
        simpa only [sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero] using hraw
      have hinner := hrawAt.comp hswap
      have houter : AnalyticAt ℝ e
          ((d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
              hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed ∘
            sixNodeSignedEndpointTwoFaceReturnCoefficientSwap) 0) := e.analyticAt _
      simpa only [inv, twoFaceUpperRawHorizontalFourLineChartInverse,
        Function.comp_def] using houter.comp hinner
    have hchart0 : chart 0 = 0 := by
      simp [chart, twoFaceUpperRawHorizontalFourLineChart]
    have hinv0 : inv 0 = 0 := by
      simp [inv, twoFaceUpperRawHorizontalFourLineChartInverse]
    have hswapT : Tendsto
        (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
          (gamma := gamma) (beta := beta)) (nhds 0) (nhds 0) := by
      simpa only [sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero] using
        (analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
          (gamma := gamma) (beta := beta)).continuousAt.tendsto
    have hraw := hswapT.eventually
      (d.eventually_twoFaceLowerRawFourLineChart_rightInverse
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
          hdet henergy hfixed)
    have hright : chart ∘ inv =ᶠ[nhds 0] id := by
      filter_upwards [hraw] with p hp
      simpa only [chart, inv, twoFaceUpperRawHorizontalFourLineChart,
        twoFaceUpperRawHorizontalFourLineChartInverse, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply,
        sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_involutive, id_eq] using
          congrArg (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
            (gamma := gamma) (beta := beta)) hp
    exact analyticPairColonCancellationAt_of_comp_chart
      hchartA hinvA hchart0 hinv0 hright hcolonPull

end SixNodeCubicGcdSplitRootData

end

end ProofProject
