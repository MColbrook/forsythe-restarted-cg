module

public import ProofProject.SixNodeTwoFacePSignedStateChart
public import ProofProject.SixNodePositiveCubicGcdFourLineChart

@[expose] public section


/-!
# Signed four-line coordinates on a two-face cubic-gcd chart

The three signed Morse-root parameters determine the incoming cubic. The
other two source coordinates are the signed amplitudes at the two
omitted nodes. Composing this block-diagonal state map with the signed
incoming-cubic inverse gives an five-dimensional endpoint chart.
The final linear reparameterization retains the four allocation generators
`((b-c-d) * b, c * d)`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Three signed cubic roots followed by the two endpoint amplitudes. -/
abbrev SixNodeTwoFaceCubicGcdRootAmplitudeSource :=
  (Fin 3 → ℝ) × (ℝ × ℝ)

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Centered incoming-cubic coefficients and the endpoint
amplitudes. -/
def twoFaceRootAmplitudeStateMap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    SixNodeTwoFaceCubicGcdRootAmplitudeSource →
      SixNodeTwoFacePSignedCoordinateSpace :=
  fun p ↦ (d.positiveCubicCoefficientMap p.1, p.2)

@[simp]
theorem twoFaceRootAmplitudeStateMap_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.twoFaceRootAmplitudeStateMap 0 = 0 := by
  simp [twoFaceRootAmplitudeStateMap]

/-- Block-diagonal first jet of the root/amplitude state map. -/
noncomputable def twoFaceRootAmplitudeStateLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    SixNodeTwoFaceCubicGcdRootAmplitudeSource ≃L[ℝ]
      SixNodeTwoFacePSignedCoordinateSpace :=
  (d.positiveCubicCoefficientLinearEquiv
    hr₀r₁ hr₀r₂ hr₁r₂).prodCongr
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))

theorem hasFDerivAt_twoFaceRootAmplitudeStateMap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    HasFDerivAt d.twoFaceRootAmplitudeStateMap
      (d.twoFaceRootAmplitudeStateLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
        SixNodeTwoFaceCubicGcdRootAmplitudeSource →L[ℝ]
          SixNodeTwoFacePSignedCoordinateSpace) 0 := by
  have hq : HasFDerivAt
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦
        d.positiveCubicCoefficientMap p.1)
      (d.positiveCubicCoefficientFDeriv.comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (ℝ × ℝ))) 0 :=
    d.hasFDerivAt_positiveCubicCoefficientMap.comp
      (f := fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.1) 0
      (ContinuousLinearMap.fst ℝ
        (Fin 3 → ℝ) (ℝ × ℝ)).hasFDerivAt
  have ha : HasFDerivAt
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.2)
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × ℝ)) 0 :=
    (ContinuousLinearMap.snd ℝ
      (Fin 3 → ℝ) (ℝ × ℝ)).hasFDerivAt
  have hpair := hq.prodMk ha
  have hlinear :
      (d.twoFaceRootAmplitudeStateLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
        SixNodeTwoFaceCubicGcdRootAmplitudeSource →L[ℝ]
          SixNodeTwoFacePSignedCoordinateSpace) =
      (d.positiveCubicCoefficientFDeriv.comp
        (ContinuousLinearMap.fst ℝ
          (Fin 3 → ℝ) (ℝ × ℝ))).prod
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · change
        (d.positiveCubicCoefficientLinearEquiv
          hr₀r₁ hr₀r₂ hr₁r₂ :
            (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) p.1 =
          d.positiveCubicCoefficientFDeriv p.1
      rw [d.positiveCubicCoefficientLinearEquiv_coe]
    · rfl
  rw [hlinear]
  exact hpair

theorem twoFaceRootAmplitudeStateMap_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ContDiffAt ℝ ⊤ d.twoFaceRootAmplitudeStateMap 0 := by
  have hq : ContDiffAt ℝ ⊤
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦
        d.positiveCubicCoefficientMap p.1) 0 :=
    d.positiveCubicCoefficientMap_contDiffAt.comp
      (f := fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.1) 0
      (by fun_prop)
  have ha : ContDiffAt ℝ ⊤
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.2) 0 := by
    fun_prop
  exact hq.prodMk ha

/-- Root/amplitude parameters expressed in the signed two-face
weight chart. -/
noncomputable def twoFaceRootAmplitudeChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) :
    SixNodeSignedEndpointWeightChartSpace gamma beta :=
  sixNodeTwoFacePSignedCoordinateInverse
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
      (d.twoFaceRootAmplitudeStateMap p)

@[simp]
theorem twoFaceRootAmplitudeChart_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
  simp [twoFaceRootAmplitudeChart]

theorem twoFaceRootAmplitudeChart_contDiffAt_twelve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout := contDiffAt_sixNodeTwoFacePSignedCoordinateInverse_twelve
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hout' : ContDiffAt ℝ 12
      (sixNodeTwoFacePSignedCoordinateInverse
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (d.twoFaceRootAmplitudeStateMap 0) := by
    simpa only [d.twoFaceRootAmplitudeStateMap_zero] using hout
  exact hout'.comp 0
    (d.twoFaceRootAmplitudeStateMap_contDiffAt.of_le (by norm_num))

theorem twoFaceRootAmplitudeChart_contDiffAt_top
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
      (d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout := contDiffAt_sixNodeTwoFacePSignedCoordinateInverse_top
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hout' : ContDiffAt ℝ ⊤
      (sixNodeTwoFacePSignedCoordinateInverse
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (d.twoFaceRootAmplitudeStateMap 0) := by
    simpa only [d.twoFaceRootAmplitudeStateMap_zero] using hout
  exact hout'.comp 0 d.twoFaceRootAmplitudeStateMap_contDiffAt

/-- Exact invertible first jet of the signed root/amplitude chart. -/
noncomputable def twoFaceRootAmplitudeChartLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeTwoFaceCubicGcdRootAmplitudeSource ≃L[ℝ]
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
  (d.twoFaceRootAmplitudeStateLinearEquiv
    hr₀r₁ hr₀r₂ hr₁r₂).trans
      (sixNodeTwoFacePSignedCoordinateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed).symm

theorem hasFDerivAt_twoFaceRootAmplitudeChart_equiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (d.twoFaceRootAmplitudeChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed :
        SixNodeTwoFaceCubicGcdRootAmplitudeSource →L[ℝ]
          SixNodeSignedEndpointWeightChartSpace gamma beta) 0 := by
  have hinv := hasFDerivAt_sixNodeTwoFacePSignedCoordinateInverse
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hinv' : HasFDerivAt
      (sixNodeTwoFacePSignedCoordinateInverse
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      ((sixNodeTwoFacePSignedCoordinateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed).symm :
          SixNodeTwoFacePSignedCoordinateSpace →L[ℝ]
            SixNodeSignedEndpointWeightChartSpace gamma beta)
      (d.twoFaceRootAmplitudeStateMap 0) := by
    simpa only [d.twoFaceRootAmplitudeStateMap_zero] using hinv
  exact hinv'.comp 0
    (d.hasFDerivAt_twoFaceRootAmplitudeStateMap hr₀r₁ hr₀r₂ hr₁r₂)

end SixNodeCubicGcdSplitRootData

/-! ## Four-line reparameterization -/

/-- Four-line coordinates expressed as signed two-face root/amplitude
coordinates. The passive pair is now the two amplitudes. -/
def sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
    (x : SixNodeCubicGcdFourLineSource) :
    SixNodeTwoFaceCubicGcdRootAmplitudeSource :=
  (![x.1.1.2 + x.1.2,
      x.1.1.2 - x.1.2,
      2 * x.2 - x.1.1.2 - x.1.2],
    (x.1.1.1 0, x.1.1.1 1))

noncomputable def sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeTwoFaceCubicGcdRootAmplitudeSource :=
  ({
    toFun := sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
    invFun := fun p ↦
      (((![p.2.1, p.2.2], (p.1 0 + p.1 1) / 2),
          (p.1 0 - p.1 1) / 2),
        (p.1 2 + p.1 0) / 2)
    left_inv := by
      intro x
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · funext i
            fin_cases i <;>
              simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude]
          · simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude] <;> ring
        · simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude] <;> ring
      · simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude]
    right_inv := by
      intro p
      apply Prod.ext
      · funext i
        fin_cases i <;>
          simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude] <;> ring
      · apply Prod.ext <;>
          simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude]
    map_add' := by
      intro x y
      apply Prod.ext
      · funext i
        fin_cases i <;>
          simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude] <;> ring
      · apply Prod.ext <;>
          simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude]
    map_smul' := by
      intro c x
      apply Prod.ext
      · funext i
        fin_cases i <;>
          simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude] <;> ring
      · apply Prod.ext <;>
          simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude]
  } : SixNodeCubicGcdFourLineSource ≃ₗ[ℝ]
      SixNodeTwoFaceCubicGcdRootAmplitudeSource).toContinuousLinearEquiv

@[simp]
theorem sixNodeTwoFaceCubicGcdFourLineToRootAmplitude_zero :
    sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0 = 0 := by
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude]
  · simp [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude]

theorem hasFDerivAt_sixNodeTwoFaceCubicGcdFourLineToRootAmplitude :
    HasFDerivAt sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
      (sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeTwoFaceCubicGcdRootAmplitudeSource) 0 :=
  sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv.hasFDerivAt

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The signed two-face chart in four-line coordinates. -/
def twoFaceFourLineChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) :
    SixNodeSignedEndpointWeightChartSpace gamma beta :=
  d.twoFaceRootAmplitudeChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
      (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude x)

@[simp]
theorem twoFaceFourLineChart_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
  simp [twoFaceFourLineChart]

theorem twoFaceFourLineChart_contDiffAt_twelve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout := d.twoFaceRootAmplitudeChart_contDiffAt_twelve
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hinner : ContDiffAt ℝ 12
      sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0 :=
    sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv.contDiff.contDiffAt
  have hout' : ContDiffAt ℝ 12
      (d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0) := by
    simpa only [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude_zero] using hout
  exact hout'.comp 0 hinner

theorem twoFaceFourLineChart_contDiffAt_top
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
      (d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout := d.twoFaceRootAmplitudeChart_contDiffAt_top
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hinner : ContDiffAt ℝ ⊤
      sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0 :=
    sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv.contDiff.contDiffAt
  have hout' : ContDiffAt ℝ ⊤
      (d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0) := by
    simpa only [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude_zero] using hout
  exact hout'.comp 0 hinner

/-- Exact invertible first jet of the signed two-face four-line chart. -/
noncomputable def twoFaceFourLineChartLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
  sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv.trans
    (d.twoFaceRootAmplitudeChartLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed)

theorem hasFDerivAt_twoFaceFourLineChart_equiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (d.twoFaceFourLineChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeSignedEndpointWeightChartSpace gamma beta) 0 := by
  have hout := d.hasFDerivAt_twoFaceRootAmplitudeChart_equiv
    hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
      hsum hdet henergy hfixed
  have hout' : HasFDerivAt
      (d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (d.twoFaceRootAmplitudeChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed :
        SixNodeTwoFaceCubicGcdRootAmplitudeSource →L[ℝ]
          SixNodeSignedEndpointWeightChartSpace gamma beta)
      (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0) := by
    simpa only [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude_zero] using hout
  exact hout'.comp 0
    hasFDerivAt_sixNodeTwoFaceCubicGcdFourLineToRootAmplitude

end SixNodeCubicGcdSplitRootData

end

end ProofProject
