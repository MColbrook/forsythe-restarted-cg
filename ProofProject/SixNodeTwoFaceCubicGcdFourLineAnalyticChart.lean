module

public import ProofProject.SixNodeTwoFaceCubicGcdFourLineRawChart
public import ProofProject.SixNodeSignedSourceAnalyticOuterAdapter

@[expose] public section


namespace ProofProject

noncomputable section

open Polynomial

theorem analyticAt_sixNodeTwoFacePSignedCoordinateMap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    AnalyticAt ℝ
      (sixNodeTwoFacePSignedCoordinateMap lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeSignedEndpointWeight base gamma beta pivot origin
  have hP : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (fun j : Fin 3 ↦
          (sixNodeCanonicalCubic lam (W p)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ))) origin := by
    rw [analyticAt_pi_iff]
    intro j
    have hout : AnalyticAt ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ))
        (W origin) := by
      simpa [W, origin] using
        (analyticAt_sixNodeCanonicalCubic_coeff hdet (j : ℕ))
    exact (hout.comp hW).sub analyticAt_const
  have hamp : AnalyticAt ℝ
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ p.2)
      origin := analyticAt_snd
  exact hP.prod hamp

theorem analyticAt_sixNodeTwoFacePSignedCoordinateInverse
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
    AnalyticAt ℝ
      (sixNodeTwoFacePSignedCoordinateInverse
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  let f := sixNodeTwoFacePSignedCoordinateMap lam base gamma beta pivot
  let x₀ := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let hC : ContDiffAt ℝ ⊤ f x₀ :=
    contDiffAt_sixNodeTwoFacePSignedCoordinateMap hdet
  let hD : HasFDerivAt f
      (sixNodeTwoFacePSignedCoordinateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed :
          SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ]
            SixNodeTwoFacePSignedCoordinateSpace) x₀ :=
    hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph f hD hn
  have hx₀ : x₀ ∈ e.source :=
    hC.mem_toOpenPartialHomeomorph_source hD hn
  have hA : AnalyticAt ℝ f x₀ :=
    analyticAt_sixNodeTwoFacePSignedCoordinateMap hdet
  have hderiv : fderiv ℝ f x₀ =
      (sixNodeTwoFacePSignedCoordinateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed :
          SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ]
            SixNodeTwoFacePSignedCoordinateSpace) := hD.fderiv
  have hinv := e.analyticAt_symm' hx₀ hA hderiv
  have hbase : f x₀ = 0 := by
    exact sixNodeTwoFacePSignedCoordinateMap_zero
      lam base gamma beta pivot
  have hebase : e x₀ = 0 := by
    change f x₀ = 0
    exact hbase
  rw [hebase] at hinv
  change AnalyticAt ℝ
    (sixNodeTwoFacePSignedCoordinateInverse
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0
  simpa only [sixNodeTwoFacePSignedCoordinateInverse, e, hC, hD, f, x₀,
    ContDiffAt.toOpenPartialHomeomorph, ContDiffAt.localInverse,
    HasStrictFDerivAt.localInverse_def] using hinv

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

private theorem three_linear_factors_coeff_zero
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 0 =
      -(x * y * z) := by
  simp [Polynomial.coeff_mul]

private theorem three_linear_factors_coeff_one
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 1 =
      x * y + x * z + y * z := by
  rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_mul_X_sub_C]
  rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
  simp
  ring

private theorem three_linear_factors_coeff_two
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 2 =
      -(x + y + z) := by
  have hp₁ : ((X - C x) * (X - C y)).coeff 1 = -(x + y) := by
    rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
    simp
    ring
  have hp₂ : ((X - C x) * (X - C y)).coeff 2 = 1 := by
    rw [show 2 = 1 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  rw [show 2 = 1 + 1 by norm_num, Polynomial.coeff_mul_X_sub_C]
  rw [hp₁, hp₂]
  ring

theorem positiveCubicCoefficientMap_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    AnalyticAt ℝ d.positiveCubicCoefficientMap 0 := by
  let t₀ : (Fin 3 → ℝ) → ℝ := fun q ↦ d.root (q 0) 0
  let t₁ : (Fin 3 → ℝ) → ℝ := fun q ↦ d.root (q 1) 2
  let t₂ : (Fin 3 → ℝ) → ℝ := fun q ↦ d.root (q 2) 4
  have hcoord₀ : AnalyticAt ℝ (fun q : Fin 3 → ℝ ↦ q 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).analyticAt 0
  have hcoord₁ : AnalyticAt ℝ (fun q : Fin 3 → ℝ ↦ q 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).analyticAt 0
  have hcoord₂ : AnalyticAt ℝ (fun q : Fin 3 → ℝ ↦ q 2) 0 :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).analyticAt 0
  have ht₀ : AnalyticAt ℝ t₀ 0 := by
    change AnalyticAt ℝ
      ((fun q : ℝ ↦ d.root q 0) ∘ fun q : Fin 3 → ℝ ↦ q 0) 0
    exact AnalyticAt.comp (g := fun q : ℝ ↦ d.root q 0)
      (f := fun q : Fin 3 → ℝ ↦ q 0) (d.root_analyticAt 0) hcoord₀
  have ht₁ : AnalyticAt ℝ t₁ 0 := by
    change AnalyticAt ℝ
      ((fun q : ℝ ↦ d.root q 2) ∘ fun q : Fin 3 → ℝ ↦ q 1) 0
    exact AnalyticAt.comp (g := fun q : ℝ ↦ d.root q 2)
      (f := fun q : Fin 3 → ℝ ↦ q 1) (d.root_analyticAt 2) hcoord₁
  have ht₂ : AnalyticAt ℝ t₂ 0 := by
    change AnalyticAt ℝ
      ((fun q : ℝ ↦ d.root q 4) ∘ fun q : Fin 3 → ℝ ↦ q 2) 0
    exact AnalyticAt.comp (g := fun q : ℝ ↦ d.root q 4)
      (f := fun q : Fin 3 → ℝ ↦ q 2) (d.root_analyticAt 4) hcoord₂
  have hroot₀ : d.root 0 0 = r₀ := by
    simpa using congrFun d.root_zero 0
  have hroot₁ : d.root 0 2 = r₁ := by
    simpa using congrFun d.root_zero 2
  have hroot₂ : d.root 0 4 = r₂ := by
    simpa using congrFun d.root_zero 4
  rw [analyticAt_pi_iff]
  intro j
  fin_cases j
  · have heq :
        (fun q ↦ d.positiveCubicCoefficientMap q (0 : Fin 3)) =
          fun q ↦ -(t₀ q * t₁ q * t₂ q) + r₀ * r₁ * r₂ := by
      funext q
      simp only [positiveCubicCoefficientMap, positiveCubic]
      change
        ((X - C (d.root (q 0) 0)) * (X - C (d.root (q 1) 2)) *
            (X - C (d.root (q 2) 4))).coeff 0 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 0 = _
      rw [three_linear_factors_coeff_zero,
        three_linear_factors_coeff_zero, hroot₀, hroot₁,
        hroot₂]
      simp only [t₀, t₁, t₂]
      ring
    change AnalyticAt ℝ
      (fun q ↦ d.positiveCubicCoefficientMap q (0 : Fin 3)) 0
    rw [heq]
    fun_prop
  · have heq :
        (fun q ↦ d.positiveCubicCoefficientMap q (1 : Fin 3)) =
          fun q ↦
            t₀ q * t₁ q + t₀ q * t₂ q + t₁ q * t₂ q -
              (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) := by
      funext q
      simp only [positiveCubicCoefficientMap, positiveCubic]
      change
        ((X - C (d.root (q 0) 0)) * (X - C (d.root (q 1) 2)) *
            (X - C (d.root (q 2) 4))).coeff 1 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 1 = _
      rw [three_linear_factors_coeff_one,
        three_linear_factors_coeff_one, hroot₀, hroot₁,
        hroot₂]
    change AnalyticAt ℝ
      (fun q ↦ d.positiveCubicCoefficientMap q (1 : Fin 3)) 0
    rw [heq]
    fun_prop
  · have heq :
        (fun q ↦ d.positiveCubicCoefficientMap q (2 : Fin 3)) =
          fun q ↦ -(t₀ q + t₁ q + t₂ q) + (r₀ + r₁ + r₂) := by
      funext q
      simp only [positiveCubicCoefficientMap, positiveCubic]
      change
        ((X - C (d.root (q 0) 0)) * (X - C (d.root (q 1) 2)) *
            (X - C (d.root (q 2) 4))).coeff 2 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 2 = _
      rw [three_linear_factors_coeff_two,
        three_linear_factors_coeff_two, hroot₀, hroot₁,
        hroot₂]
      simp only [t₀, t₁, t₂]
      ring
    change AnalyticAt ℝ
      (fun q ↦ d.positiveCubicCoefficientMap q (2 : Fin 3)) 0
    rw [heq]
    fun_prop

theorem twoFaceRootAmplitudeStateMap_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    AnalyticAt ℝ d.twoFaceRootAmplitudeStateMap 0 := by
  have hfst : AnalyticAt ℝ
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.1) 0 :=
    analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦
        d.positiveCubicCoefficientMap p.1) 0 :=
    AnalyticAt.comp
      (g := d.positiveCubicCoefficientMap)
      (f := fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.1)
      d.positiveCubicCoefficientMap_analyticAt hfst
  have ha : AnalyticAt ℝ
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.2) 0 :=
    analyticAt_snd
  exact hq.prod ha

theorem twoFaceRootAmplitudeChart_analyticAt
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
    AnalyticAt ℝ
      (d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout := analyticAt_sixNodeTwoFacePSignedCoordinateInverse
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hout' : AnalyticAt ℝ
      (sixNodeTwoFacePSignedCoordinateInverse
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (d.twoFaceRootAmplitudeStateMap 0) := by
    simpa only [d.twoFaceRootAmplitudeStateMap_zero] using hout
  exact hout'.comp d.twoFaceRootAmplitudeStateMap_analyticAt

theorem twoFaceFourLineChart_analyticAt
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
    AnalyticAt ℝ
      (d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout := d.twoFaceRootAmplitudeChart_analyticAt
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hout' : AnalyticAt ℝ
      (d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0) := by
    simpa only [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude_zero] using hout
  have hinner : AnalyticAt ℝ
      sixNodeTwoFaceCubicGcdFourLineToRootAmplitude 0 := by
    exact sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv.analyticAt 0
  exact hout'.comp hinner

theorem twoFaceLowerRawFourLineChart_analyticAt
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
    AnalyticAt ℝ
      (d.twoFaceLowerRawFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout : AnalyticAt ℝ
      (sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta)
      (d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0) :=
    (sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta).analyticAt _
  exact hout.comp
    (d.twoFaceFourLineChart_analyticAt
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)

end SixNodeCubicGcdSplitRootData

end

end ProofProject
