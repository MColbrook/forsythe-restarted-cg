module

public import ProofProject.SixNodeOneFaceCubicGcdFourLineChart
public import ProofProject.SixNodeOneFaceCubicGcdFixedForwardConditional
public import ProofProject.SixNodeOneFaceMovingNormalJets
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticChart

@[expose] public section


/-!
# Analyticity of the signed one-face cubic-gcd four-line chart

The one-face `(P,K,x)` coordinate map is analytic, and its chosen smooth
local inverse is the inverse of an analytic open partial homeomorphism.
Consequently the root/`K` and four-line charts used at the cubic-gcd corner
are analytic. This removes chart regularity from the colon-cancellation problem.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- The centered signed one-face `(P,K,x)` coordinate map is analytic at the
one-face origin. -/
theorem analyticAt_sixNodeOneFacePKSignedCoordinateMap
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    AnalyticAt ℝ
      (sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  have hP : AnalyticAt ℝ
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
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
  have hK : AnalyticAt ℝ
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        (sixNodeExplicitRecoveredQuadratic lam (W p)).coeff 1 -
          (sixNodeExplicitRecoveredQuadratic lam base).coeff 1) origin := by
    have hout : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1)
        (W origin) := by
      simpa [W, origin] using
        (analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
          hlam hdet henergy 1)
    exact (hout.comp hW).sub analyticAt_const
  have hx : AnalyticAt ℝ
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin :=
    analyticAt_snd
  exact (hP.prod hK).prod hx

/-- The selected local inverse of the signed one-face `(P,K,x)` coordinate
map is analytic at the coefficient origin. -/
theorem analyticAt_sixNodeOneFacePKSignedCoordinateInverse
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (sixNodeOneFacePKSignedCoordinateInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  let f := sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
  let x₀ := sixNodeOneFaceWeightChartOrigin alpha
  let hC : ContDiffAt ℝ ⊤ f x₀ :=
    contDiffAt_sixNodeOneFacePKSignedCoordinateMap hlam hdet henergy
  let hD : HasFDerivAt f
      (sixNodeOneFacePKSignedCoordinateLinearEquiv
        hlam hap hbaseAlpha hsum hdet henergy hfixed :
          SixNodeOneFaceWeightChartSpace alpha →L[ℝ]
            SixNodeOneFacePKSignedCoordinateSpace) x₀ :=
    hasFDerivAt_sixNodeOneFacePKSignedCoordinateMap
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph f hD hn
  have hx₀ : x₀ ∈ e.source :=
    hC.mem_toOpenPartialHomeomorph_source hD hn
  have hA : AnalyticAt ℝ f x₀ :=
    analyticAt_sixNodeOneFacePKSignedCoordinateMap hlam hdet henergy
  have hderiv : fderiv ℝ f x₀ =
      (sixNodeOneFacePKSignedCoordinateLinearEquiv
        hlam hap hbaseAlpha hsum hdet henergy hfixed :
          SixNodeOneFaceWeightChartSpace alpha →L[ℝ]
            SixNodeOneFacePKSignedCoordinateSpace) := hD.fderiv
  have hinv := e.analyticAt_symm' hx₀ hA hderiv
  have hbase : f x₀ = 0 :=
    sixNodeOneFacePKSignedCoordinateMap_zero lam base alpha pivot
  have hebase : e x₀ = 0 := by
    change f x₀ = 0
    exact hbase
  rw [hebase] at hinv
  change AnalyticAt ℝ
    (sixNodeOneFacePKSignedCoordinateInverse
      hlam hap hbaseAlpha hsum hdet henergy hfixed) 0
  simpa only [sixNodeOneFacePKSignedCoordinateInverse, e, hC, hD, f, x₀,
    ContDiffAt.toOpenPartialHomeomorph, ContDiffAt.localInverse,
    HasStrictFDerivAt.localInverse_def] using hinv

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The signed one-face root/`K` state map is analytic. -/
theorem oneFaceRootKStateMap_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    AnalyticAt ℝ d.oneFaceRootKStateMap 0 := by
  have hfst : AnalyticAt ℝ
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1) 0 :=
    analyticAt_fst
  have hroot : AnalyticAt ℝ
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.1) 0 :=
    analyticAt_fst.comp hfst
  have hq : AnalyticAt ℝ
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦
        d.positiveCubicCoefficientMap p.1.1) 0 :=
    AnalyticAt.comp
      (g := d.positiveCubicCoefficientMap)
      (f := fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.1)
      d.positiveCubicCoefficientMap_analyticAt hroot
  have hk : AnalyticAt ℝ
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  have hx : AnalyticAt ℝ
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.2) 0 :=
    analyticAt_snd
  exact (hq.prod hk).prod hx

/-- The signed one-face cubic-root/`K` chart is analytic at the tied point. -/
theorem oneFaceRootKChart_analyticAt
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
    AnalyticAt ℝ
      (d.oneFaceRootKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout := analyticAt_sixNodeOneFacePKSignedCoordinateInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hout' : AnalyticAt ℝ
      (sixNodeOneFacePKSignedCoordinateInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceRootKStateMap 0) := by
    simpa only [d.oneFaceRootKStateMap_zero] using hout
  exact hout'.comp d.oneFaceRootKStateMap_analyticAt

/-- The signed one-face four-line chart is analytic at the tied point. -/
theorem oneFaceFourLineChart_analyticAt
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
    AnalyticAt ℝ
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout := d.oneFaceRootKChart_analyticAt
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hout' : AnalyticAt ℝ
      (d.oneFaceRootKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceCubicGcdFourLineToRootK 0) := by
    simpa only [sixNodeOneFaceCubicGcdFourLineToRootK_zero] using hout
  exact hout'.comp
    (sixNodeOneFaceCubicGcdFourLineRootKLinearEquiv.analyticAt 0)

/-- The two current root normals pulled back to the one-face four-line chart
are analytic. -/
theorem oneFaceFourLineCurrentMovingNormals_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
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
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    AnalyticAt ℝ
        (d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy
            hfixed) 0 ∧
      AnalyticAt ℝ
        (d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy
            hfixed) 0 := by
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hchart : AnalyticAt ℝ chart 0 :=
    d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hchart0 : chart 0 = sixNodeOneFaceWeightChartOrigin alpha :=
    d.oneFaceFourLineChart_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  obtain ⟨hlower, hupper⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs
  have hlowerAt : AnalyticAt ℝ
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (chart 0) := by
    rw [hchart0]
    exact hlower
  have hupperAt : AnalyticAt ℝ
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (chart 0) := by
    rw [hchart0]
    exact hupper
  exact ⟨hlowerAt.comp hchart, hupperAt.comp hchart⟩

end SixNodeCubicGcdSplitRootData

end

end ProofProject
