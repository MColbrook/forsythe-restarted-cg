module

public import ProofProject.SixNodeTwoFaceCubicGcdProbeState
public import ProofProject.SixNodeRegularPKWeightUniqueness

@[expose] public section


/-!
# Equality of the one-face and two-face fixed-`K` probe curves

Both local charts realize the same incoming cubic and recovered quadratic
on their zero-amplitude probe lines.  The regular recovery identity and
unit-mass normalization therefore identify the reconstructed weights, and
hence both current moving normals, near the base point.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 10000000

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

private theorem eventually_positiveCubic_line_node_ne
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (q : Fin 3 → ℝ) :
    ∀ᶠ t : ℝ in nhds 0, ∀ i : Fin 6,
      (d.positiveCubic (t • q)).eval (lam i) ≠ 0 := by
  have hbaseNe (i : Fin 6) :
      (sixNodeCanonicalCubic lam base).eval (lam i) ≠ 0 := by
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed i
    intro hz
    rw [hz, zero_mul] at hp
    exact henergy hp.symm
  have hcont (i : Fin 6) : ContinuousAt
      (fun t : ℝ ↦ (d.positiveCubic (t • q)).eval (lam i)) 0 := by
    have hcoord (j : Fin 3) : ContinuousAt (fun t : ℝ ↦ (t • q) j) 0 := by
      fun_prop
    have hroot0 : ContinuousAt (fun t : ℝ ↦ d.root ((t • q) 0) 0) 0 :=
      (d.root_analyticAt 0).continuousAt.comp_of_eq (hcoord 0) (by simp)
    have hroot1 : ContinuousAt (fun t : ℝ ↦ d.root ((t • q) 1) 2) 0 :=
      (d.root_analyticAt 2).continuousAt.comp_of_eq (hcoord 1) (by simp)
    have hroot2 : ContinuousAt (fun t : ℝ ↦ d.root ((t • q) 2) 4) 0 :=
      (d.root_analyticAt 4).continuousAt.comp_of_eq (hcoord 2) (by simp)
    unfold positiveCubic
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have hc : ContinuousAt (fun _ : ℝ ↦ lam i) 0 := continuousAt_const
    have hmul : ContinuousAt
      (fun t : ℝ ↦
        (lam i - d.root ((t • q) 0) 0) *
          (lam i - d.root ((t • q) 1) 2) *
            (lam i - d.root ((t • q) 2) 4)) 0 :=
      ((hc.sub hroot0).mul (hc.sub hroot1)).mul (hc.sub hroot2)
    exact hmul
  have hne (i : Fin 6) : ∀ᶠ t : ℝ in nhds 0,
      (d.positiveCubic (t • q)).eval (lam i) ≠ 0 := by
    have h0 : (d.positiveCubic ((0 : ℝ) • q)).eval (lam i) ≠ 0 := by
      simpa [hPzero] using hbaseNe i
    exact (hcont i).tendsto.eventually (eventually_ne_nhds h0)
  filter_upwards [hne 0, hne 1, hne 2, hne 3, hne 4, hne 5] with
      t h0 h1 h2 h3 h4 h5
  intro i
  fin_cases i <;> assumption

/-- The two signed charts reconstruct the same weight on every
zero-amplitude fixed-`K` root line, locally at the base. -/
theorem eventually_twoFaceRootAmplitudeScalarLine_weight_eq_oneFaceRootKScalarLine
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
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (q : Fin 3 → ℝ) :
    let zTwo : ℝ → SixNodeSignedEndpointWeightChartSpace gamma beta :=
      fun t ↦ d.twoFaceRootAmplitudeChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
          (sixNodeTwoFaceRootAmplitudeScalarLine q t)
    let zOne : ℝ → SixNodeOneFaceWeightChartSpace gamma :=
      fun t ↦ d.oneFaceRootKChart
        hlam hgp hbaseGamma hsum hdet henergy hfixed
          (sixNodeOneFaceRootKScalarLine q t)
    ∀ᶠ t in nhds 0,
      sixNodeSignedEndpointWeight base gamma beta pivot (zTwo t) =
        sixNodeOneFaceWeight base gamma pivot (zOne t) := by
  dsimp only
  let zTwo : ℝ → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun t ↦ d.twoFaceRootAmplitudeChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
        (sixNodeTwoFaceRootAmplitudeScalarLine q t)
  let zOne : ℝ → SixNodeOneFaceWeightChartSpace gamma :=
    fun t ↦ d.oneFaceRootKChart
      hlam hgp hbaseGamma hsum hdet henergy hfixed
        (sixNodeOneFaceRootKScalarLine q t)
  let WTwo : ℝ → Fin 6 → ℝ := fun t ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (zTwo t)
  let WOne : ℝ → Fin 6 → ℝ := fun t ↦
    sixNodeOneFaceWeight base gamma pivot (zOne t)
  have hAKTwo := d.eventually_twoFaceRootAmplitudeScalarLine_cubic_quadratic
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
      hPzero q
  have hAKOne := d.eventually_oneFaceRootKScalarLine_cubic_quadratic
    hlam hgp hbaseGamma hsum hdet henergy hfixed hPzero q
  have hzTwoDiff : ContDiffAt ℝ 12 zTwo 0 := by
    have hout := d.twoFaceRootAmplitudeChart_contDiffAt_twelve
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    have hline : ContDiffAt ℝ 12
        (sixNodeTwoFaceRootAmplitudeScalarLine q) 0 := by
      unfold sixNodeTwoFaceRootAmplitudeScalarLine
      fun_prop
    have houtAt : ContDiffAt ℝ 12
        (d.twoFaceRootAmplitudeChart
          hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
        (sixNodeTwoFaceRootAmplitudeScalarLine q 0) := by simpa using hout
    simpa [zTwo, Function.comp_def] using houtAt.comp 0 hline
  have hzOneDiff : ContDiffAt ℝ 12 zOne 0 := by
    have hout := d.oneFaceRootKChart_contDiffAt_twelve
      hlam hgp hbaseGamma hsum hdet henergy hfixed
    have hline : ContDiffAt ℝ 12 (sixNodeOneFaceRootKScalarLine q) 0 := by
      unfold sixNodeOneFaceRootKScalarLine
      fun_prop
    have houtAt : ContDiffAt ℝ 12
        (d.oneFaceRootKChart
          hlam hgp hbaseGamma hsum hdet henergy hfixed)
        (sixNodeOneFaceRootKScalarLine q 0) := by simpa using hout
    simpa [zOne, Function.comp_def] using houtAt.comp 0 hline
  have hWTwoDiff : ContDiffAt ℝ 12 WTwo 0 := by
    have hout : ContDiff ℝ 12
        (sixNodeSignedEndpointWeight base gamma beta pivot) :=
      (contDiff_sixNodeSignedEndpointWeight
        base gamma beta pivot).of_le (by simp)
    exact hout.contDiffAt.comp 0 hzTwoDiff
  have hWOneDiff : ContDiffAt ℝ 12 WOne 0 := by
    have hout : ContDiff ℝ 12
        (sixNodeOneFaceWeight base gamma pivot) :=
      (contDiff_sixNodeOneFaceWeight base gamma pivot).of_le (by simp)
    exact hout.contDiffAt.comp 0 hzOneDiff
  have hWTwoZero : WTwo 0 = base := by simp [WTwo, zTwo]
  have hWOneZero : WOne 0 = base := by simp [WOne, zOne]
  have hWTwoT : Tendsto WTwo (nhds 0) (nhds base) := by
    simpa only [hWTwoZero] using hWTwoDiff.continuousAt.tendsto
  have hWOneT : Tendsto WOne (nhds 0) (nhds base) := by
    simpa only [hWOneZero] using hWOneDiff.continuousAt.tendsto
  have hdetTwoT :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp hWTwoT
  have hdetOneT :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp hWOneT
  have henergyTwoT :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp hWTwoT
  have henergyOneT :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp hWOneT
  have hregularTwo : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (WTwo t)).det ≠ 0 ∧
        threeStepWeightEnergy lam (WTwo t) ≠ 0 := by
    filter_upwards
      [hdetTwoT.eventually (eventually_ne_nhds hdet),
        henergyTwoT.eventually (eventually_ne_nhds henergy)] with t hd hH
    exact ⟨hd, hH⟩
  have hregularOne : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (WOne t)).det ≠ 0 ∧
        threeStepWeightEnergy lam (WOne t) ≠ 0 := by
    filter_upwards
      [hdetOneT.eventually (eventually_ne_nhds hdet),
        henergyOneT.eventually (eventually_ne_nhds henergy)] with t hd hH
    exact ⟨hd, hH⟩
  have hPnode := d.eventually_positiveCubic_line_node_ne
    hlam henergy hfixed hPzero q
  filter_upwards [hAKTwo, hAKOne, hregularTwo, hregularOne, hPnode] with
      t hTwo hOne hregTwo hregOne hnode
  have hsumTwo : ∑ i : Fin 6, WTwo t i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (zTwo t)
  have hsumOne : ∑ i : Fin 6, WOne t i = 1 := by
    exact sum_sixNodeOneFaceWeight hsum gamma pivot (zOne t)
  have hweight := sixNode_weight_eq_of_same_canonicalCubic_recoveredQuadratic
    hlam hsumTwo hsumOne hregTwo.1 hregTwo.2 hregOne.1 hregOne.2
      (hTwo.1.trans hOne.1.symm) (hTwo.2.trans hOne.2.symm)
      (fun i ↦ by rw [hTwo.1]; exact hnode i)
  simpa only [WTwo, WOne] using hweight

/-- Consequently the lower and upper current moving normals agree on the
two chart realizations of the fixed-`K` probe. -/
theorem eventually_twoFaceRootAmplitudeScalarLine_currentNormals_eq_oneFace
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
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (q : Fin 3 → ℝ) :
    ∀ᶠ t in nhds 0,
      (sixNodeSignedEndpointCurrentLowerMovingNormal lam base gamma beta pivot
          (d.twoFaceRootAmplitudeChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (sixNodeTwoFaceRootAmplitudeScalarLine q t)) =
        sixNodeOneFaceCurrentLowerMovingNormal lam base gamma pivot
          (d.oneFaceRootKChart
            hlam hgp hbaseGamma hsum hdet henergy hfixed
              (sixNodeOneFaceRootKScalarLine q t))) ∧
      (sixNodeSignedEndpointCurrentUpperMovingNormal lam base gamma beta pivot
          (d.twoFaceRootAmplitudeChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (sixNodeTwoFaceRootAmplitudeScalarLine q t)) =
        sixNodeOneFaceCurrentUpperMovingNormal lam base gamma pivot
          (d.oneFaceRootKChart
            hlam hgp hbaseGamma hsum hdet henergy hfixed
              (sixNodeOneFaceRootKScalarLine q t))) := by
  have hweight :=
    d.eventually_twoFaceRootAmplitudeScalarLine_weight_eq_oneFaceRootKScalarLine
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed hPzero q
  filter_upwards [hweight] with t ht
  constructor
  · unfold sixNodeSignedEndpointCurrentLowerMovingNormal
      sixNodeSignedEndpointCurrentLowerRoot
      sixNodeSignedEndpointCurrentQuadraticCoefficients
      sixNodeOneFaceCurrentLowerMovingNormal
      sixNodeOneFaceCurrentLowerRoot
      sixNodeOneFaceCurrentQuadraticCoefficients
    rw [ht]
  · unfold sixNodeSignedEndpointCurrentUpperMovingNormal
      sixNodeSignedEndpointCurrentUpperRoot
      sixNodeSignedEndpointCurrentQuadraticCoefficients
      sixNodeOneFaceCurrentUpperMovingNormal
      sixNodeOneFaceCurrentUpperRoot
      sixNodeOneFaceCurrentQuadraticCoefficients
    rw [ht]

end SixNodeCubicGcdSplitRootData

end

end ProofProject
