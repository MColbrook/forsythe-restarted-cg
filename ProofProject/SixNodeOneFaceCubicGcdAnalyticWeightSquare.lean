module

public import ProofProject.SixNodeOneFaceCubicGcdAnalyticCurrentSquare
public import ProofProject.SixNodeOneFaceCubicGcdFourLineAnalyticInverse
public import ProofProject.SixNodeOneFaceRegularSquare

@[expose] public section


/-!
# Transport of the analytic one-face square to the weight chart

The cubic-root four-line chart is a local analytic equivalence. Therefore
the analytic square in current normals pulls back
through its selected inverse to a pair-square on the signed one-face
weight chart. The final two fields record the source-coordinate residuals
after transporting back through the chart; these are used by the endpoint
colon and sign argument.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- An analytic current-normal square in four-line coordinates transports to
the signed one-face weight chart. -/
theorem exists_oneFaceWeightSquare_of_analyticCurrentNormalSquareData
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
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    ∃ square : SixNodeOneFaceReturnedNormalPairSquareData
        lam base alpha pivot,
      (∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
        square.lowerResidual
            (d.oneFaceFourLineChart
              hlam hap hbaseAlpha hsum hdet henergy hfixed x) =
          current.lowerOpposite x) ∧
      (∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
        square.upperResidual
            (d.oneFaceFourLineChart
              hlam hap hbaseAlpha hsum hdet henergy hfixed x) =
          current.upperOpposite x) := by
  let phi := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let psi := d.oneFaceFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hpsiA : AnalyticAt ℝ psi 0 := by
    simpa only [psi] using
      d.oneFaceFourLineChartInverse_analyticAt hr₀r₁ hr₀r₂ hr₁r₂
        hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hpsi0 : psi 0 = 0 := by
    simpa only [psi] using d.oneFaceFourLineChartInverse_zero
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hpsiT : Tendsto psi (nhds 0) (nhds 0) := by
    simpa only [hpsi0] using hpsiA.continuousAt.tendsto
  have hright : ∀ᶠ p : SixNodeOneFaceWeightChartSpace alpha in nhds 0,
      phi (psi p) = p := by
    simpa only [phi, psi] using
      d.eventually_oneFaceFourLineChart_rightInverse
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  let lowerQuad := fun p ↦ current.lowerQuad (psi p)
  let lowerCross := fun p ↦ current.lowerCross (psi p)
  let lowerResidual := fun p ↦ current.lowerOpposite (psi p)
  let upperQuad := fun p ↦ current.upperQuad (psi p)
  let upperCross := fun p ↦ current.upperCross (psi p)
  let upperResidual := fun p ↦ current.upperOpposite (psi p)
  have hlowerQuad : ContDiffAt ℝ 4 lowerQuad 0 := by
    have hout : AnalyticAt ℝ current.lowerQuad (psi 0) := by
      rw [hpsi0]
      exact current.lowerQuad_analyticAt
    exact (hout.comp hpsiA).contDiffAt
  have hlowerCross : ContDiffAt ℝ 4 lowerCross 0 := by
    have hout : AnalyticAt ℝ current.lowerCross (psi 0) := by
      rw [hpsi0]
      exact current.lowerCross_analyticAt
    exact (hout.comp hpsiA).contDiffAt
  have hlowerResidual : ContDiffAt ℝ 4 lowerResidual 0 := by
    have hout : AnalyticAt ℝ current.lowerOpposite (psi 0) := by
      rw [hpsi0]
      exact current.lowerOpposite_analyticAt
    exact (hout.comp hpsiA).contDiffAt
  have hupperQuad : ContDiffAt ℝ 4 upperQuad 0 := by
    have hout : AnalyticAt ℝ current.upperQuad (psi 0) := by
      rw [hpsi0]
      exact current.upperQuad_analyticAt
    exact (hout.comp hpsiA).contDiffAt
  have hupperCross : ContDiffAt ℝ 4 upperCross 0 := by
    have hout : AnalyticAt ℝ current.upperCross (psi 0) := by
      rw [hpsi0]
      exact current.upperCross_analyticAt
    exact (hout.comp hpsiA).contDiffAt
  have hupperResidual : ContDiffAt ℝ 4 upperResidual 0 := by
    have hout : AnalyticAt ℝ current.upperOpposite (psi 0) := by
      rw [hpsi0]
      exact current.upperOpposite_analyticAt
    exact (hout.comp hpsiA).contDiffAt
  have horigin : sixNodeOneFaceWeightChartOrigin alpha =
      (0 : SixNodeOneFaceWeightChartSpace alpha) := by
    apply Prod.ext <;> rfl
  let square : SixNodeOneFaceReturnedNormalPairSquareData
      lam base alpha pivot := {
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerResidual := lowerResidual
    upperQuad := upperQuad
    upperCross := upperCross
    upperResidual := upperResidual
    lowerQuad_contDiffAt := by
      simpa only [horigin] using hlowerQuad
    lowerCross_contDiffAt := by
      simpa only [horigin] using hlowerCross
    lowerResidual_contDiffAt := by
      simpa only [horigin] using hlowerResidual
    upperQuad_contDiffAt := by
      simpa only [horigin] using hupperQuad
    upperCross_contDiffAt := by
      simpa only [horigin] using hupperCross
    upperResidual_contDiffAt := by
      simpa only [horigin] using hupperResidual
    lower_square := by
      have hpull := hpsiT.eventually current.lower_square
      have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
      rw [hzero]
      filter_upwards [hpull, hright] with p hp hrightp
      simpa only [lowerQuad, lowerCross, lowerResidual, phi,
        oneFaceFourLineLowerIncrement, oneFaceFourLineReturnedLowerNormal,
        oneFaceFourLineCurrentLowerNormal, oneFaceFourLineCurrentUpperNormal,
        hrightp] using hp
    upper_square := by
      have hpull := hpsiT.eventually current.upper_square
      have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
      rw [hzero]
      filter_upwards [hpull, hright] with p hp hrightp
      simpa only [upperQuad, upperCross, upperResidual, phi,
        oneFaceFourLineUpperIncrement, oneFaceFourLineReturnedUpperNormal,
        oneFaceFourLineCurrentUpperNormal, oneFaceFourLineCurrentLowerNormal,
        hrightp] using hp }
  refine ⟨square, ?_, ?_⟩
  · have hleft := d.eventually_oneFaceFourLineChart_leftInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
    filter_upwards [hleft] with x hx
    simp only [square, lowerResidual, phi, psi, hx]
  · have hleft := d.eventually_oneFaceFourLineChart_leftInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
    filter_upwards [hleft] with x hx
    simp only [square, upperResidual, phi, psi, hx]

end SixNodeCubicGcdSplitRootData

end

end ProofProject
