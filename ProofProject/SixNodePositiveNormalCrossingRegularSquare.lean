module

public import ProofProject.SixNodePositiveLinearGcdRegularSquare
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNormalCrossing

@[expose] public section


/-!
# Positive normal-crossing pair squares

This module separates the analytic square-division step at a positive
rank-one collision from the construction of its normal-crossing charts.
Once lower- and upper-primary charts are supplied, the collision-safe
positive corner jet gives the ordinary pair-square data used by the
fixed-multiplier argument.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

variable {Pₗ Pᵤ : Type}
  [NormedAddCommGroup Pₗ] [NormedSpace ℝ Pₗ] [FiniteDimensional ℝ Pₗ]
  [NormedAddCommGroup Pᵤ] [NormedSpace ℝ Pᵤ] [FiniteDimensional ℝ Pᵤ]

/-- Lower- and upper-primary positive normal-crossing charts produce the
same ordinary pair-square package as a rank-two pair submersion.

The chart's distinguished `horizontal` scalar is unused here; it is kept in
the input only because `HorizontalNormalCrossingChartData` also serves the
signed-boundary argument, where that extra face is essential. -/
theorem
    nonempty_sixNodePositiveTangentReturnedNormalPairSquareData_of_normalCrossingCharts
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    {lowerHorizontal upperHorizontal : SixNodeProbabilityTangent → ℝ}
    (lowerChart : HorizontalNormalCrossingChartData
      (P := Pₗ)
      (sixNodePositiveTangentCurrentLowerNormal lam base)
      (sixNodePositiveTangentCurrentUpperNormal lam base)
      lowerHorizontal 0)
    (upperChart : HorizontalNormalCrossingChartData
      (P := Pᵤ)
      (sixNodePositiveTangentCurrentUpperNormal lam base)
      (sixNodePositiveTangentCurrentLowerNormal lam base)
      upperHorizontal 0) :
    Nonempty (SixNodePositiveTangentReturnedNormalPairSquareData
      lam base) := by
  let lowerZ := sixNodePositiveTangentCurrentLowerNormal lam base
  let lowerS := sixNodePositiveTangentCurrentUpperNormal lam base
  let lowerF := sixNodePositiveTangentLowerIncrement lam base
  let upperZ := sixNodePositiveTangentCurrentUpperNormal lam base
  let upperS := sixNodePositiveTangentCurrentLowerNormal lam base
  let upperF := sixNodePositiveTangentUpperIncrement lam base
  obtain ⟨hlowerCurrent, hupperCurrent⟩ :=
    contDiffAt_sixNodePositiveTangentCurrentNormals
      hlam hbase hfixed hK hrs
  obtain ⟨hlowerReturned, hupperReturned⟩ :=
    contDiffAt_sixNodePositiveTangentReturnedNormals
      hlam hbase hfixed hK hrs
  have hlowerF : ContDiffAt ℝ 8 lowerF 0 := by
    exact (hlowerReturned.sub hlowerCurrent).of_le (by norm_num)
  have hupperF : ContDiffAt ℝ 8 upperF 0 := by
    exact (hupperReturned.sub hupperCurrent).of_le (by norm_num)
  have hcorner :=
    eventually_sixNodePositiveTangentMovingNormalIncrement_cornerJets
      hlam hbase hsum hfixed hK hrs
  have hlowerCorner : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      lowerZ z = 0 → lowerS z = 0 →
        lowerF z = 0 ∧ fderiv ℝ lowerF z = 0 := by
    filter_upwards [hcorner] with z hz
    intro hlower hupper
    have hout := hz hlower hupper
    exact ⟨hout.1.1, hout.1.2.fderiv⟩
  have hupperCorner : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      upperZ z = 0 → upperS z = 0 →
        upperF z = 0 ∧ fderiv ℝ upperF z = 0 := by
    filter_upwards [hcorner] with z hz
    intro hupper hlower
    have hout := hz hlower hupper
    exact ⟨hout.2.1, hout.2.2.fderiv⟩
  obtain ⟨lowerQuad, lowerCross, lowerResidual,
      hlowerQuad, hlowerCross, hlowerResidual, hlowerSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_normalCrossing_chart
      (P := Pₗ × ℝ)
      lowerChart.chart_contDiffAt lowerChart.chart_hasFDerivAt
        lowerChart.chart_base hlowerF lowerChart.unit_contDiffAt
          lowerChart.shear_contDiffAt lowerChart.unit_ne
            lowerChart.primary_eq lowerChart.opposite_eq
              (by simpa only [lowerZ, lowerS, lowerF] using hlowerCorner)
  obtain ⟨upperQuad, upperCross, upperResidual,
      hupperQuad, hupperCross, hupperResidual, hupperSquare⟩ :=
    exists_contDiffAt_pair_sq_decomposition_of_normalCrossing_chart
      (P := Pᵤ × ℝ)
      upperChart.chart_contDiffAt upperChart.chart_hasFDerivAt
        upperChart.chart_base hupperF upperChart.unit_contDiffAt
          upperChart.shear_contDiffAt upperChart.unit_ne
            upperChart.primary_eq upperChart.opposite_eq
              (by simpa only [upperZ, upperS, upperF] using hupperCorner)
  exact ⟨{
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerResidual := lowerResidual
    upperQuad := upperQuad
    upperCross := upperCross
    upperResidual := upperResidual
    lowerQuad_contDiffAt := hlowerQuad.of_le (by norm_num)
    lowerCross_contDiffAt := hlowerCross.of_le (by norm_num)
    lowerResidual_contDiffAt := hlowerResidual.of_le (by norm_num)
    upperQuad_contDiffAt := hupperQuad.of_le (by norm_num)
    upperCross_contDiffAt := hupperCross.of_le (by norm_num)
    upperResidual_contDiffAt := hupperResidual.of_le (by norm_num)
    lower_square := by
      simpa only [lowerF, lowerZ, lowerS] using hlowerSquare
    upper_square := by
      simpa only [upperF, upperZ, upperS] using hupperSquare }⟩

end

end ProofProject
