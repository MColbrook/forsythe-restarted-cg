module

public import ProofProject.AnalyticFourLineSquareDivision
public import ProofProject.SixNodeOneFaceCubicGcdFourLineAnalyticChart
public import ProofProject.SixNodeOneFaceCubicGcdFourLineSquare
public import ProofProject.SixNodeOneFaceCubicGcdGeneratorChange

@[expose] public section


/-!
# Analytic coefficient data on the signed one-face four-line chart

The endpoint argument only stores continuous coefficients, but
the colon step is an analytic-local-ring argument. This file constructs
canonical representatives with analytic coefficients from the proved allocation-line values and full first jets.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- A current-normal coefficient matrix whose four entries are analytic at
the tied four-line point. -/
structure OneFaceFourLineAnalyticCurrentNormalCoefficientData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) where
  data : d.OneFaceFourLineCurrentNormalCoefficientData
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  lowerPrimary_analyticAt : AnalyticAt ℝ data.lowerPrimary 0
  lowerOpposite_analyticAt : AnalyticAt ℝ data.lowerOpposite 0
  upperPrimary_analyticAt : AnalyticAt ℝ data.upperPrimary 0
  upperOpposite_analyticAt : AnalyticAt ℝ data.upperOpposite 0

/-- A returned-normal pair square whose six coefficients are analytic at
the tied four-line point. -/
structure OneFaceFourLineAnalyticReturnedNormalPairSquareData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) where
  data : d.OneFaceFourLineReturnedNormalPairSquareData
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  lowerQuad_analyticAt : AnalyticAt ℝ data.lowerQuad 0
  lowerCross_analyticAt : AnalyticAt ℝ data.lowerCross 0
  lowerOpposite_analyticAt : AnalyticAt ℝ data.lowerOpposite 0
  upperQuad_analyticAt : AnalyticAt ℝ data.upperQuad 0
  upperCross_analyticAt : AnalyticAt ℝ data.upperCross 0
  upperOpposite_analyticAt : AnalyticAt ℝ data.upperOpposite 0

/-- Both pulled-back returned-minus-current normal increments are analytic. -/
theorem oneFaceFourLineIncrements_analyticAt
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
        (d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 ∧
      AnalyticAt ℝ
        (d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hchart : AnalyticAt ℝ chart 0 :=
    d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hchart0 : chart 0 = sixNodeOneFaceWeightChartOrigin alpha :=
    d.oneFaceFourLineChart_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  obtain ⟨hlowerCurrent, hupperCurrent⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hK hrs
  obtain ⟨hlowerReturned, hupperReturned⟩ :=
    analyticAt_sixNodeOneFaceReturnedMovingNormals
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK hrs
  have hlowerCurrentAt : AnalyticAt ℝ
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (chart 0) := by simpa only [hchart0] using hlowerCurrent
  have hupperCurrentAt : AnalyticAt ℝ
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (chart 0) := by simpa only [hchart0] using hupperCurrent
  have hlowerReturnedAt : AnalyticAt ℝ
      (sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot)
      (chart 0) := by simpa only [hchart0] using hlowerReturned
  have hupperReturnedAt : AnalyticAt ℝ
      (sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot)
      (chart 0) := by simpa only [hchart0] using hupperReturned
  exact ⟨
    (hlowerReturnedAt.comp hchart).sub (hlowerCurrentAt.comp hchart),
    (hupperReturnedAt.comp hchart).sub (hupperCurrentAt.comp hchart)⟩

/-- The two analytic current normals admit an analytic coefficient matrix
in the four-line complete-intersection generators. -/
theorem nonempty_oneFaceFourLineAnalyticCurrentNormalCoefficientData
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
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
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    Nonempty (d.OneFaceFourLineAnalyticCurrentNormalCoefficientData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) := by
  let lower := d.oneFaceFourLineCurrentLowerNormal
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  let upper := d.oneFaceFourLineCurrentUpperNormal
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  obtain ⟨hlowerA, hupperA⟩ := d.oneFaceFourLineCurrentMovingNormals_analyticAt
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed hK hrs
  have hzeroLower
      (insert : ((Fin 2 → ℝ) × ℝ) → SixNodeCubicGcdFourLineSource)
      (hnormal : ∀ᶠ a : (Fin 2 → ℝ) × ℝ in nhds 0,
        sixNodeExplicitFactorNormal lam
          (sixNodeOneFaceWeight base alpha pivot
            (d.oneFaceFourLineChart
              hlam hap hbaseAlpha hsum hdet henergy hfixed (insert a))) = 0) :
      ∀ᶠ a : (Fin 2 → ℝ) × ℝ in nhds 0, lower (insert a) = 0 := by
    filter_upwards [hnormal] with a ha
    simp [lower, oneFaceFourLineCurrentLowerNormal,
      sixNodeOneFaceCurrentLowerMovingNormal, ha]
  have hzeroUpper
      (insert : ((Fin 2 → ℝ) × ℝ) → SixNodeCubicGcdFourLineSource)
      (hnormal : ∀ᶠ a : (Fin 2 → ℝ) × ℝ in nhds 0,
        sixNodeExplicitFactorNormal lam
          (sixNodeOneFaceWeight base alpha pivot
            (d.oneFaceFourLineChart
              hlam hap hbaseAlpha hsum hdet henergy hfixed (insert a))) = 0) :
      ∀ᶠ a : (Fin 2 → ℝ) × ℝ in nhds 0, upper (insert a) = 0 := by
    filter_upwards [hnormal] with a ha
    simp [upper, oneFaceFourLineCurrentUpperNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, ha]
  let insertAC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), kt.2)
  let insertAD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), kt.2)
  let insertBD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), 0)
  let insertBC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), 0)
  have hnormalAC := d.eventually_oneFaceFourLineAC_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalAD := d.eventually_oneFaceFourLineAD_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalBD := d.eventually_oneFaceFourLineBD_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalBC := d.eventually_oneFaceFourLineBC_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  obtain ⟨lowerPrimary, lowerOpposite,
      hlowerPrimary, hlowerOpposite, hlowerEq⟩ :=
    exists_analyticAt_fourLine_pair_decomposition_of_all_line_values
      (P := Fin 2 → ℝ) hlowerA
      (by simpa only [lower, insertAD] using hzeroLower insertAD hnormalAD)
      (by simpa only [lower, insertAC] using hzeroLower insertAC hnormalAC)
      (by simpa only [lower, insertBD] using hzeroLower insertBD hnormalBD)
      (by simpa only [lower, insertBC] using hzeroLower insertBC hnormalBC)
  obtain ⟨upperPrimary, upperOpposite,
      hupperPrimary, hupperOpposite, hupperEq⟩ :=
    exists_analyticAt_fourLine_pair_decomposition_of_all_line_values
      (P := Fin 2 → ℝ) hupperA
      (by simpa only [upper, insertAD] using hzeroUpper insertAD hnormalAD)
      (by simpa only [upper, insertAC] using hzeroUpper insertAC hnormalAC)
      (by simpa only [upper, insertBD] using hzeroUpper insertBD hnormalBD)
      (by simpa only [upper, insertBC] using hzeroUpper insertBC hnormalBC)
  let coeff : d.OneFaceFourLineCurrentNormalCoefficientData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed := {
    lowerPrimary := lowerPrimary
    lowerOpposite := lowerOpposite
    upperPrimary := upperPrimary
    upperOpposite := upperOpposite
    lowerPrimary_continuousAt := hlowerPrimary.continuousAt
    lowerOpposite_continuousAt := hlowerOpposite.continuousAt
    upperPrimary_continuousAt := hupperPrimary.continuousAt
    upperOpposite_continuousAt := hupperOpposite.continuousAt
    lower_eq := by
      simpa only [lower,
        sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hlowerEq
    upper_eq := by
      simpa only [upper,
        sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hupperEq }
  exact ⟨{
    data := coeff
    lowerPrimary_analyticAt := hlowerPrimary
    lowerOpposite_analyticAt := hlowerOpposite
    upperPrimary_analyticAt := hupperPrimary
    upperOpposite_analyticAt := hupperOpposite }⟩

/-- The two returned-normal increments admit a canonical analytic square in
the four-line generators. -/
theorem nonempty_oneFaceFourLineAnalyticReturnedNormalPairSquareData
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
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
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    Nonempty (d.OneFaceFourLineAnalyticReturnedNormalPairSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) := by
  let lower := d.oneFaceFourLineLowerIncrement
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  let upper := d.oneFaceFourLineUpperIncrement
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  obtain ⟨hlowerA, hupperA⟩ := d.oneFaceFourLineIncrements_analyticAt
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed hK hrs
  let insertAC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), kt.2)
  let insertAD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), kt.2)
  let insertBD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), 0)
  let insertBC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), 0)
  have hinsertAC : Tendsto insertAC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAC 0 := by dsimp only [insertAC]; fun_prop
    simpa only [show insertAC 0 = 0 by rfl] using h.tendsto
  have hinsertAD : Tendsto insertAD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAD 0 := by dsimp only [insertAD]; fun_prop
    simpa only [show insertAD 0 = 0 by rfl] using h.tendsto
  have hinsertBD : Tendsto insertBD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBD 0 := by dsimp only [insertBD]; fun_prop
    simpa only [show insertBD 0 = 0 by rfl] using h.tendsto
  have hinsertBC : Tendsto insertBC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBC 0 := by dsimp only [insertBC]; fun_prop
    simpa only [show insertBC 0 = 0 by rfl] using h.tendsto
  have hnormalAC := d.eventually_oneFaceFourLineAC_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalAD := d.eventually_oneFaceFourLineAD_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalBD := d.eventually_oneFaceFourLineBD_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalBC := d.eventually_oneFaceFourLineBC_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hjetsAC := eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    d hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs insertAC hinsertAC
      (by simpa only [insertAC] using hnormalAC)
  have hjetsAD := eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    d hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs insertAD hinsertAD
      (by simpa only [insertAD] using hnormalAD)
  have hjetsBD := eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    d hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs insertBD hinsertBD
      (by simpa only [insertBD] using hnormalBD)
  have hjetsBC := eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    d hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs insertBC hinsertBC
      (by simpa only [insertBC] using hnormalBC)
  obtain ⟨lowerQuad, lowerCross, lowerOpposite,
      hlowerQuad, hlowerCross, hlowerOpposite, hlowerSquare⟩ :=
    exists_analyticAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) hlowerA
      (hjetsAD.mono fun _ h ↦ h.1.1)
      (hjetsAD.mono fun _ h ↦ h.1.2)
      (hjetsAC.mono fun _ h ↦ h.1.1)
      (hjetsAC.mono fun _ h ↦ h.1.2)
      (hjetsBD.mono fun _ h ↦ h.1.1)
      (hjetsBD.mono fun _ h ↦ h.1.2)
      (hjetsBC.mono fun _ h ↦ h.1.1)
      (hjetsBC.mono fun _ h ↦ h.1.2)
  obtain ⟨upperQuad, upperCross, upperOpposite,
      hupperQuad, hupperCross, hupperOpposite, hupperSquare⟩ :=
    exists_analyticAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) hupperA
      (hjetsAD.mono fun _ h ↦ h.2.1)
      (hjetsAD.mono fun _ h ↦ h.2.2)
      (hjetsAC.mono fun _ h ↦ h.2.1)
      (hjetsAC.mono fun _ h ↦ h.2.2)
      (hjetsBD.mono fun _ h ↦ h.2.1)
      (hjetsBD.mono fun _ h ↦ h.2.2)
      (hjetsBC.mono fun _ h ↦ h.2.1)
      (hjetsBC.mono fun _ h ↦ h.2.2)
  let square : d.OneFaceFourLineReturnedNormalPairSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed := {
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerOpposite := lowerOpposite
    upperQuad := upperQuad
    upperCross := upperCross
    upperOpposite := upperOpposite
    lowerQuad_continuousAt := hlowerQuad.continuousAt
    lowerCross_continuousAt := hlowerCross.continuousAt
    lowerOpposite_continuousAt := hlowerOpposite.continuousAt
    upperQuad_continuousAt := hupperQuad.continuousAt
    upperCross_continuousAt := hupperCross.continuousAt
    upperOpposite_continuousAt := hupperOpposite.continuousAt
    lower_square := by
      simpa only [lower,
        sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hlowerSquare
    upper_square := by
      simpa only [upper,
        sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hupperSquare }
  exact ⟨{
    data := square
    lowerQuad_analyticAt := hlowerQuad
    lowerCross_analyticAt := hlowerCross
    lowerOpposite_analyticAt := hlowerOpposite
    upperQuad_analyticAt := hupperQuad
    upperCross_analyticAt := hupperCross
    upperOpposite_analyticAt := hupperOpposite }⟩

end SixNodeCubicGcdSplitRootData

end

end ProofProject
