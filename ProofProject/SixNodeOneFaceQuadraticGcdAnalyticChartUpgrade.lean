module

public import ProofProject.SixNodeQuadraticGcdAnalyticChartUpgrade
public import ProofProject.SixNodeOneFaceCubicGcdFourLineAnalyticChart
public import ProofProject.SixNodeOneFaceQuadraticGcdNormalCrossingCharts

@[expose] public section


/-!
# Analyticity of the one-face quadratic-GCD charts

The existing geometric construction chooses smooth inverse charts.  The
maps being inverted are analytic, so those same chosen inverses are
analytic germs.  No new chart or factor-allocation choice is introduced.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

theorem oneFaceCrossedKStateMap_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    AnalyticAt ℝ d.oneFaceCrossedKStateMap 0 := by
  have hinner : AnalyticAt ℝ
      (fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦ p.1.1) 0 :=
    analyticAt_fst.comp analyticAt_fst
  have hcoeff : AnalyticAt ℝ
      (fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦
        d.crossedIncomingCoefficients p.1.1 - d.crossedIncomingCoefficients 0) 0 :=
    (AnalyticAt.comp
      (f := fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦ p.1.1)
      (g := d.crossedIncomingCoefficients)
      d.crossedIncomingCoefficients_analyticAt hinner).sub analyticAt_const
  exact (hcoeff.prod (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd

section FixedBase

variable (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))

theorem oneFaceCrossedKChart_analyticAt :
    AnalyticAt ℝ
      (d.oneFaceCrossedKChart hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout := analyticAt_sixNodeOneFacePKSignedCoordinateInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hout' : AnalyticAt ℝ
      (sixNodeOneFacePKSignedCoordinateInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceCrossedKStateMap 0) := by
    simpa only [d.oneFaceCrossedKStateMap_zero] using hout
  exact hout'.comp d.oneFaceCrossedKStateMap_analyticAt

theorem oneFaceHorizontalPreInverse_analyticAt :
    AnalyticAt ℝ
      (d.oneFaceHorizontalPreInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout : AnalyticAt ℝ
      (d.oneFaceCrossedKChart hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm 0) := by
    simpa only [map_zero] using
      d.oneFaceCrossedKChart_analyticAt hlam hap hbaseAlpha hsum hdet henergy hfixed
  exact hout.comp (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm.analyticAt 0)

theorem oneFaceHorizontalPreChart_analyticAt
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    AnalyticAt ℝ
      (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let f := d.oneFaceHorizontalPreInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ 12 f 0 :=
    d.oneFaceHorizontalPreInverse_contDiffAt_twelve
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  let hD := d.hasFDerivAt_oneFaceHorizontalPreInverse hr₀r₁ hr₀a hr₁a
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hn : (12 : WithTop ℕ∞) ≠ 0 := by norm_num
  let e := hC.toOpenPartialHomeomorph f hD hn
  have hx : (0 : HorizontalNormalCrossingCoord ℝ) ∈ e.source :=
    hC.mem_toOpenPartialHomeomorph_source hD hn
  have hA : AnalyticAt ℝ f 0 :=
    d.oneFaceHorizontalPreInverse_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hderiv : fderiv ℝ f 0 =
      (d.oneFaceHorizontalPreInverseLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed :
          HorizontalNormalCrossingCoord ℝ →L[ℝ]
            SixNodeOneFaceWeightChartSpace alpha) := hD.fderiv
  have hinv := e.analyticAt_symm' hx hA hderiv
  have he0 : e 0 = sixNodeOneFaceWeightChartOrigin alpha := by
    change f 0 = _
    exact d.oneFaceHorizontalPreInverse_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  rw [he0] at hinv
  simpa only [oneFaceHorizontalPreChart, e, hC, hD, f,
    ContDiffAt.toOpenPartialHomeomorph, ContDiffAt.localInverse,
    HasStrictFDerivAt.localInverse_def] using hinv

end FixedBase

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
