module

public import ProofProject.FiveNodeMovingFactorRootSequence
public import ProofProject.FiveNodeCompletionRawLinearizedClosure

@[expose] public section


/-!
# Exact bridge from the actual orbit multiplier to the signed coefficient chart

The coefficient chart is not merely an auxiliary smooth function: at the
actual pair of consecutive restart-three cubics it is definitionally the
two-block multiplier used by the neutral cocycle. Adjoining the external
node as the last `Fin 6` coordinate packages its coefficient `1` together
with the five canonical retained coefficients. Thus the raw
increment is one coefficient-chart logarithmic sum plus its displayed
moving-root linear term.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The hand-written cubic coefficient evaluation is the canonical general
monic evaluation in degree three. -/
theorem monicCubicCoefficientEval_eq_generalMonicEval
    (a : Fin 3 → ℝ) (t : ℝ) :
    monicCubicCoefficientEval a t = generalMonicEval 3 a t := by
  simp [monicCubicCoefficientEval, generalMonicEval,
    lowerPolynomialEval, Fin.sum_univ_succ]
  ring

/-- At the actual coefficient point, the chart multiplier is exactly the
signed two-block restart-three multiplier. -/
theorem fiveNodeCoefficientMultiplier_orbit_eq_threeStepTwoBlockMultiplier
    (lam : ι → ℝ) (y : ℕ → ι → ℝ) (n : ℕ) (t : ℝ) :
    fiveNodeCoefficientMultiplier t
        (fiveNodeOrbitMultiplierCoefficientPoint lam y n) =
      threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1)) t := by
  simp only [fiveNodeCoefficientMultiplier,
    fiveNodeOrbitMultiplierCoefficientPoint,
    monicCubicCoefficientEval_eq_generalMonicEval,
    threeStepTwoBlockMultiplier, threeStepBlockProduct,
    threeStepEval, threeStepOrbitEnergy]

/-- Six chart nodes: the five ordered completion nodes followed by one
external spectral node. -/
def fiveNodeCompletionMultiplierChartNode
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (external : ι) : Fin 6 → ℝ :=
  Fin.snoc (orderedCompletionSpectrum hlam data hcard) (lam external)

/-- Six chart weights: the five retained interpolation coefficients followed
by the external coefficient `1`. -/
def fiveNodeCompletionMultiplierChartWeight
    (beta : Fin 5 → ℝ) : Fin 6 → ℝ :=
  Fin.snoc beta 1

/-- Splitting the last coordinate of the six-node chart recovers the one
external plus five retained multiplier sum. -/
theorem fiveNodeCoefficientMultiplierLogSum_snoc
    (node : Fin 5 → ℝ) (external : ℝ) (beta : Fin 5 → ℝ)
    (p : FiveNodeMultiplierCoefficientPoint) :
    fiveNodeCoefficientMultiplierLogSum
        (Fin.snoc node external) (Fin.snoc beta 1) p =
      2 * Real.log (fiveNodeCoefficientMultiplier external p) +
        2 * ∑ i : Fin 5,
          beta i * Real.log (fiveNodeCoefficientMultiplier (node i) p) := by
  unfold fiveNodeCoefficientMultiplierLogSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
  ring

/-- Exact identification of the raw multiplier part with one evaluation of
the smooth signed coefficient chart.  No positivity, regularity, limiting,
or collision hypothesis is needed for this algebraic bridge. -/
theorem fiveNodeCompletionRawMultiplierLinearizedIncrement_eq_chart
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (external : ι) (beta : Fin 5 → ℝ)
    (linear : ℕ → ℝ) (n : ℕ) :
    fiveNodeCompletionRawMultiplierLinearizedIncrement
        hlam data hcard external beta linear n =
      fiveNodeCoefficientMultiplierLogSum
          (fiveNodeCompletionMultiplierChartNode
            hlam data hcard external)
          (fiveNodeCompletionMultiplierChartWeight beta)
          (fiveNodeOrbitMultiplierCoefficientPoint lam y n) +
        linear n := by
  rw [fiveNodeCompletionRawMultiplierLinearizedIncrement,
    fiveNodeCompletionMultiplierChartNode,
    fiveNodeCompletionMultiplierChartWeight,
    fiveNodeCoefficientMultiplierLogSum_snoc]
  simp only [fiveNodeCoefficientMultiplier_orbit_eq_threeStepTwoBlockMultiplier,
    orderedCompletionSpectrum]
  rw [Real.log_abs]
  simp_rw [Real.log_abs]

end

end ProofProject
