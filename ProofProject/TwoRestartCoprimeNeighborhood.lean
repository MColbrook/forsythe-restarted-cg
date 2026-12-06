module

public import ProofProject.SpectralNormalizedElevationGeometry
public import ProofProject.SpectralPhaseSplitting
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section


/-!
# Persistence of the regular coprime locus

The source carrier records analytic polynomial evaluations but historically
did not store coprimality. Once coprimality and nonvanishing at the residual
normalization origin are known at the Hopf parameter, they persist on one
whole parameter neighbourhood. This is the collar in which the
selector must choose its displaced branch member.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

private theorem twoRestart_analyticAt_matrix_det
    {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n]
    (A : E → Matrix n n ℝ) (x : E)
    (hA : ∀ i j, AnalyticAt ℝ (fun y ↦ A y i j) x) :
    AnalyticAt ℝ (fun y ↦ (A y).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.univ.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ ↦ hA (σ i) i)

/-- The fixed-degree Sylvester resultant is analytic at the retained source
parameter. -/
theorem SpectralElevatableHopfConfiguration.twoRestartResultant_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun q ↦ resultant (source.P q) (source.Q q) r r)
      source.parameter := by
  unfold resultant
  apply twoRestart_analyticAt_matrix_det _ source.parameter
  intro i j
  unfold sylvester
  simp only [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j =>
      simp only [Fin.addCases_left]
      split_ifs
      · exact source.Q_coeff_analyticAt _
      · exact analyticAt_const
  | right j =>
      simp only [Fin.addCases_right]
      split_ifs
      · exact source.P_coeff_analyticAt _
      · exact analyticAt_const

/-- Coprimality persists locally along every fixed-degree analytic source
family. -/
theorem SpectralElevatableHopfConfiguration.eventually_coprime
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    ∀ᶠ q in nhds source.parameter, IsCoprime (source.P q) (source.Q q) := by
  have hP0 := source.P_monic_on source.parameter source.parameter_mem
  have hQ0 := source.Q_monic_on source.parameter source.parameter_mem
  have hres0 :
      resultant (source.P source.parameter) (source.Q source.parameter) r r ≠ 0 := by
    simpa [hP0.natDegree_eq, hQ0.natDegree_eq] using
      resultant_ne_zero (source.P source.parameter)
        (source.Q source.parameter) hcoprime
  have hres : ∀ᶠ q in nhds source.parameter,
      resultant (source.P q) (source.Q q) r r ≠ 0 :=
    source.twoRestartResultant_analyticAt.continuousAt.eventually_ne hres0
  filter_upwards [source.parameterDomain_mem_nhds, hres] with q hq hqres
  have hP := source.P_monic_on q hq
  have hQ := source.Q_monic_on q hq
  have hdefault : resultant (source.P q) (source.Q q) ≠ 0 := by
    simpa [hP.natDegree_eq, hQ.natDegree_eq] using hqres
  rw [← isUnit_resultant_iff_isCoprime hP.monic]
  exact isUnit_iff_ne_zero.mpr hdefault

/-- Nonvanishing of the two phase polynomials at the residual
normalization origin persists locally. -/
theorem SpectralElevatableHopfConfiguration.eventually_phase_eval_zero_ne
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hPzero : (source.P source.parameter).eval 0 ≠ 0)
    (hQzero : (source.Q source.parameter).eval 0 ≠ 0) :
    ∀ᶠ q in nhds source.parameter,
      (source.P q).eval 0 ≠ 0 ∧ (source.Q q).eval 0 ≠ 0 := by
  have hcurve : AnalyticAt ℝ (fun q : ℝ ↦ (q, (0 : ℝ)))
      source.parameter := analyticAt_id.prod analyticAt_const
  have hPanalytic : AnalyticAt ℝ (fun q ↦ (source.P q).eval 0)
      source.parameter := by
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.P ∘ fun q : ℝ ↦ (q, 0))
        source.parameter
    exact (source.evalP_analyticAt 0).comp
      (f := fun q : ℝ ↦ (q, 0)) hcurve
  have hQanalytic : AnalyticAt ℝ (fun q ↦ (source.Q q).eval 0)
      source.parameter := by
    change AnalyticAt ℝ
      (parameterizedPolynomialEval source.Q ∘ fun q : ℝ ↦ (q, 0))
        source.parameter
    exact (source.evalQ_analyticAt 0).comp
      (f := fun q : ℝ ↦ (q, 0)) hcurve
  exact (hPanalytic.continuousAt.eventually_ne hPzero).and
    (hQanalytic.continuousAt.eventually_ne hQzero)

/-- One neighbourhood simultaneously retains the source domain,
coprimality, and both normalization denominators. -/
theorem SpectralElevatableHopfConfiguration.twoRestartRegularParameterSet_mem_nhds
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (hPzero : (source.P source.parameter).eval 0 ≠ 0)
    (hQzero : (source.Q source.parameter).eval 0 ≠ 0) :
    {q | q ∈ source.parameterDomain ∧
      IsCoprime (source.P q) (source.Q q) ∧
      (source.P q).eval 0 ≠ 0 ∧ (source.Q q).eval 0 ≠ 0} ∈
        nhds source.parameter := by
  filter_upwards [source.parameterDomain_mem_nhds,
    source.eventually_coprime hcoprime,
    source.eventually_phase_eval_zero_ne hPzero hQzero] with q hq hc hz
  exact ⟨hq, hc, hz⟩

end

end ProofProject
