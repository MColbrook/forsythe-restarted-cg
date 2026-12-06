module

public import ProofProject.RestartFourPhaseRecoveredReconstruction
public import ProofProject.GeneralSquaredWeightJointAnalyticity

@[expose] public section


/-!
# The analytic coefficient chart at restart four

The coefficient state is the recovery root together with the four lower
coefficients of the incoming monic quartic. The forward map is exactly; the inverse is the explicit finite-moment recovery constructed in
the preceding files. Both maps are analytic on their regular loci and are
exact inverses there.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

abbrev RestartFourPhaseCoefficientState := ℝ × (Fin 4 → ℝ)

def restartFourPhaseCoefficientChartToWeight
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) : Fin 6 → ℝ :=
  restartFourPhaseCoefficientWeight d q c.1
    (generalMonicPolynomial 4 c.2)

def restartFourPhaseWeightToCoefficientChart
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    RestartFourPhaseCoefficientState :=
  (degreeFourRecoveredRoot (restartFourCoreRoot d q) w,
    generalMonicCoefficients 4 (restartFourCoreRoot d q) w)

@[simp] theorem generalMonicPolynomial_coeff_fin
    {r : ℕ} (c : Fin r → ℝ) (j : Fin r) :
    (generalMonicPolynomial r c).coeff (j : ℕ) = c j := by
  rw [generalMonicPolynomial, coeff_add]
  have hj : (X ^ r : ℝ[X]).coeff (j : ℕ) = 0 := by
    rw [coeff_X_pow, if_neg]
    exact Nat.ne_of_lt j.isLt
  rw [hj, zero_add, finsetSum_coeff]
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _hk hkj
    simp only [coeff_C_mul, coeff_X_pow]
    rw [if_neg]
    · ring
    · intro hcoe
      apply hkj
      exact Fin.ext hcoe.symm
  · simp

/-- Exact left-inverse identity for the coefficient chart. -/
theorem restartFourPhaseWeightToCoefficientChart_toWeight
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hraw :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q c.1
          (generalMonicPolynomial 4 c.2) i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c)).det ≠ 0) :
    restartFourPhaseWeightToCoefficientChart d q
        (restartFourPhaseCoefficientChartToWeight d q c) = c := by
  let A := generalMonicPolynomial 4 c.2
  let w := restartFourPhaseCoefficientChartToWeight d q c
  have hA : IsMonicOfDegree A 4 := by
    exact generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2
  have hnormalizer :
      restartFourPhaseCoefficientNormalizer d q c.1 A ≠ 0 := by
    rw [restartFourPhaseCoefficientNormalizer]
    exact inv_ne_zero hraw
  have hroot :
      degreeFourRecoveredRoot (restartFourCoreRoot d q) w = c.1 := by
    exact restartFourPhaseCoefficientWeight_recoveredRoot
      hcore hA hAeval hdet hnormalizer
  have hpoly :
      A = canonicalMonicPolynomial 4 (restartFourCoreRoot d q) w := by
    exact restartFourPhasePolynomial_eq_canonicalMonicPolynomial
      hcore hA hAeval hdet
  have hcoeff :
      generalMonicCoefficients 4 (restartFourCoreRoot d q) w = c.2 := by
    funext j
    have hp := congrArg (fun p : ℝ[X] ↦ p.coeff (j : ℕ)) hpoly
    simpa only [A, canonicalMonicPolynomial,
      generalMonicPolynomial_coeff_fin] using hp.symm
  exact Prod.ext hroot hcoeff

/-- Exact right-inverse identity for every regular mass-one weight. -/
theorem restartFourPhaseCoefficientChartToWeight_toChart
    {d : RestartFourAlgebraicData} {q : ℝ} {w : Fin 6 → ℝ}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q) w).det ≠ 0)
    (hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q) w ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1) :
    restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseWeightToCoefficientChart d q w) = w := by
  simpa only [restartFourPhaseCoefficientChartToWeight,
    restartFourPhaseWeightToCoefficientChart,
    degreeFourRecoveredPolynomial, canonicalMonicPolynomial] using
      restartFourPhaseCoefficientWeight_recovered_reconstruct
        hcore hdet hscale hAeval hsum

/-- The forward coefficient chart is analytic wherever its displayed
denominators are nonzero. -/
theorem restartFourPhaseCoefficientChartToWeight_analyticAt
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hraw :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q c.1
          (generalMonicPolynomial 4 c.2) i) ≠ 0) :
    AnalyticAt ℝ (restartFourPhaseCoefficientChartToWeight d q) c := by
  have hdelta (i : Fin 6) :
      (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have heval (i : Fin 6) : AnalyticAt ℝ
      (fun x : RestartFourPhaseCoefficientState ↦
        (generalMonicPolynomial 4 x.2).eval
          (restartFourCoreRoot d q i)) c := by
    simp only [generalMonicPolynomial_eval, generalMonicEval,
      lowerPolynomialEval]
    apply analyticAt_const.add
    apply Finset.univ.analyticAt_fun_sum
    intro j _hj
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    have hcoord : AnalyticAt ℝ
        (fun x : RestartFourPhaseCoefficientState ↦ x.2 j) c := by
      change AnalyticAt ℝ (proj ∘ fun x ↦ x.2) c
      exact (proj.analyticAt c.2).comp analyticAt_snd
    exact hcoord.mul analyticAt_const
  have hrawAnalytic (i : Fin 6) : AnalyticAt ℝ
      (fun x : RestartFourPhaseCoefficientState ↦
        restartFourPhaseCoefficientRawWeight d q x.1
          (generalMonicPolynomial 4 x.2) i) c := by
    unfold restartFourPhaseCoefficientRawWeight
    exact (analyticAt_const.sub analyticAt_fst).div
      ((heval i).mul analyticAt_const)
      (mul_ne_zero (hAeval i) (hdelta i))
  have hsumAnalytic : AnalyticAt ℝ
      (fun x : RestartFourPhaseCoefficientState ↦
        ∑ i : Fin 6,
          restartFourPhaseCoefficientRawWeight d q x.1
            (generalMonicPolynomial 4 x.2) i) c :=
    Finset.univ.analyticAt_fun_sum fun i _ ↦ hrawAnalytic i
  have hnormalizer : AnalyticAt ℝ
      (fun x : RestartFourPhaseCoefficientState ↦
        restartFourPhaseCoefficientNormalizer d q x.1
          (generalMonicPolynomial 4 x.2)) c := by
    unfold restartFourPhaseCoefficientNormalizer
    exact hsumAnalytic.inv hraw
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℝ
    (fun x : RestartFourPhaseCoefficientState ↦
      restartFourPhaseCoefficientNormalizer d q x.1
          (generalMonicPolynomial 4 x.2) *
        restartFourPhaseCoefficientRawWeight d q x.1
          (generalMonicPolynomial 4 x.2) i) c
  exact hnormalizer.mul (hrawAnalytic i)

/-- The explicit recovered inverse is analytic on the regular locus. -/
theorem restartFourPhaseWeightToCoefficientChart_analyticAt
    {d : RestartFourAlgebraicData} {q : ℝ} {w : Fin 6 → ℝ}
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q) w).det ≠ 0)
    (hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q) w ≠ 0) :
    AnalyticAt ℝ (restartFourPhaseWeightToCoefficientChart d q) w := by
  let lam := restartFourCoreRoot d q
  have hlam (i : Fin 6) : AnalyticAt ℝ
      (fun _ : (Fin 6 → ℝ) ↦ lam i) w := analyticAt_const
  have hw (i : Fin 6) : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ v i) w := by
    let proj : (Fin 6 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact proj.analyticAt w
  have hcoeff : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ generalMonicCoefficients 4 lam v) w :=
    analyticAt_generalMonicCoefficients_comp 4
      (fun _ : (Fin 6 → ℝ) ↦ lam) (fun v ↦ v) hlam hw hdet
  have heval (i : Fin 6) : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (canonicalMonicPolynomial 4 lam v).eval (lam i)) w :=
    analyticAt_canonicalMonicPolynomial_comp_eval 4
      (fun _ : (Fin 6 → ℝ) ↦ lam) (fun v ↦ v) (fun _ ↦ lam i)
      hlam hw analyticAt_const hdet
  have hscaleAnalytic : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ degreeFourRecoveredScale lam v) w := by
    unfold degreeFourRecoveredScale degreeFourRecoveredPolynomial
    apply Finset.univ.analyticAt_fun_sum
    intro i _hi
    exact ((hw i).mul (heval i)).mul analyticAt_const
  have hconstantAnalytic : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ degreeFourRecoveredConstant lam v) w := by
    unfold degreeFourRecoveredConstant degreeFourRecoveredPolynomial
    apply (Finset.univ.analyticAt_fun_sum fun i _ ↦
      ((hw i).mul (heval i)).mul analyticAt_const).sub
    exact hscaleAnalytic.mul analyticAt_const
  have hroot : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦ degreeFourRecoveredRoot lam v) w := by
    unfold degreeFourRecoveredRoot
    exact hconstantAnalytic.neg.div hscaleAnalytic hscale
  exact hroot.prod hcoeff

end

end ProofProject
