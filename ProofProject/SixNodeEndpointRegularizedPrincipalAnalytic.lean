module

public import ProofProject.SixNodeEndpointRegularizedPrincipal
public import ProofProject.ThreeStepAnalyticity

@[expose] public section


/-!
# Analyticity of the endpoint-regularized root principals

The endpoint-regularized principal coefficients are rational functions of
the weight and the two labelled roots.  Their denominators are nonzero on
the regular locus, so the smooth statements used by the finite-order
arguments admit the analytic strengthening needed by four-line local-ring
division.
-/

namespace ProofProject

noncomputable section

/-- Analyticity of the lower endpoint-regularized principal coefficient. -/
theorem analyticAt_sixNodeLowerRootRegularizedPrincipalCoefficient
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma) :
    AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeLowerRootRegularizedPrincipalCoefficient
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := analyticAt_fst
  have henergyRaw := (analyticAt_threeStepWeightEnergy lam hdet).comp hw
  have henergy : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hrho : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.1)
      (w, (rho, sigma)) :=
    analyticAt_fst.comp analyticAt_snd
  have hsigma : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.2)
      (w, (rho, sigma)) :=
    analyticAt_snd.comp analyticAt_snd
  have hnum : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        2 * sixNodeLowerNodalGapQuotient lam p.2.1)
      (w, (rho, sigma)) := by
    unfold sixNodeLowerNodalGapQuotient
    exact analyticAt_const.mul
      (((((hrho.sub analyticAt_const).mul
        (hrho.sub analyticAt_const)).mul
          (hrho.sub analyticAt_const)).mul
            (hrho.sub analyticAt_const)).neg)
  have hsep : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        p.2.1 - p.2.2) (w, (rho, sigma)) := by
    exact hrho.sub hsigma
  have hdenNe : threeStepWeightEnergy lam w * (rho - sigma) ≠ 0 :=
    mul_ne_zero hH (sub_ne_zero.mpr hrs)
  have hdiv : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (2 * sixNodeLowerNodalGapQuotient lam p.2.1) /
          (threeStepWeightEnergy lam p.1 * (p.2.1 - p.2.2)))
      (w, (rho, sigma)) := by
    exact hnum.div (henergy.mul hsep) hdenNe
  simpa only [sixNodeLowerRootRegularizedPrincipalCoefficient] using hdiv

/-- Analyticity of the upper endpoint-regularized principal coefficient. -/
theorem analyticAt_sixNodeUpperRootRegularizedPrincipalCoefficient
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma) :
    AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeUpperRootRegularizedPrincipalCoefficient
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := analyticAt_fst
  have henergyRaw := (analyticAt_threeStepWeightEnergy lam hdet).comp hw
  have henergy : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hrho : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.1)
      (w, (rho, sigma)) :=
    analyticAt_fst.comp analyticAt_snd
  have hsigma : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.2)
      (w, (rho, sigma)) :=
    analyticAt_snd.comp analyticAt_snd
  have hnum : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        2 * sixNodeUpperNodalGapQuotient lam p.2.2)
      (w, (rho, sigma)) := by
    unfold sixNodeUpperNodalGapQuotient
    exact analyticAt_const.mul
      (((((hsigma.sub analyticAt_const).mul
        (hsigma.sub analyticAt_const)).mul
          (hsigma.sub analyticAt_const)).mul
            (hsigma.sub analyticAt_const)).neg)
  have hsep : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        p.2.2 - p.2.1) (w, (rho, sigma)) := by
    exact hsigma.sub hrho
  have hdenNe : threeStepWeightEnergy lam w * (sigma - rho) ≠ 0 :=
    mul_ne_zero hH (sub_ne_zero.mpr hrs.symm)
  have hdiv : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (2 * sixNodeUpperNodalGapQuotient lam p.2.2) /
          (threeStepWeightEnergy lam p.1 * (p.2.2 - p.2.1)))
      (w, (rho, sigma)) := by
    exact hnum.div (henergy.mul hsep) hdenNe
  simpa only [sixNodeUpperRootRegularizedPrincipalCoefficient] using hdiv

end

end ProofProject
