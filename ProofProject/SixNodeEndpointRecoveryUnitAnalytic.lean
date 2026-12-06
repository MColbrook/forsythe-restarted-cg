module

public import ProofProject.SixNodeExplicitEndpointRecoveryUnits
public import ProofProject.SixNodeSignedSourceAnalyticOuterAdapter
public import ProofProject.SixNodeSignedEndpointMovingNormalPrincipalSigns

@[expose] public section


/-!
# Analytic endpoint recovery units

The explicit endpoint units are rational functions of the weight and the
two labelled roots. The finite-order arguments only needed their
smoothness. The self-dual two-face local-ring argument needs the stronger
analytic germ, which follows from the same denominator separation.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

private theorem analyticAt_sixNodeExplicitLowerLeftEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 1) ≠ 0)
    (hrhoRight : rho ≠ lam 2) :
    AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitLowerLeftEndpointRecoveryUnit
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := analyticAt_fst
  have henergyRaw := (analyticAt_threeStepWeightEnergy lam hdet).comp hw
  have henergy : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hevalRaw := (analyticAt_threeStepWeightEval lam hdet (lam 1)).comp hw
  have heval : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEval lam p.1 (lam 1)) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using hevalRaw
  have hsigma : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.2)
      (w, (rho, sigma)) := analyticAt_snd.comp analyticAt_snd
  have hrho : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.1)
      (w, (rho, sigma)) := analyticAt_fst.comp analyticAt_snd
  have hnum : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 1 *
          (p.2.2 - lam 1)) (w, (rho, sigma)) :=
    (henergy.mul analyticAt_const).mul (hsigma.sub analyticAt_const)
  have hlast : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        lam 2 - p.2.1) (w, (rho, sigma)) :=
    analyticAt_const.sub hrho
  have hdiv : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 1 *
            (p.2.2 - lam 1)) / threeStepWeightEval lam p.1 (lam 1) /
          (lam 2 - p.2.1)) (w, (rho, sigma)) := by
    exact (hnum.div heval
      (by simpa [sixNodeCanonicalCubic_eval] using hcubic)).div
        hlast (sub_ne_zero.mpr hrhoRight.symm)
  simpa only [sixNodeExplicitLowerLeftEndpointRecoveryUnit,
    sixNodeCanonicalCubic_eval] using hdiv

private theorem analyticAt_sixNodeExplicitLowerRightEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 2) ≠ 0)
    (hrhoLeft : rho ≠ lam 1) :
    AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitLowerRightEndpointRecoveryUnit
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := analyticAt_fst
  have henergyRaw := (analyticAt_threeStepWeightEnergy lam hdet).comp hw
  have henergy : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hevalRaw := (analyticAt_threeStepWeightEval lam hdet (lam 2)).comp hw
  have heval : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEval lam p.1 (lam 2)) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using hevalRaw
  have hsigma : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.2)
      (w, (rho, sigma)) := analyticAt_snd.comp analyticAt_snd
  have hrho : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.1)
      (w, (rho, sigma)) := analyticAt_fst.comp analyticAt_snd
  have hnum : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 2 *
          (lam 2 - p.2.2)) (w, (rho, sigma)) :=
    (henergy.mul analyticAt_const).mul (analyticAt_const.sub hsigma)
  have hlast : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        p.2.1 - lam 1) (w, (rho, sigma)) :=
    hrho.sub analyticAt_const
  have hdiv : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 2 *
            (lam 2 - p.2.2)) / threeStepWeightEval lam p.1 (lam 2) /
          (p.2.1 - lam 1)) (w, (rho, sigma)) := by
    exact (hnum.div heval
      (by simpa [sixNodeCanonicalCubic_eval] using hcubic)).div
        hlast (sub_ne_zero.mpr hrhoLeft)
  simpa only [sixNodeExplicitLowerRightEndpointRecoveryUnit,
    sixNodeCanonicalCubic_eval] using hdiv

private theorem analyticAt_sixNodeExplicitUpperLeftEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 3) ≠ 0)
    (hsigmaRight : sigma ≠ lam 4) :
    AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitUpperLeftEndpointRecoveryUnit
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := analyticAt_fst
  have henergyRaw := (analyticAt_threeStepWeightEnergy lam hdet).comp hw
  have henergy : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hevalRaw := (analyticAt_threeStepWeightEval lam hdet (lam 3)).comp hw
  have heval : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEval lam p.1 (lam 3)) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using hevalRaw
  have hrho : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.1)
      (w, (rho, sigma)) := analyticAt_fst.comp analyticAt_snd
  have hsigma : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.2)
      (w, (rho, sigma)) := analyticAt_snd.comp analyticAt_snd
  have hnum : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 3 *
          (p.2.1 - lam 3)) (w, (rho, sigma)) :=
    (henergy.mul analyticAt_const).mul (hrho.sub analyticAt_const)
  have hlast : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        lam 4 - p.2.2) (w, (rho, sigma)) :=
    analyticAt_const.sub hsigma
  have hdiv : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 3 *
            (p.2.1 - lam 3)) / threeStepWeightEval lam p.1 (lam 3) /
          (lam 4 - p.2.2)) (w, (rho, sigma)) := by
    exact (hnum.div heval
      (by simpa [sixNodeCanonicalCubic_eval] using hcubic)).div
        hlast (sub_ne_zero.mpr hsigmaRight.symm)
  simpa only [sixNodeExplicitUpperLeftEndpointRecoveryUnit,
    sixNodeCanonicalCubic_eval] using hdiv

private theorem analyticAt_sixNodeExplicitUpperRightEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 4) ≠ 0)
    (hsigmaLeft : sigma ≠ lam 3) :
    AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitUpperRightEndpointRecoveryUnit
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := analyticAt_fst
  have henergyRaw := (analyticAt_threeStepWeightEnergy lam hdet).comp hw
  have henergy : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hevalRaw := (analyticAt_threeStepWeightEval lam hdet (lam 4)).comp hw
  have heval : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEval lam p.1 (lam 4)) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using hevalRaw
  have hrho : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.1)
      (w, (rho, sigma)) := analyticAt_fst.comp analyticAt_snd
  have hsigma : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.2.2)
      (w, (rho, sigma)) := analyticAt_snd.comp analyticAt_snd
  have hnum : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 4 *
          (lam 4 - p.2.1)) (w, (rho, sigma)) :=
    (henergy.mul analyticAt_const).mul (analyticAt_const.sub hrho)
  have hlast : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        p.2.2 - lam 3) (w, (rho, sigma)) :=
    hsigma.sub analyticAt_const
  have hdiv : AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 4 *
            (lam 4 - p.2.1)) / threeStepWeightEval lam p.1 (lam 4) /
          (p.2.2 - lam 3)) (w, (rho, sigma)) := by
    exact (hnum.div heval
      (by simpa [sixNodeCanonicalCubic_eval] using hcubic)).div
        hlast (sub_ne_zero.mpr hsigmaLeft)
  simpa only [sixNodeExplicitUpperRightEndpointRecoveryUnit,
    sixNodeCanonicalCubic_eval] using hdiv

/-- Analyticity of the endpoint-selected lower unit at its boundary root. -/
theorem analyticAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
    {lam base : Fin 6 → ℝ} {gamma : Fin 6} {sigma : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
          p.1 p.2.1 p.2.2) (base, (lam gamma, sigma)) := by
  rcases hgamma with rfl | rfl
  · simpa [sixNodeExplicitLowerEndpointRecoveryUnit] using
      analyticAt_sixNodeExplicitLowerLeftEndpointRecoveryUnit
        hdet hP.2.1.ne' (ne_of_lt hord.2.1)
  · simpa [sixNodeExplicitLowerEndpointRecoveryUnit] using
      analyticAt_sixNodeExplicitLowerRightEndpointRecoveryUnit
        hdet hP.2.2.1.ne' (ne_of_gt hord.2.1)

/-- Analyticity of the endpoint-selected upper unit at its boundary root. -/
theorem analyticAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
    {lam base : Fin 6 → ℝ} {beta : Fin 6} {rho : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbeta : beta = 3 ∨ beta = 4)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    AnalyticAt ℝ
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitUpperEndpointRecoveryUnit beta lam
          p.1 p.2.1 p.2.2) (base, (rho, lam beta)) := by
  rcases hbeta with rfl | rfl
  · simpa [sixNodeExplicitUpperEndpointRecoveryUnit] using
      analyticAt_sixNodeExplicitUpperLeftEndpointRecoveryUnit
        hdet hP.2.2.2.1.ne (ne_of_lt hord.2.2.2.1)
  · simpa [sixNodeExplicitUpperEndpointRecoveryUnit] using
      analyticAt_sixNodeExplicitUpperRightEndpointRecoveryUnit
        hdet hP.2.2.2.2.1.ne (ne_of_gt hord.2.2.2.1)

end

end ProofProject
