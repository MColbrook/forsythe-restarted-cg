module

public import ProofProject.SixNodeSignedEndpointMovingNormalQuotientPrimaryJet

@[expose] public section


/-!
# Explicit endpoint recovery units on the regular locus

The phase-valued endpoint recovery units are rewritten here using only the
canonical weight data. Unlike a pointwise chosen recovered phase, these
formulas are smooth scalar functions of the weight and the two
labelled roots, so they can be transported through the signed endpoint
chart and extended to its zero-amplitude face.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

set_option maxHeartbeats 3000000

def sixNodeExplicitLowerLeftEndpointRecoveryUnit
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  threeStepWeightEnergy lam w * sixNodeNodalWeight lam 1 *
      (sigma - lam 1) /
    (sixNodeCanonicalCubic lam w).eval (lam 1) / (lam 2 - rho)

def sixNodeExplicitLowerRightEndpointRecoveryUnit
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  threeStepWeightEnergy lam w * sixNodeNodalWeight lam 2 *
      (lam 2 - sigma) /
    (sixNodeCanonicalCubic lam w).eval (lam 2) / (rho - lam 1)

def sixNodeExplicitUpperLeftEndpointRecoveryUnit
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  threeStepWeightEnergy lam w * sixNodeNodalWeight lam 3 *
      (rho - lam 3) /
    (sixNodeCanonicalCubic lam w).eval (lam 3) / (lam 4 - sigma)

def sixNodeExplicitUpperRightEndpointRecoveryUnit
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  threeStepWeightEnergy lam w * sixNodeNodalWeight lam 4 *
      (lam 4 - rho) /
    (sixNodeCanonicalCubic lam w).eval (lam 4) / (sigma - lam 3)

/-! ## Smoothness of the canonical units -/

/-- The left-lower recovery unit is an smooth function of the weight
and the two labelled roots wherever its two displayed denominators do not
vanish. -/
theorem contDiffAt_sixNodeExplicitLowerLeftEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 1) ≠ 0)
    (hrhoRight : rho ≠ lam 2) :
    ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitLowerLeftEndpointRecoveryUnit
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := by fun_prop
  have henergyRaw := (contDiffAt_threeStepWeightEnergy lam hdet).comp
    (w, (rho, sigma)) hw
  have henergy : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hevalRaw := (contDiffAt_threeStepWeightEval lam hdet (lam 1)).comp
    (w, (rho, sigma)) hw
  have heval : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEval lam p.1 (lam 1)) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using hevalRaw
  have hnum : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 1 *
          (p.2.2 - lam 1)) (w, (rho, sigma)) := by
    exact (henergy.mul contDiffAt_const).mul (by fun_prop)
  have hlast : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        lam 2 - p.2.1) (w, (rho, sigma)) := by fun_prop
  have hdiv : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 1 *
            (p.2.2 - lam 1)) / threeStepWeightEval lam p.1 (lam 1) /
          (lam 2 - p.2.1)) (w, (rho, sigma)) := by
    exact (hnum.div heval
      (by simpa [sixNodeCanonicalCubic_eval] using hcubic)).div
        hlast (sub_ne_zero.mpr hrhoRight.symm)
  simpa only [sixNodeExplicitLowerLeftEndpointRecoveryUnit,
    sixNodeCanonicalCubic_eval] using hdiv

/-- Smoothness of the right-lower recovery unit. -/
theorem contDiffAt_sixNodeExplicitLowerRightEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 2) ≠ 0)
    (hrhoLeft : rho ≠ lam 1) :
    ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitLowerRightEndpointRecoveryUnit
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := by fun_prop
  have henergyRaw := (contDiffAt_threeStepWeightEnergy lam hdet).comp
    (w, (rho, sigma)) hw
  have henergy : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hevalRaw := (contDiffAt_threeStepWeightEval lam hdet (lam 2)).comp
    (w, (rho, sigma)) hw
  have heval : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEval lam p.1 (lam 2)) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using hevalRaw
  have hnum : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 2 *
          (lam 2 - p.2.2)) (w, (rho, sigma)) := by
    exact (henergy.mul contDiffAt_const).mul (by fun_prop)
  have hlast : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        p.2.1 - lam 1) (w, (rho, sigma)) := by fun_prop
  have hdiv : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 2 *
            (lam 2 - p.2.2)) / threeStepWeightEval lam p.1 (lam 2) /
          (p.2.1 - lam 1)) (w, (rho, sigma)) := by
    exact (hnum.div heval
      (by simpa [sixNodeCanonicalCubic_eval] using hcubic)).div
        hlast (sub_ne_zero.mpr hrhoLeft)
  simpa only [sixNodeExplicitLowerRightEndpointRecoveryUnit,
    sixNodeCanonicalCubic_eval] using hdiv

/-- Smoothness of the left-upper recovery unit. -/
theorem contDiffAt_sixNodeExplicitUpperLeftEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 3) ≠ 0)
    (hsigmaRight : sigma ≠ lam 4) :
    ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitUpperLeftEndpointRecoveryUnit
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := by fun_prop
  have henergyRaw := (contDiffAt_threeStepWeightEnergy lam hdet).comp
    (w, (rho, sigma)) hw
  have henergy : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hevalRaw := (contDiffAt_threeStepWeightEval lam hdet (lam 3)).comp
    (w, (rho, sigma)) hw
  have heval : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEval lam p.1 (lam 3)) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using hevalRaw
  have hnum : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 3 *
          (p.2.1 - lam 3)) (w, (rho, sigma)) := by
    exact (henergy.mul contDiffAt_const).mul (by fun_prop)
  have hlast : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        lam 4 - p.2.2) (w, (rho, sigma)) := by fun_prop
  have hdiv : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 3 *
            (p.2.1 - lam 3)) / threeStepWeightEval lam p.1 (lam 3) /
          (lam 4 - p.2.2)) (w, (rho, sigma)) := by
    exact (hnum.div heval
      (by simpa [sixNodeCanonicalCubic_eval] using hcubic)).div
        hlast (sub_ne_zero.mpr hsigmaRight.symm)
  simpa only [sixNodeExplicitUpperLeftEndpointRecoveryUnit,
    sixNodeCanonicalCubic_eval] using hdiv

/-- Smoothness of the right-upper recovery unit. -/
theorem contDiffAt_sixNodeExplicitUpperRightEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 4) ≠ 0)
    (hsigmaLeft : sigma ≠ lam 3) :
    ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitUpperRightEndpointRecoveryUnit
          lam p.1 p.2.1 p.2.2) (w, (rho, sigma)) := by
  have hw : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦ p.1)
      (w, (rho, sigma)) := by fun_prop
  have henergyRaw := (contDiffAt_threeStepWeightEnergy lam hdet).comp
    (w, (rho, sigma)) hw
  have henergy : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using henergyRaw
  have hevalRaw := (contDiffAt_threeStepWeightEval lam hdet (lam 4)).comp
    (w, (rho, sigma)) hw
  have heval : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEval lam p.1 (lam 4)) (w, (rho, sigma)) := by
    simpa only [Function.comp_def] using hevalRaw
  have hnum : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 4 *
          (lam 4 - p.2.1)) (w, (rho, sigma)) := by
    exact (henergy.mul contDiffAt_const).mul (by fun_prop)
  have hlast : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        p.2.2 - lam 3) (w, (rho, sigma)) := by fun_prop
  have hdiv : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (threeStepWeightEnergy lam p.1 * sixNodeNodalWeight lam 4 *
            (lam 4 - p.2.1)) / threeStepWeightEval lam p.1 (lam 4) /
          (p.2.2 - lam 3)) (w, (rho, sigma)) := by
    exact (hnum.div heval
      (by simpa [sixNodeCanonicalCubic_eval] using hcubic)).div
        hlast (sub_ne_zero.mpr hsigmaLeft)
  simpa only [sixNodeExplicitUpperRightEndpointRecoveryUnit,
    sixNodeCanonicalCubic_eval] using hdiv

/-- The canonical explicit left-lower recovery identity, including regular
zero-weight states. -/
theorem weight_one_eq_lowerGap_mul_explicitLeftEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 1) ≠ 0)
    (hrhoRight : rho ≠ lam 2) :
    w 1 = sixNodeLowerRootGapWeight lam rho *
      sixNodeExplicitLowerLeftEndpointRecoveryUnit lam w rho sigma := by
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  have hphaseK : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
    exact hK
  have hphaseCubic : phase.cubic.eval (lam 1) ≠ 0 := by
    simpa [hphase.cubic_eq] using hcubic
  have h := phase.weight_one_eq_lowerGap_mul_leftEndpointUnit
    hphaseK hphaseCubic hrhoRight
  simpa [hphase.weight_eq, hphase.cubic_eq, hphase.energy_eq,
    sixNodeLowerLeftEndpointRecoveryUnit,
    sixNodeExplicitLowerLeftEndpointRecoveryUnit, div_div] using h

theorem weight_two_eq_lowerGap_mul_explicitRightEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 2) ≠ 0)
    (hrhoLeft : rho ≠ lam 1) :
    w 2 = sixNodeLowerRootGapWeight lam rho *
      sixNodeExplicitLowerRightEndpointRecoveryUnit lam w rho sigma := by
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  have hphaseK : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
    exact hK
  have hphaseCubic : phase.cubic.eval (lam 2) ≠ 0 := by
    simpa [hphase.cubic_eq] using hcubic
  have h := phase.weight_two_eq_lowerGap_mul_rightEndpointUnit
    hphaseK hphaseCubic hrhoLeft
  simpa [hphase.weight_eq, hphase.cubic_eq, hphase.energy_eq,
    sixNodeLowerRightEndpointRecoveryUnit,
    sixNodeExplicitLowerRightEndpointRecoveryUnit, div_div] using h

theorem weight_three_eq_upperGap_mul_explicitLeftEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 3) ≠ 0)
    (hsigmaRight : sigma ≠ lam 4) :
    w 3 = sixNodeUpperRootGapWeight lam sigma *
      sixNodeExplicitUpperLeftEndpointRecoveryUnit lam w rho sigma := by
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  have hphaseK : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
    exact hK
  have hphaseCubic : phase.cubic.eval (lam 3) ≠ 0 := by
    simpa [hphase.cubic_eq] using hcubic
  have h := phase.weight_three_eq_upperGap_mul_leftEndpointUnit
    hphaseK hphaseCubic hsigmaRight
  simpa [hphase.weight_eq, hphase.cubic_eq, hphase.energy_eq,
    sixNodeUpperLeftEndpointRecoveryUnit,
    sixNodeExplicitUpperLeftEndpointRecoveryUnit, div_div] using h

theorem weight_four_eq_upperGap_mul_explicitRightEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 4) ≠ 0)
    (hsigmaLeft : sigma ≠ lam 3) :
    w 4 = sixNodeUpperRootGapWeight lam sigma *
      sixNodeExplicitUpperRightEndpointRecoveryUnit lam w rho sigma := by
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  have hphaseK : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
    exact hK
  have hphaseCubic : phase.cubic.eval (lam 4) ≠ 0 := by
    simpa [hphase.cubic_eq] using hcubic
  have h := phase.weight_four_eq_upperGap_mul_rightEndpointUnit
    hphaseK hphaseCubic hsigmaLeft
  simpa [hphase.weight_eq, hphase.cubic_eq, hphase.energy_eq,
    sixNodeUpperRightEndpointRecoveryUnit,
    sixNodeExplicitUpperRightEndpointRecoveryUnit, div_div] using h

theorem sixNodeExplicitLowerLeftEndpointRecoveryUnit_pos
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 1) ≠ 0)
    (hrho : rho ∈ Ioo (lam 1) (lam 2)) :
    0 < sixNodeExplicitLowerLeftEndpointRecoveryUnit lam w rho sigma := by
  obtain ⟨phase, hphase⟩ := exists_sixNodeCanonicalFactorPhase hlam hw
  have hphaseK : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
    exact hK
  have hphaseCubic : phase.cubic.eval (lam 1) ≠ 0 := by
    simpa [hphase.cubic_eq] using hcubic
  have h := sixNodeLowerLeftEndpointRecoveryUnit_pos
    phase hphaseK hphaseCubic (by simpa [hphase.weight_eq] using hw 1) hrho
  simpa [hphase.cubic_eq, hphase.energy_eq,
    sixNodeLowerLeftEndpointRecoveryUnit,
    sixNodeExplicitLowerLeftEndpointRecoveryUnit, div_div] using h

theorem sixNodeExplicitLowerRightEndpointRecoveryUnit_pos
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 2) ≠ 0)
    (hrho : rho ∈ Ioo (lam 1) (lam 2)) :
    0 < sixNodeExplicitLowerRightEndpointRecoveryUnit lam w rho sigma := by
  obtain ⟨phase, hphase⟩ := exists_sixNodeCanonicalFactorPhase hlam hw
  have hphaseK : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
    exact hK
  have hphaseCubic : phase.cubic.eval (lam 2) ≠ 0 := by
    simpa [hphase.cubic_eq] using hcubic
  have h := sixNodeLowerRightEndpointRecoveryUnit_pos
    phase hphaseK hphaseCubic (by simpa [hphase.weight_eq] using hw 2) hrho
  simpa [hphase.cubic_eq, hphase.energy_eq,
    sixNodeLowerRightEndpointRecoveryUnit,
    sixNodeExplicitLowerRightEndpointRecoveryUnit, div_div] using h

theorem sixNodeExplicitUpperLeftEndpointRecoveryUnit_pos
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 3) ≠ 0)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeExplicitUpperLeftEndpointRecoveryUnit lam w rho sigma := by
  obtain ⟨phase, hphase⟩ := exists_sixNodeCanonicalFactorPhase hlam hw
  have hphaseK : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
    exact hK
  have hphaseCubic : phase.cubic.eval (lam 3) ≠ 0 := by
    simpa [hphase.cubic_eq] using hcubic
  have hgap : 0 < sixNodeUpperRootGapWeight lam sigma :=
    sixNodeUpperRootGapWeight_pos hsigma
  have heq := phase.weight_three_eq_upperGap_mul_leftEndpointUnit
    hphaseK hphaseCubic hsigma.2.ne
  have hw3 : 0 < phase.weight 3 := by simpa [hphase.weight_eq] using hw 3
  rw [heq] at hw3
  have h := pos_of_mul_pos_right hw3 hgap.le
  simpa [hphase.cubic_eq, hphase.energy_eq,
    sixNodeUpperLeftEndpointRecoveryUnit,
    sixNodeExplicitUpperLeftEndpointRecoveryUnit, div_div] using h

theorem sixNodeExplicitUpperRightEndpointRecoveryUnit_pos
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : (sixNodeCanonicalCubic lam w).eval (lam 4) ≠ 0)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeExplicitUpperRightEndpointRecoveryUnit lam w rho sigma := by
  obtain ⟨phase, hphase⟩ := exists_sixNodeCanonicalFactorPhase hlam hw
  have hphaseK : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) := by
    rw [← sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase]
    exact hK
  have hphaseCubic : phase.cubic.eval (lam 4) ≠ 0 := by
    simpa [hphase.cubic_eq] using hcubic
  have hgap : 0 < sixNodeUpperRootGapWeight lam sigma :=
    sixNodeUpperRootGapWeight_pos hsigma
  have heq := phase.weight_four_eq_upperGap_mul_rightEndpointUnit
    hphaseK hphaseCubic hsigma.1.ne'
  have hw4 : 0 < phase.weight 4 := by simpa [hphase.weight_eq] using hw 4
  rw [heq] at hw4
  have h := pos_of_mul_pos_right hw4 hgap.le
  simpa [hphase.cubic_eq, hphase.energy_eq,
    sixNodeUpperRightEndpointRecoveryUnit,
    sixNodeExplicitUpperRightEndpointRecoveryUnit, div_div] using h

end

end ProofProject
