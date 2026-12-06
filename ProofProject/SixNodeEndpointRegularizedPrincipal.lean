module

public import ProofProject.SixNodeExplicitEndpointRecoveryUnits

@[expose] public section


/-!
# Endpoint-regularized root principal coefficients

The interior coefficient of contains the vanishing endpoint gap in
both numerator and denominator. The two definitions below cancel that gap
before any limiting argument. The final algebraic lemmas package the exact
cancellation with a signed-amplitude recovery unit.
-/

namespace ProofProject

noncomputable section

open Set

/-- The lower principal coefficient after endpoint-gap cancellation. -/
def sixNodeLowerRootRegularizedPrincipalCoefficient
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  (2 * sixNodeLowerNodalGapQuotient lam rho) /
    (threeStepWeightEnergy lam w * (rho - sigma))

/-- The reflected upper endpoint-regularized principal coefficient. -/
def sixNodeUpperRootRegularizedPrincipalCoefficient
    (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  (2 * sixNodeUpperNodalGapQuotient lam sigma) /
    (threeStepWeightEnergy lam w * (sigma - rho))

theorem sixNodeLowerRootRegularizedPrincipalCoefficient_neg
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hH : 0 < threeStepWeightEnergy lam w)
    {rho sigma : ℝ} (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    sixNodeLowerRootRegularizedPrincipalCoefficient lam w rho sigma < 0 := by
  have hq := sixNodeLowerNodalGapQuotient_pos hord hrho
  have hrs : rho < sigma :=
    lt_of_le_of_lt hrho.2 (lt_of_lt_of_le hord.2.2.1 hsigma.1)
  unfold sixNodeLowerRootRegularizedPrincipalCoefficient
  exact div_neg_of_pos_of_neg (mul_pos (by norm_num) hq)
    (mul_neg_of_pos_of_neg hH (sub_neg.mpr hrs))

theorem sixNodeUpperRootRegularizedPrincipalCoefficient_pos
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hH : 0 < threeStepWeightEnergy lam w)
    {rho sigma : ℝ} (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeUpperRootRegularizedPrincipalCoefficient lam w rho sigma := by
  have hq := sixNodeUpperNodalGapQuotient_pos hord hsigma
  have hrs : rho < sigma :=
    lt_of_le_of_lt hrho.2 (lt_of_lt_of_le hord.2.2.1 hsigma.1)
  unfold sixNodeUpperRootRegularizedPrincipalCoefficient
  exact div_pos (mul_pos (by norm_num) hq)
    (mul_pos hH (sub_pos.mpr hrs))

/-- Smoothness of the lower regularized coefficient. -/
theorem contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma) :
    ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeLowerRootRegularizedPrincipalCoefficient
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
  have hnum : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        2 * sixNodeLowerNodalGapQuotient lam p.2.1)
      (w, (rho, sigma)) := by
    unfold sixNodeLowerNodalGapQuotient
    fun_prop
  have hsep : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        p.2.1 - p.2.2) (w, (rho, sigma)) := by fun_prop
  have hden := henergy.mul hsep
  have hdenNe : threeStepWeightEnergy lam w * (rho - sigma) ≠ 0 :=
    mul_ne_zero hH (sub_ne_zero.mpr hrs)
  have hdiv : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (2 * sixNodeLowerNodalGapQuotient lam p.2.1) /
          (threeStepWeightEnergy lam p.1 * (p.2.1 - p.2.2)))
      (w, (rho, sigma)) := by
    exact hnum.div hden hdenNe
  simpa only [sixNodeLowerRootRegularizedPrincipalCoefficient] using
    hdiv

/-- Smoothness of the upper regularized coefficient. -/
theorem contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma) :
    ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeUpperRootRegularizedPrincipalCoefficient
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
  have hnum : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        2 * sixNodeUpperNodalGapQuotient lam p.2.2)
      (w, (rho, sigma)) := by
    unfold sixNodeUpperNodalGapQuotient
    fun_prop
  have hsep : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        p.2.2 - p.2.1) (w, (rho, sigma)) := by fun_prop
  have hden := henergy.mul hsep
  have hdenNe : threeStepWeightEnergy lam w * (sigma - rho) ≠ 0 :=
    mul_ne_zero hH (sub_ne_zero.mpr hrs.symm)
  have hdiv : ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        (2 * sixNodeUpperNodalGapQuotient lam p.2.2) /
          (threeStepWeightEnergy lam p.1 * (p.2.2 - p.2.1)))
      (w, (rho, sigma)) := by
    exact hnum.div hden hdenNe
  simpa only [sixNodeUpperRootRegularizedPrincipalCoefficient] using
    hdiv

/-- Exact cancellation of the lower signed-amplitude square, endpoint gap,
and nodal factor. -/
theorem lowerRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
    {lam w : Fin 6 → ℝ} {rho sigma x unit jet : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma) (hx : x ≠ 0)
    (hrecovery : x ^ 2 = sixNodeLowerRootGapWeight lam rho * unit)
    (hjet : jet =
      ((((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho) / (sigma - rho)) /
        x ^ 2)) :
    unit * jet =
      sixNodeLowerRootRegularizedPrincipalCoefficient lam w rho sigma := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [sixNodeNodalPolynomial_eval_eq_lowerGap_mul_quotient] at hjet
  unfold sixNodeLowerRootRegularizedPrincipalCoefficient
  rw [hjet]
  field_simp [hx2, hH, hrs]
  rw [hrecovery]
  ring

/-- Reflected upper cancellation. -/
theorem upperRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
    {lam w : Fin 6 → ℝ} {rho sigma y unit jet : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma) (hy : y ≠ 0)
    (hrecovery : y ^ 2 = sixNodeUpperRootGapWeight lam sigma * unit)
    (hjet : jet =
      ((((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma) / (rho - sigma)) /
        y ^ 2)) :
    unit * jet =
      sixNodeUpperRootRegularizedPrincipalCoefficient lam w rho sigma := by
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  rw [sixNodeNodalPolynomial_eval_eq_upperGap_mul_quotient] at hjet
  unfold sixNodeUpperRootRegularizedPrincipalCoefficient
  rw [hjet]
  field_simp [hy2, hH, hrs]
  rw [hrecovery]
  ring

end

end ProofProject
