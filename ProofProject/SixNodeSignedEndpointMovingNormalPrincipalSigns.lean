module

public import ProofProject.SixNodeSignedEndpointMovingNormalCollisionPrimary
public import ProofProject.SixNodeSignedEndpointMovingNormalStateSmooth
public import ProofProject.SixNodeSignedEndpointPositiveSheetFactorData
public import ProofProject.SixNodeEndpointRegularizedPrincipal
public import ProofProject.SmoothPuncturedAmplitudeExtension
public import ProofProject.SixNodeFixedCycleSigns
public import ProofProject.SixNodeNonnegativeFixedCycleSigns

@[expose] public section


/-!
# Endpoint signs of the moving-normal collision principals

The collision construction produces both outer quotients in one joint
signed-amplitude chart, but initially leaves their principal coefficients
as derivatives at the two-face corner. This module identifies those two
derivatives by continuation from the punctured positive sheet. The joint
structure is retained through that continuation; the proof branches only
when choosing the explicit left/right endpoint recovery unit.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

/-! ## Endpoint-selected recovery units -/

/-- Select the canonical lower recovery unit from the omitted endpoint. -/
def sixNodeExplicitLowerEndpointRecoveryUnit
    (gamma : Fin 6) (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  if gamma = 1 then
    sixNodeExplicitLowerLeftEndpointRecoveryUnit lam w rho sigma
  else
    sixNodeExplicitLowerRightEndpointRecoveryUnit lam w rho sigma

/-- Select the canonical upper recovery unit from the omitted endpoint. -/
def sixNodeExplicitUpperEndpointRecoveryUnit
    (beta : Fin 6) (lam w : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  if beta = 3 then
    sixNodeExplicitUpperLeftEndpointRecoveryUnit lam w rho sigma
  else
    sixNodeExplicitUpperRightEndpointRecoveryUnit lam w rho sigma

/-- The canonical energy at a nonnegative two-face base is positive as soon
as it is nonzero. -/
theorem sixNode_twoFace_base_energy_pos
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    0 < threeStepWeightEnergy lam base := by
  have hbaseNonnegative : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hbaseGamma]
    by_cases hib : i = beta
    · subst i
      rw [hbaseBeta]
    exact (hbaseRetained i hig hib).le
  have hnonnegative : 0 ≤ threeStepWeightEnergy lam base := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hbaseNonnegative i) (sq_nonneg _)
  exact lt_of_le_of_ne hnonnegative henergy.symm

/-- The current canonical cubic keeps the strict fixed-sheet nodal signs at
the two-face base. -/
theorem sixNode_twoFace_base_cubicSigns
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeFixedSheetCubicSigns lam (sixNodeCanonicalCubic lam base) := by
  have hbaseNonnegative : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hbaseGamma]
    by_cases hib : i = beta
    · subst i
      rw [hbaseBeta]
    exact (hbaseRetained i hig hib).le
  have hH := sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
    hbaseRetained henergy
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular hord.injective hdet henergy
  have hw : ∀ i, 0 ≤ phase.weight i := by
    simpa [hphase.weight_eq] using hbaseNonnegative
  have hs := phase.cubicSigns_of_nonnegative_fixedSheet
    (Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    hord hw (by simpa [hphase.energy_eq] using hH) hH
    (by simpa [hphase.cubic_eq] using hfixed)
  simpa [hphase.cubic_eq] using hs

/-- At an allowed lower endpoint, the selected explicit recovery unit has a
strictly positive boundary value. -/
theorem sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hH : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    0 < sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
      (lam gamma) (lam beta) := by
  rcases hgamma with rfl | rfl
  · rw [sixNodeExplicitLowerEndpointRecoveryUnit, if_pos rfl]
    unfold sixNodeExplicitLowerLeftEndpointRecoveryUnit
    have h1beta : lam 1 < lam beta := by
      rcases hbeta with rfl | rfl
      · exact hord.2.1.trans hord.2.2.1
      · exact (hord.2.1.trans hord.2.2.1).trans hord.2.2.2.1
    exact div_pos
      (div_pos
        (mul_pos (mul_pos hH (sixNodeNodalWeight_one_pos hord))
          (sub_pos.mpr h1beta)) hP.2.1)
      (sub_pos.mpr hord.2.1)
  · rw [sixNodeExplicitLowerEndpointRecoveryUnit,
      if_neg (by decide : (2 : Fin 6) ≠ 1)]
    unfold sixNodeExplicitLowerRightEndpointRecoveryUnit
    have h2beta : lam 2 < lam beta := by
      rcases hbeta with rfl | rfl
      · exact hord.2.2.1
      · exact hord.2.2.1.trans hord.2.2.2.1
    exact div_pos
      (div_pos
        (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg hH (sixNodeNodalWeight_two_neg hord))
          (sub_neg.mpr h2beta)) hP.2.2.1)
      (sub_pos.mpr hord.2.1)

/-- At an allowed upper endpoint, the selected explicit recovery unit has a
strictly positive boundary value. -/
theorem sixNodeExplicitUpperEndpointRecoveryUnit_base_pos
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hH : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    0 < sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
      (lam gamma) (lam beta) := by
  rcases hbeta with rfl | rfl
  · rw [sixNodeExplicitUpperEndpointRecoveryUnit, if_pos rfl]
    unfold sixNodeExplicitUpperLeftEndpointRecoveryUnit
    have hgamma3 : lam gamma < lam 3 := by
      rcases hgamma with rfl | rfl
      · exact hord.2.1.trans hord.2.2.1
      · exact hord.2.2.1
    exact div_pos
      (div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg
          (mul_pos hH (sixNodeNodalWeight_three_pos hord))
          (sub_neg.mpr hgamma3)) hP.2.2.2.1)
      (sub_pos.mpr hord.2.2.2.1)
  · rw [sixNodeExplicitUpperEndpointRecoveryUnit,
      if_neg (by decide : (4 : Fin 6) ≠ 3)]
    unfold sixNodeExplicitUpperRightEndpointRecoveryUnit
    have hgamma4 : lam gamma < lam 4 := by
      rcases hgamma with rfl | rfl
      · exact ((hord.2.1.trans hord.2.2.1).trans hord.2.2.2.1)
      · exact hord.2.2.1.trans hord.2.2.2.1
    exact div_pos
      (div_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hH (sixNodeNodalWeight_four_neg hord))
          (sub_pos.mpr hgamma4)) hP.2.2.2.2.1)
      (sub_pos.mpr hord.2.2.2.1)

/-- Smoothness of the endpoint-selected lower unit at its boundary root. -/
theorem contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
    {lam base : Fin 6 → ℝ} {gamma : Fin 6} {sigma : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
          p.1 p.2.1 p.2.2) (base, (lam gamma, sigma)) := by
  rcases hgamma with rfl | rfl
  · simpa [sixNodeExplicitLowerEndpointRecoveryUnit] using
      contDiffAt_sixNodeExplicitLowerLeftEndpointRecoveryUnit
        hdet hP.2.1.ne' (ne_of_lt hord.2.1)
  · simpa [sixNodeExplicitLowerEndpointRecoveryUnit] using
      contDiffAt_sixNodeExplicitLowerRightEndpointRecoveryUnit
        hdet hP.2.2.1.ne' (ne_of_gt hord.2.1)

/-- Smoothness of the endpoint-selected upper unit at its boundary root. -/
theorem contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
    {lam base : Fin 6 → ℝ} {beta : Fin 6} {rho : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbeta : beta = 3 ∨ beta = 4)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    ContDiffAt ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (ℝ × ℝ) ↦
        sixNodeExplicitUpperEndpointRecoveryUnit beta lam
          p.1 p.2.1 p.2.2) (base, (rho, lam beta)) := by
  rcases hbeta with rfl | rfl
  · simpa [sixNodeExplicitUpperEndpointRecoveryUnit] using
      contDiffAt_sixNodeExplicitUpperLeftEndpointRecoveryUnit
        hdet hP.2.2.2.1.ne (ne_of_lt hord.2.2.2.1)
  · simpa [sixNodeExplicitUpperEndpointRecoveryUnit] using
      contDiffAt_sixNodeExplicitUpperRightEndpointRecoveryUnit
        hdet hP.2.2.2.2.1.ne (ne_of_gt hord.2.2.2.1)

/-- The selected lower unit recovers the omitted endpoint weight on the
regular positive sheet. -/
theorem weight_gamma_eq_lowerGap_mul_explicitEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {gamma : Fin 6} {rho sigma : ℝ}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : ∀ i, (sixNodeCanonicalCubic lam w).eval (lam i) ≠ 0)
    (hrho : rho ∈ Ioo (lam 1) (lam 2)) :
    w gamma = sixNodeLowerRootGapWeight lam rho *
      sixNodeExplicitLowerEndpointRecoveryUnit gamma lam w rho sigma := by
  rcases hgamma with rfl | rfl
  · simpa [sixNodeExplicitLowerEndpointRecoveryUnit] using
      weight_one_eq_lowerGap_mul_explicitLeftEndpointRecoveryUnit
        hlam hdet henergy hK (hcubic 1) hrho.2.ne
  · simpa [sixNodeExplicitLowerEndpointRecoveryUnit] using
      weight_two_eq_lowerGap_mul_explicitRightEndpointRecoveryUnit
        hlam hdet henergy hK (hcubic 2) hrho.1.ne'

/-- The selected upper unit recovers the omitted endpoint weight. -/
theorem weight_beta_eq_upperGap_mul_explicitEndpointRecoveryUnit
    {lam w : Fin 6 → ℝ} {beta : Fin 6} {rho sigma : ℝ}
    (hbeta : beta = 3 ∨ beta = 4)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : ∀ i, (sixNodeCanonicalCubic lam w).eval (lam i) ≠ 0)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    w beta = sixNodeUpperRootGapWeight lam sigma *
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam w rho sigma := by
  rcases hbeta with rfl | rfl
  · simpa [sixNodeExplicitUpperEndpointRecoveryUnit] using
      weight_three_eq_upperGap_mul_explicitLeftEndpointRecoveryUnit
        hlam hdet henergy hK (hcubic 3) hsigma.2.ne
  · simpa [sixNodeExplicitUpperEndpointRecoveryUnit] using
      weight_four_eq_upperGap_mul_explicitRightEndpointRecoveryUnit
        hlam hdet henergy hK (hcubic 4) hsigma.1.ne'

/-- Positivity of the selected lower unit in the positive root rectangle. -/
theorem sixNodeExplicitLowerEndpointRecoveryUnit_pos
    {lam w : Fin 6 → ℝ} {gamma : Fin 6} {rho sigma : ℝ}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : ∀ i, (sixNodeCanonicalCubic lam w).eval (lam i) ≠ 0)
    (hrho : rho ∈ Ioo (lam 1) (lam 2)) :
    0 < sixNodeExplicitLowerEndpointRecoveryUnit gamma lam w rho sigma := by
  rcases hgamma with rfl | rfl
  · simpa [sixNodeExplicitLowerEndpointRecoveryUnit] using
      sixNodeExplicitLowerLeftEndpointRecoveryUnit_pos
        hlam hw hK (hcubic 1) hrho
  · simpa [sixNodeExplicitLowerEndpointRecoveryUnit] using
      sixNodeExplicitLowerRightEndpointRecoveryUnit_pos
        hlam hw hK (hcubic 2) hrho

/-- Positivity of the selected upper unit in the positive root rectangle. -/
theorem sixNodeExplicitUpperEndpointRecoveryUnit_pos
    {lam w : Fin 6 → ℝ} {beta : Fin 6} {rho sigma : ℝ}
    (hbeta : beta = 3 ∨ beta = 4)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma))
    (hcubic : ∀ i, (sixNodeCanonicalCubic lam w).eval (lam i) ≠ 0)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    0 < sixNodeExplicitUpperEndpointRecoveryUnit beta lam w rho sigma := by
  rcases hbeta with rfl | rfl
  · simpa [sixNodeExplicitUpperEndpointRecoveryUnit] using
      sixNodeExplicitUpperLeftEndpointRecoveryUnit_pos
        hlam hw hK (hcubic 3) hsigma
  · simpa [sixNodeExplicitUpperEndpointRecoveryUnit] using
      sixNodeExplicitUpperRightEndpointRecoveryUnit_pos
        hlam hw hK (hcubic 4) hsigma

/-- A positive fixed-sheet factorization has the displayed named roots in
the two strict root intervals. -/
theorem sixNode_positiveFixedSheet_namedRoots_mem_Ioo
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    {rho sigma : ℝ} (hrs : rho < sigma)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma)) :
    rho ∈ Ioo (lam 1) (lam 2) ∧ sigma ∈ Ioo (lam 3) (lam 4) := by
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hw
  have hH : 0 < phase.energy := by
    rw [hphase.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have hsign : SixNodeFixedSheetCubicSigns lam phase.cubic := by
    apply phase.cubicSigns_of_positive_fixedSheet hord
      (by simpa [hphase.weight_eq] using hw) hH
      (by simpa [hphase.energy_eq] using
        sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw)
    simpa [hphase.cubic_eq] using hfixed
  obtain ⟨rho', hrho', sigma', hsigma', hphaseK⟩ :=
    phase.exists_secondKind_rootRectangle hord
      (by simpa [hphase.weight_eq] using hw) hH hsign
  have hexplicitK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho') *
        (Polynomial.X - Polynomial.C sigma') := by
    rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hord.injective hphase]
    exact hphaseK
  have hrhosigma' : rho' < sigma' :=
    hrho'.2.trans (hord.2.2.1.trans hsigma'.1)
  let k : Fin 2 → ℝ := fun i ↦
    (sixNodeExplicitRecoveredQuadratic lam w).coeff (i : ℕ)
  have hlower : sixNodeLowerRootOfCoefficients k = rho := by
    apply sixNodeLowerRootOfCoefficients_eq (rho := rho) (sigma := sigma)
    · dsimp [k]
      rw [hK]
      simp
    · dsimp [k]
      rw [hK]
      simp
    · exact hrs
  have hlower' : sixNodeLowerRootOfCoefficients k = rho' := by
    apply sixNodeLowerRootOfCoefficients_eq (rho := rho') (sigma := sigma')
    · dsimp [k]
      rw [hexplicitK]
      simp
    · dsimp [k]
      rw [hexplicitK]
      simp
    · exact hrhosigma'
  have hupper : sixNodeUpperRootOfCoefficients k = sigma := by
    apply sixNodeUpperRootOfCoefficients_eq (rho := rho) (sigma := sigma)
    · dsimp [k]
      rw [hK]
      simp
    · dsimp [k]
      rw [hK]
      simp
    · exact hrs
  have hupper' : sixNodeUpperRootOfCoefficients k = sigma' := by
    apply sixNodeUpperRootOfCoefficients_eq (rho := rho') (sigma := sigma')
    · dsimp [k]
      rw [hexplicitK]
      simp
    · dsimp [k]
      rw [hexplicitK]
      simp
    · exact hrhosigma'
  have hrhoEq : rho = rho' := hlower.symm.trans hlower'
  have hsigmaEq : sigma = sigma' := hupper.symm.trans hupper'
  exact ⟨hrhoEq.symm ▸ hrho', hsigmaEq.symm ▸ hsigma'⟩

/-! ## Paired continuation to the two-face corner -/

/-- The two punctured primary-jet identities extend simultaneously to the
corner and identify the actual principal coefficients stored in the
collision data.  This lemma is independent of the particular
endpoint units: all geometric choices remain paired until the caller has
constructed the two continuous recovery units. -/
theorem
    SixNodeSignedEndpointMovingNormalOuterCollisionData.principal_products_of_punctured
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (data : SixNodeSignedEndpointMovingNormalOuterCollisionData
      deltaRho deltaSigma target₀)
    {lowerUnit upperUnit lowerRegularized upperRegularized :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    (hamplitude₀ : target₀.1 = 0)
    (hnormal₀ : target₀.2.2 = 0)
    (hlowerUnit : ContinuousAt lowerUnit target₀)
    (hupperUnit : ContinuousAt upperUnit target₀)
    (hlowerRegularized : ContinuousAt lowerRegularized target₀)
    (hupperRegularized : ContinuousAt upperRegularized target₀)
    (heq : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      t.1.1 ≠ 0 → t.1.2 ≠ 0 →
        lowerUnit t *
            (fderiv ℝ data.qRho t)
              (((0, 0), (0, ![1, 0])) :
                SixNodeSignedEndpointParameterizedTarget) =
          lowerRegularized t ∧
        upperUnit t *
            (fderiv ℝ data.qSigma t)
              (((0, 0), (0, ![0, 1])) :
                SixNodeSignedEndpointParameterizedTarget) =
          upperRegularized t) :
    lowerUnit target₀ * data.collisionJets.lower.principal =
        lowerRegularized target₀ ∧
      upperUnit target₀ * data.collisionJets.upper.principal =
        upperRegularized target₀ := by
  let dRho : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![1, 0]))
  let dSigma : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![0, 1]))
  have hqRhoJet : ContinuousAt
      (fun t ↦ (fderiv ℝ data.qRho t) dRho) target₀ :=
    (data.qRho_contDiffAt_four.continuousAt_fderiv
      (by norm_num)).clm_apply continuousAt_const
  have hqSigmaJet : ContinuousAt
      (fun t ↦ (fderiv ℝ data.qSigma t) dSigma) target₀ :=
    (data.qSigma_contDiffAt_four.continuousAt_fderiv
      (by norm_num)).clm_apply continuousAt_const
  have hlowerEq :=
    eq_at_zeroAmplitude_zeroNormal_of_eventually_eq_punctured
      hamplitude₀ hnormal₀ (hlowerUnit.mul hqRhoJet)
        hlowerRegularized (heq.mono fun t ht hn hx hy ↦ (ht hn hx hy).1)
  have hupperEq :=
    eq_at_zeroAmplitude_zeroNormal_of_eventually_eq_punctured
      hamplitude₀ hnormal₀ (hupperUnit.mul hqSigmaJet)
        hupperRegularized (heq.mono fun t ht hn hx hy ↦ (ht hn hx hy).2)
  rw [data.lowerPrincipal_eq_fderiv, data.upperPrincipal_eq_fderiv]
  simpa only [dRho, dSigma] using ⟨hlowerEq, hupperEq⟩

/-! ## Signs of the collision principals -/

/-- The paired collision data can be chosen with the lower
principal negative and the reflected upper principal positive. The proof
uses the same collision object, reconstructed state, positive sheet, and
punctured continuation for both sides; it branches only to select the
appropriate endpoint recovery formula. -/
theorem
    exists_sixNodeSignedEndpointMovingNormalOuterCollisionData_principal_signs
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    ∃ data : SixNodeSignedEndpointMovingNormalOuterCollisionData
        deltaRho deltaSigma target₀,
      data.collisionJets.lower.principal < 0 ∧
        0 < data.collisionJets.upper.principal := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let source := fun t ↦ inv (movingInv t)
  let chart := fun t ↦ ((source t).2, (source t).1)
  let W := fun t ↦ sixNodeSignedEndpointTargetWeight
    base gamma beta pivot inv (movingInv t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  let lowerUnit := fun t ↦ sixNodeExplicitLowerEndpointRecoveryUnit
    gamma lam (W t) (lower t) (upper t)
  let upperUnit := fun t ↦ sixNodeExplicitUpperEndpointRecoveryUnit
    beta lam (W t) (lower t) (upper t)
  let lowerRegularized := fun t ↦
    sixNodeLowerRootRegularizedPrincipalCoefficient
      lam (W t) (lower t) (upper t)
  let upperRegularized := fun t ↦
    sixNodeUpperRootRegularizedPrincipalCoefficient
      lam (W t) (lower t) (upper t)
  let dRho : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![1, 0]))
  let dSigma : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![0, 1]))
  obtain ⟨data, hprimary⟩ :=
    exists_sixNodeSignedEndpointMovingNormalOuterCollisionData_primary_fderiv_exact_of_positive
      (pivot := pivot) hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  obtain ⟨hWSmooth, hlowerSmooth, hupperSmooth, hW₀, hlower₀, hupper₀⟩ :=
    sixNodeSignedEndpointMovingNormal_state_smooth_base
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  change ContDiffAt ℝ ⊤ W target₀ at hWSmooth
  change ContDiffAt ℝ ⊤ lower target₀ at hlowerSmooth
  change ContDiffAt ℝ ⊤ upper target₀ at hupperSmooth
  change W target₀ = base at hW₀
  change lower target₀ = lam gamma at hlower₀
  change upper target₀ = lam beta at hupper₀
  have hamplitude₀ : target₀.1 = 0 := by rfl
  have hnormal₀ : target₀.2.2 = 0 :=
    sixNodeSignedEndpointJointCoordinateMap_zero_normal
      hlam hdet henergy hdetNext henergyNext hfixed
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hstateSmooth : ContDiffAt ℝ ⊤
      (fun t ↦ (W t, (lower t, upper t))) target₀ :=
    hWSmooth.prodMk (hlowerSmooth.prodMk hupperSmooth)
  have hstate₀ : (W target₀, (lower target₀, upper target₀)) =
      (base, (lam gamma, lam beta)) := by
    rw [hW₀, hlower₀, hupper₀]
  have hlowerUnitSmooth : ContDiffAt ℝ ⊤ lowerUnit target₀ := by
    have houter := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord hgamma hdet hP (sigma := lam beta)
    rw [← hstate₀] at houter
    have hc := houter.comp target₀ hstateSmooth
    change ContDiffAt ℝ ⊤ lowerUnit target₀ at hc
    exact hc
  have hupperUnitSmooth : ContDiffAt ℝ ⊤ upperUnit target₀ := by
    have houter := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord hbeta hdet hP (rho := lam gamma)
    rw [← hstate₀] at houter
    have hc := houter.comp target₀ hstateSmooth
    change ContDiffAt ℝ ⊤ upperUnit target₀ at hc
    exact hc
  have hlowerRegularizedSmooth : ContDiffAt ℝ ⊤ lowerRegularized target₀ := by
    have houter := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at houter
    have hc := houter.comp target₀ hstateSmooth
    change ContDiffAt ℝ ⊤ lowerRegularized target₀ at hc
    exact hc
  have hupperRegularizedSmooth : ContDiffAt ℝ ⊤ upperRegularized target₀ := by
    have houter := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at houter
    have hc := houter.comp target₀ hstateSmooth
    change ContDiffAt ℝ ⊤ upperRegularized target₀ at hc
    exact hc
  have hretainedPositive : ∀ᶠ t in nhds target₀,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W t i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hig : i = gamma
    · filter_upwards [] with t
      intro hne
      exact (hne hig).elim
    by_cases hib : i = beta
    · filter_upwards [] with t
      intro _ hne
      exact (hne hib).elim
    have hi : Tendsto (fun t ↦ W t i) (nhds target₀)
        (nhds (base i)) := by
      have ht := (continuousAt_apply i (W target₀)).tendsto.comp
        hWSmooth.continuousAt.tendsto
      simpa only [Function.comp_def, hW₀] using ht
    have hpos := hi.eventually
      (eventually_gt_nhds (hbaseRetained i hig hib))
    filter_upwards [hpos] with t ht
    intro _ _
    exact ht
  have hmoving₀ : movingInv target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingSmooth : ContDiffAt ℝ ⊤ movingInv target₀ :=
    contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingT : Tendsto movingInv (nhds target₀) (nhds target₀) := by
    simpa only [hmoving₀] using hmovingSmooth.continuousAt.tendsto
  have hmovingAmp :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvAmpRaw :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinvAmp := hmovingT.eventually hinvAmpRaw
  have hsourceAmp : ∀ᶠ t in nhds target₀, (source t).1 = t.1 := by
    filter_upwards [hmovingAmp, hinvAmp] with t hm hi
    rw [show (source t).1 = (movingInv t).1 by exact hi, hm]
  have hfactor :=
    eventually_sixNodeSignedEndpointMovingNormal_positiveSheet_factorData
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hpairs : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      t.1.1 ≠ 0 → t.1.2 ≠ 0 →
        lowerUnit t * (fderiv ℝ data.qRho t) dRho =
            lowerRegularized t ∧
          upperUnit t * (fderiv ℝ data.qSigma t) dSigma =
            upperRegularized t := by
    filter_upwards [hprimary, hfactor, hretainedPositive, hsourceAmp] with
      t hjet hgeom hretained hamp
    intro hnormal hx hy
    have hWgamma : W t gamma = t.1.1 ^ 2 := by
      change sixNodeSignedEndpointWeight base gamma beta pivot
        (chart t) gamma = t.1.1 ^ 2
      rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp]
      change (source t).1.1 ^ 2 = t.1.1 ^ 2
      rw [hamp]
    have hWbeta : W t beta = t.1.2 ^ 2 := by
      change sixNodeSignedEndpointWeight base gamma beta pivot
        (chart t) beta = t.1.2 ^ 2
      rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp]
      change (source t).1.2 ^ 2 = t.1.2 ^ 2
      rw [hamp]
    have hwpos : ∀ i, 0 < W t i := by
      intro i
      by_cases hig : i = gamma
      · subst i
        rw [hWgamma]
        exact sq_pos_of_ne_zero hx
      by_cases hib : i = beta
      · subst i
        rw [hWbeta]
        exact sq_pos_of_ne_zero hy
      exact hretained i hig hib
    obtain ⟨hregular, hrs, hfixedW, hK⟩ := hgeom hnormal hwpos
    have hroots := sixNode_positiveFixedSheet_namedRoots_mem_Ioo
      hord hwpos hfixedW hrs hK
    have hcubicRaw :=
      sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
        hlam hwpos hfixedW
    have hcubic : ∀ i,
        (sixNodeCanonicalCubic lam (W t)).eval (lam i) ≠ 0 := by
      intro i
      simpa [sixNodeCanonicalCubic_eval] using hcubicRaw i
    have hlowerRecovery : t.1.1 ^ 2 =
        sixNodeLowerRootGapWeight lam (lower t) * lowerUnit t := by
      rw [← hWgamma]
      simpa only [lowerUnit] using
        weight_gamma_eq_lowerGap_mul_explicitEndpointRecoveryUnit
          hgamma hlam hregular.1 hregular.2.1 hK hcubic hroots.1
    have hupperRecovery : t.1.2 ^ 2 =
        sixNodeUpperRootGapWeight lam (upper t) * upperUnit t := by
      rw [← hWbeta]
      simpa only [upperUnit] using
        weight_beta_eq_upperGap_mul_explicitEndpointRecoveryUnit
          hbeta hlam hregular.1 hregular.2.1 hK hcubic hroots.2
    obtain ⟨hjetRho, hjetSigma⟩ := hjet hnormal hwpos hx hy
    constructor
    · simpa only [lowerRegularized] using
        lowerRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
          hregular.2.1 (ne_of_lt hrs) hx hlowerRecovery hjetRho
    · simpa only [upperRegularized] using
        upperRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
          hregular.2.1 (ne_of_lt hrs) hy hupperRecovery hjetSigma
  have hprincipalProducts := data.principal_products_of_punctured
    hamplitude₀ hnormal₀ hlowerUnitSmooth.continuousAt
      hupperUnitSmooth.continuousAt hlowerRegularizedSmooth.continuousAt
      hupperRegularizedSmooth.continuousAt
      (hpairs.mono fun t ht hn hx hy ↦ by
        simpa only [dRho, dSigma] using ht hn hx hy)
  have hprincipalProductsBase :
      sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
          (lam gamma) (lam beta) *
            data.collisionJets.lower.principal =
        sixNodeLowerRootRegularizedPrincipalCoefficient lam base
          (lam gamma) (lam beta) ∧
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
          (lam gamma) (lam beta) *
            data.collisionJets.upper.principal =
        sixNodeUpperRootRegularizedPrincipalCoefficient lam base
          (lam gamma) (lam beta) := by
    change lowerUnit target₀ * data.collisionJets.lower.principal =
        lowerRegularized target₀ ∧
      upperUnit target₀ * data.collisionJets.upper.principal =
        upperRegularized target₀ at hprincipalProducts
    change sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (W target₀)
          (lower target₀) (upper target₀) *
            data.collisionJets.lower.principal =
        sixNodeLowerRootRegularizedPrincipalCoefficient lam (W target₀)
          (lower target₀) (upper target₀) ∧
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam (W target₀)
          (lower target₀) (upper target₀) *
            data.collisionJets.upper.principal =
        sixNodeUpperRootRegularizedPrincipalCoefficient lam (W target₀)
          (lower target₀) (upper target₀) at hprincipalProducts
    rwa [hW₀, hlower₀, hupper₀] at hprincipalProducts
  have hrhoBase : lam gamma ∈ Icc (lam 1) (lam 2) := by
    rcases hgamma with rfl | rfl
    · exact ⟨le_rfl, hord.2.1.le⟩
    · exact ⟨hord.2.1.le, le_rfl⟩
  have hsigmaBase : lam beta ∈ Icc (lam 3) (lam 4) := by
    rcases hbeta with rfl | rfl
    · exact ⟨le_rfl, hord.2.2.2.1.le⟩
    · exact ⟨hord.2.2.2.1.le, le_rfl⟩
  have hlowerRegularizedNeg :=
    sixNodeLowerRootRegularizedPrincipalCoefficient_neg
      hord hH hrhoBase hsigmaBase
  have hupperRegularizedPos :=
    sixNodeUpperRootRegularizedPrincipalCoefficient_pos
      hord hH hrhoBase hsigmaBase
  have hlowerUnitPos :=
    sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
  have hupperUnitPos :=
    sixNodeExplicitUpperEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
  refine ⟨data, ?_, ?_⟩
  · apply neg_of_mul_neg_right
      (hprincipalProductsBase.1.symm ▸ hlowerRegularizedNeg)
    exact hlowerUnitPos.le
  · apply pos_of_mul_pos_right
      (hprincipalProductsBase.2.symm ▸ hupperRegularizedPos)
    exact hupperUnitPos.le

/-- Consumer form: the actual moving-normal local colon division exists
with its two principal coefficients carrying the required opposite signs. -/
theorem
    exists_sixNodeSignedEndpointMovingNormalLocalColonDivision_actual_principal_signs
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    ∃ lowerPrincipal upperPrincipal : ℝ,
      lowerPrincipal < 0 ∧ 0 < upperPrincipal ∧
        Nonempty (SixNodeSignedEndpointMovingNormalLocalColonDivision
          deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal) := by
  dsimp only
  obtain ⟨data, hlower, hupper⟩ :=
    exists_sixNodeSignedEndpointMovingNormalOuterCollisionData_principal_signs
      hord hgamma hbeta hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  refine ⟨data.collisionJets.lower.principal,
    data.collisionJets.upper.principal, hlower, hupper, ?_⟩
  exact data.localColonDivision (by rfl)
    (sixNodeSignedEndpointJointCoordinateMap_zero_normal
      hlam hdet henergy hdetNext henergyNext hfixed)

end

end ProofProject
