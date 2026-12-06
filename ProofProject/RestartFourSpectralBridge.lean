module

public import ProofProject.RestartFourSpectralArithmetic

@[expose] public section


/-!
# Exact bridge from the restart-four branch to reduced spectral arithmetic
-/

namespace ProofProject

noncomputable section

open Set Polynomial

private lemma restartFourBranchDelta_eval_eq_scalar
    (hb : RestartFourCriticalAlphaBounds) (q z : ℝ) :
    (restartFourDelta (restartFourBranchBaseData hb) q).eval z =
      restartFourDeltaScalar q z := by
  simp [restartFourDelta, restartFourDeltaScalar, restartFourCoreRoot,
    restartFourBranchBaseData, restartFourDataOf, eval_prod]

private lemma restartFourBranchExternalRoot_eq_scalar
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) (g : Fin 2) :
    restartFourExternalRoot (restartFourBranchBaseData hb) q g =
      restartFourExternalScalar q g := by
  rfl

theorem restartFourBranchNormal_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourNormalCoeff (restartFourBranchBaseData hb) q
        (restartFourCriticalAlpha hb q) g =
      restartFourDirectNormalPlusArithmetic q
        (restartFourCriticalAlpha hb q) (restartFourExternalScalar q g) := by
  unfold restartFourBranchBaseData
  rw [← restartFourDirectNormal_eq_data
    (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
    0 0 q (restartFourCriticalAlpha hb q) g]
  exact restartFourDirectNormal_eq_plusArithmetic hq
    (restartFourCriticalAlpha_spec hb hq).1 g

theorem restartFourBranchTangentRate_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    restartFourTangentRate (restartFourBranchBaseData hb) q
        (restartFourCriticalAlpha hb q) h g =
      restartFourTangentRatePlusArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q h)) := by
  unfold restartFourBranchBaseData
  rw [← restartFourDirectTangentRate_eq
    (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
    0 0 q (restartFourCriticalAlpha hb q) h g]
  exact restartFourDirectTangentRate_eq_plusArithmetic hq
    (restartFourCriticalAlpha_spec hb hq).1 h g

theorem restartFourBranchAmplitude_zero_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAmplitudeBranch hb q 0 =
      restartFourAmplitudeZeroReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
  simp [restartFourCriticalDirection]
  rw [restartFourDirectNormal_eq_plusArithmetic hq
      (restartFourCriticalAlpha_spec hb hq).1 (g := (1 : Fin 2)),
    restartFourCriticalDirectionalRate_eq_plusArithmetic hq
      (restartFourCriticalAlpha_spec hb hq).1]
  rfl

theorem restartFourBranchAmplitude_one_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAmplitudeBranch hb q 1 =
      restartFourAmplitudeOneReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
  simp [restartFourCriticalDirection]
  rw [restartFourDirectNormal_eq_plusArithmetic hq
      (restartFourCriticalAlpha_spec hb hq).1 (g := (0 : Fin 2)),
    restartFourCriticalDirectionalRate_eq_plusArithmetic hq
      (restartFourCriticalAlpha_spec hb hq).1]
  unfold restartFourAmplitudeOneReducedArithmetic
  ring

theorem restartFourBranchKappa_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourKappa (restartFourBranchBaseData hb) q
        (restartFourCriticalAlpha hb q) =
      restartFourKappaReducedArithmetic q (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) := by
  unfold restartFourKappa
  rw [restartFourBranchDelta_eval_eq_scalar]
  rw [restartFourDeltaScalar_alpha_eq_quotientArithmetic hq
    (restartFourCriticalAlpha_spec hb hq).1]
  rfl

theorem restartFourBranchEll_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourEll (restartFourBranchBaseData hb) q
        (restartFourCriticalAlpha hb q) g =
      restartFourEllReducedArithmetic q (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) := by
  unfold restartFourEll
  rw [restartFourBranchExternalRoot_eq_scalar]
  dsimp only
  rw [restartFourBranchDelta_eval_eq_scalar,
    restartFourBranchDelta_eval_eq_scalar]
  rw [restartFourDeltaScalar_external_eq_plusArithmetic hq,
    restartFourDeltaScalar_alpha_eq_quotientArithmetic hq
      (restartFourCriticalAlpha_spec hb hq).1]
  rfl

theorem restartFourBranchPLinear_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourPLinear (restartFourBranchBaseData hb) q =
      restartFourPLinearReducedArithmetic q (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  have ha := restartFourCriticalAlpha_mem_interior hb hq
  have hnfun (g : Fin 2) :
      (fun t ↦ restartFourNormalCoeff (restartFourBranchBaseData hb) q t g) =
        fun t ↦ restartFourDirectNormal q t g := by
    funext t
    unfold restartFourBranchBaseData
    exact (restartFourDirectNormal_eq_data
      (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
      0 0 q t g).symm
  unfold restartFourPLinear
  rw [Fin.sum_univ_two]
  rw [hnfun 0, hnfun 1]
  simp only [restartFourBranchBaseData, restartFourDataOf]
  rw [restartFourBranchAmplitude_zero_eq_reduced hb hq,
    restartFourBranchAmplitude_one_eq_reduced hb hq,
    restartFourDirectNormal_alphaDeriv_eq_plusArithmetic hq ha,
    restartFourDirectNormal_alphaDeriv_eq_plusArithmetic hq ha]
  rfl

theorem restartFourBranchGLinear_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h : Fin 2) :
    restartFourGLinear (restartFourBranchBaseData hb) q h =
      restartFourGLinearReducedArithmetic q (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) h := by
  have ha := restartFourCriticalAlpha_mem_interior hb hq
  have htfun (g : Fin 2) :
      (fun t ↦ restartFourTangentRate
        (restartFourBranchBaseData hb) q t h g) =
        fun t ↦ restartFourDirectTangentRate q t h g := by
    funext t
    unfold restartFourBranchBaseData
    exact (restartFourDirectTangentRate_eq
      (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
      0 0 q t h g).symm
  unfold restartFourGLinear
  rw [Fin.sum_univ_two]
  rw [htfun 0, htfun 1]
  simp only [restartFourBranchBaseData, restartFourDataOf]
  rw [restartFourBranchAmplitude_zero_eq_reduced hb hq,
    restartFourBranchAmplitude_one_eq_reduced hb hq,
    restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq ha,
    restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq ha]
  fin_cases h <;> rfl

theorem restartFourBranchThetaTrace_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourThetaTrace (restartFourBranchBaseData hb) q =
      restartFourTraceReducedArithmetic q (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  unfold restartFourThetaTrace
  change restartFourKappa (restartFourBranchBaseData hb) q
          (restartFourCriticalAlpha hb q) *
        restartFourPLinear (restartFourBranchBaseData hb) q +
      (restartFourCriticalAmplitudeBranch hb q 0 *
          restartFourNormalCoeff (restartFourBranchBaseData hb) q
            (restartFourCriticalAlpha hb q) 0) *
        (restartFourEll (restartFourBranchBaseData hb) q
            (restartFourCriticalAlpha hb q) 0 -
          restartFourEll (restartFourBranchBaseData hb) q
            (restartFourCriticalAlpha hb q) 1) +
      (2 - (restartFourCriticalAmplitudeBranch hb q 1 *
          restartFourTangentRate (restartFourBranchBaseData hb) q
            (restartFourCriticalAlpha hb q) 0 1 +
        restartFourCriticalAmplitudeBranch hb q 0 *
          restartFourTangentRate (restartFourBranchBaseData hb) q
            (restartFourCriticalAlpha hb q) 1 0)) = _
  unfold restartFourTraceReducedArithmetic
  rw [restartFourBranchKappa_eq_reduced hb hq,
    restartFourBranchPLinear_eq_reduced hb hq,
    restartFourBranchAmplitude_zero_eq_reduced hb hq,
    restartFourBranchAmplitude_one_eq_reduced hb hq,
    restartFourBranchNormal_eq_reduced hb hq,
    restartFourBranchEll_eq_reduced hb hq,
    restartFourBranchEll_eq_reduced hb hq,
    restartFourBranchTangentRate_eq_reduced hb hq,
    restartFourBranchTangentRate_eq_reduced hb hq]
  rfl

theorem restartFourBranchThetaConstant_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourThetaConstant (restartFourBranchBaseData hb) q =
      restartFourConstantReducedArithmetic q (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  unfold restartFourThetaConstant
  change restartFourKappa (restartFourBranchBaseData hb) q
      (restartFourCriticalAlpha hb q) *
    ((2 - (restartFourCriticalAmplitudeBranch hb q 1 *
          restartFourTangentRate (restartFourBranchBaseData hb) q
            (restartFourCriticalAlpha hb q) 0 1 +
        restartFourCriticalAmplitudeBranch hb q 0 *
          restartFourTangentRate (restartFourBranchBaseData hb) q
            (restartFourCriticalAlpha hb q) 1 0)) *
      restartFourPLinear (restartFourBranchBaseData hb) q -
    (restartFourCriticalAmplitudeBranch hb q 0 *
        restartFourNormalCoeff (restartFourBranchBaseData hb) q
          (restartFourCriticalAlpha hb q) 0) *
      (restartFourGLinear (restartFourBranchBaseData hb) q 0 -
        restartFourGLinear (restartFourBranchBaseData hb) q 1)) = _
  unfold restartFourConstantReducedArithmetic
  rw [restartFourBranchKappa_eq_reduced hb hq,
    restartFourBranchPLinear_eq_reduced hb hq,
    restartFourBranchAmplitude_zero_eq_reduced hb hq,
    restartFourBranchAmplitude_one_eq_reduced hb hq,
    restartFourBranchNormal_eq_reduced hb hq,
    restartFourBranchGLinear_eq_reduced hb hq,
    restartFourBranchGLinear_eq_reduced hb hq,
    restartFourBranchTangentRate_eq_reduced hb hq,
    restartFourBranchTangentRate_eq_reduced hb hq]
  rfl

theorem restartFourBranchThetaDiscriminant_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourThetaDiscriminant (restartFourBranchBaseData hb) q =
      restartFourDiscriminantReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  unfold restartFourThetaDiscriminant restartFourDiscriminantReducedArithmetic
  rw [restartFourBranchThetaTrace_eq_reduced hb hq,
    restartFourBranchThetaConstant_eq_reduced hb hq]

theorem restartFourBranchHopfFunctional_eq_reduced
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourHopfFunctional (restartFourBranchBaseData hb) q =
      restartFourHopfReducedArithmetic q (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  unfold restartFourHopfFunctional restartFourHopfReducedArithmetic
  rw [restartFourBranchThetaTrace_eq_reduced hb hq,
    restartFourBranchThetaDiscriminant_eq_reduced hb hq]

end

end ProofProject
