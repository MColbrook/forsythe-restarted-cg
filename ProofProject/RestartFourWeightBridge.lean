module

public import ProofProject.RestartFourCriticalNumericalPackage

@[expose] public section


/-!
# Exact reduction of the restart-four phase weights

The inverse coordinate for a minus root removes `q` from the derivative of
`Fminus`.  Together with `Fminus = H * Delta` and `P(x) Q_q(x) = C`, this
reduces either phase weight to a rational expression in alpha, the two
removed roots, and the single core root.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

def restartFourQbarArithmetic (x : ℝ) : ℝ :=
  (x - (-23304189906225 / 10000000000000 : ℝ)) *
    (x - (6733921795528344 / 10000000000000000 : ℝ)) *
    (x - (4323444838404325 / 1000000000000000 : ℝ))

def restartFourFminusPrimeDenominatorArithmetic (x : ℝ) : ℝ :=
  restartFourRArithmetic x ^ 2 +
    restartFourC * restartFourRDerivativeArithmetic x

def restartFourWeightPReducedArithmetic
    (a h0 h1 x : ℝ) : ℝ :=
  (x - a) * restartFourC * restartFourQbarArithmetic x *
      ((x - h0) * (x - h1)) /
    restartFourFminusPrimeDenominatorArithmetic x

def restartFourWeightQReducedArithmetic
    (a h0 h1 x : ℝ) : ℝ :=
  (x - a) * restartFourPArithmeticValue x *
      restartFourRArithmetic x * ((x - h0) * (x - h1)) /
    restartFourFminusPrimeDenominatorArithmetic x

theorem restartFourCoreRoot_mem
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 6) :
    restartFourMinusRootBranch q (restartFourCoreIndex i) ∈
      Icc (restartFourMinusRootLower (restartFourCoreIndex i))
        (restartFourMinusRootUpper (restartFourCoreIndex i)) := by
  have h := (restartFourMinusRootBranch_spec hq
    (restartFourCoreIndex i)).1
  exact ⟨h.1.le, h.2.le⟩

lemma restartFourQbar_eval_eq_arithmetic (x : ℝ) :
    restartFourQbar.eval x = restartFourQbarArithmetic x := by
  simp [restartFourQbar, restartFourQbarArithmetic,
    restartFourQFixedRoot, Fin.prod_univ_succ]
  ring

lemma restartFourFminus_derivative_mul_R_eq_denominator
    {q x : ℝ} (hroot : restartFourMinusParameterMap x = q)
    (hR : restartFourR.eval x ≠ 0) :
    (restartFourFminus q).derivative.eval x * restartFourR.eval x =
      restartFourFminusPrimeDenominatorArithmetic x := by
  have hpoly := (restartFourFminus q).hasDerivAt x
  have hRderiv := restartFourR.hasDerivAt x
  have hsub : HasDerivAt (fun t : ℝ ↦ t - q) 1 x :=
    (hasDerivAt_id x).sub_const q
  have hrhs := (hRderiv.mul hsub).sub_const restartFourC
  have heq : (fun t : ℝ ↦ (restartFourFminus q).eval t) =
      fun t ↦ restartFourR.eval t * (t - q) - restartFourC := by
    funext t
    simp only [restartFourFminus, restartFourQ_eq, restartFourR,
      eval_sub, eval_mul, eval_C, eval_X]
    ring
  have hderiv : (restartFourFminus q).derivative.eval x =
      restartFourR.derivative.eval x * (x - q) + restartFourR.eval x := by
    have hrhs' : HasDerivAt
        (fun t : ℝ ↦ restartFourR.eval t * (t - q) - restartFourC)
        (restartFourR.derivative.eval x * (x - q) +
          restartFourR.eval x) x := by
      exact hrhs.congr_deriv (by ring)
    rw [heq] at hpoly
    exact hpoly.unique hrhs'
  have hxq : x - q = restartFourC / restartFourR.eval x := by
    rw [← hroot]
    unfold restartFourMinusParameterMap
    ring
  rw [hderiv, hxq, restartFourFminusPrimeDenominatorArithmetic,
    ← restartFourR_eval_eq_arithmetic,
    ← restartFourR_derivative_eval_eq_arithmetic]
  field_simp [hR]
  ring

private lemma restartFourDelta_eval_core_eq_zero
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (i : Fin 6) :
    (restartFourDelta (restartFourBranchBaseData hb) q).eval
        (restartFourMinusRootBranch q (restartFourCoreIndex i)) = 0 := by
  fin_cases i <;>
    simp [restartFourDelta, restartFourBranchBaseData, restartFourDataOf,
      restartFourCoreRoot, restartFourCoreIndex, Fin.prod_univ_succ]

lemma restartFourDelta_derivative_core_mul_H_eq_fminus_derivative
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 6) :
    (restartFourDelta (restartFourBranchBaseData hb) q).derivative.eval
          (restartFourMinusRootBranch q (restartFourCoreIndex i)) *
        ((restartFourMinusRootBranch q (restartFourCoreIndex i) -
            restartFourMinusRootBranch q 2) *
          (restartFourMinusRootBranch q (restartFourCoreIndex i) -
            restartFourMinusRootBranch q 5)) =
      (restartFourFminus q).derivative.eval
        (restartFourMinusRootBranch q (restartFourCoreIndex i)) := by
  let d := restartFourBranchBaseData hb
  let x := restartFourMinusRootBranch q (restartFourCoreIndex i)
  have hfac := restartFourDataOf_Fminus_eq_H_mul_Delta
    (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
    restartFourDirectTangentVector 0 0 hq
  have hd := congrArg Polynomial.derivative hfac
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hd
  have hzero : (restartFourDelta d q).eval x = 0 :=
    restartFourDelta_eval_core_eq_zero hb i
  have hH : (restartFourH d q).eval x =
      (x - restartFourMinusRootBranch q 2) *
        (x - restartFourMinusRootBranch q 5) := by
    simp [restartFourH, d, restartFourBranchBaseData, restartFourDataOf,
      restartFourRemovedRoot, restartFourRemovedIndex, Fin.prod_univ_succ]
  change (restartFourDelta
    (restartFourDataOf (restartFourCriticalAlpha hb)
      (restartFourCriticalAmplitudeBranch hb)
      restartFourDirectTangentVector 0 0) q).eval x = 0 at hzero
  change (restartFourH
    (restartFourDataOf (restartFourCriticalAlpha hb)
      (restartFourCriticalAmplitudeBranch hb)
      restartFourDirectTangentVector 0 0) q).eval x =
        (x - restartFourMinusRootBranch q 2) *
          (x - restartFourMinusRootBranch q 5) at hH
  simp only [derivative_mul, eval_add, eval_mul] at heval
  rw [hzero, mul_zero, zero_add, hH] at heval
  dsimp [x] at heval ⊢
  have heval' :
      (restartFourFminus q).derivative.eval
          (restartFourMinusRootBranch q (restartFourCoreIndex i)) =
        (restartFourMinusRootBranch q (restartFourCoreIndex i) -
            restartFourMinusRootBranch q 2) *
          (restartFourMinusRootBranch q (restartFourCoreIndex i) -
            restartFourMinusRootBranch q 5) *
          (restartFourDelta (restartFourBranchBaseData hb) q).derivative.eval
            (restartFourMinusRootBranch q (restartFourCoreIndex i)) := by
    simpa [restartFourBranchBaseData] using heval
  rw [heval']
  ring

theorem restartFourWeightP_eq_reducedArithmetic
    (hb : RestartFourCriticalAlphaBounds)
    {q a : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 6)
    (hden : restartFourFminusPrimeDenominatorArithmetic
      (restartFourMinusRootBranch q (restartFourCoreIndex i)) ≠ 0) :
    restartFourWeightP (restartFourBranchBaseData hb) q a i =
      restartFourWeightPReducedArithmetic a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourMinusRootBranch q (restartFourCoreIndex i)) := by
  let x := restartFourMinusRootBranch q (restartFourCoreIndex i)
  let H := (x - restartFourMinusRootBranch q 2) *
    (x - restartFourMinusRootBranch q 5)
  let Dp := (restartFourDelta (restartFourBranchBaseData hb) q).derivative.eval x
  have hR := restartFourR_eval_minusRootBranch_ne_zero hq
    (restartFourCoreIndex i)
  have hFP := restartFourFminus_derivative_mul_R_eq_denominator
    (restartFourMinusRootBranch_spec hq (restartFourCoreIndex i)).2 hR
  have hDH := restartFourDelta_derivative_core_mul_H_eq_fminus_derivative
    hb hq i
  have hdeneq : restartFourFminusPrimeDenominatorArithmetic x =
      Dp * H * restartFourR.eval x := by
    dsimp [x, Dp, H]
    rw [← hFP, ← hDH]
  have hprodNon : Dp * H * restartFourR.eval x ≠ 0 := by
    rw [← hdeneq]
    exact hden
  have hDp : Dp ≠ 0 := by
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprodNon).1).1
  have hH : H ≠ 0 := by
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprodNon).1).2
  have hcore := restartFourDataOf_coreProduct
    (alpha := restartFourCriticalAlpha hb)
    (amplitude := restartFourCriticalAmplitudeBranch hb)
    (tangent := restartFourDirectTangentVector)
    (qStar := 0) (omegaStar := 0) hq i
  change restartFourP.eval x * (restartFourQ q).eval x = restartFourC at hcore
  have hP : restartFourP.eval x ≠ 0 := by
    intro hp
    rw [hp, zero_mul] at hcore
    norm_num [restartFourC] at hcore
  have hRprod : restartFourR.eval x =
      restartFourP.eval x * restartFourQbar.eval x := by
    simp [restartFourR]
  have hQbar : restartFourQbar.eval x ≠ 0 := by
    intro hz
    rw [hRprod, hz, mul_zero] at hR
    exact hR rfl
  change (x - a) * (restartFourQ q).eval x / Dp =
    (x - a) * restartFourC * restartFourQbarArithmetic x * H /
      restartFourFminusPrimeDenominatorArithmetic x
  rw [← restartFourQbar_eval_eq_arithmetic,
    hdeneq, hRprod, ← hcore]
  field_simp [hDp, hH, hP, hQbar]

theorem restartFourWeightQ_eq_reducedArithmetic
    (hb : RestartFourCriticalAlphaBounds)
    {q a : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 6)
    (hden : restartFourFminusPrimeDenominatorArithmetic
      (restartFourMinusRootBranch q (restartFourCoreIndex i)) ≠ 0) :
    restartFourWeightQ (restartFourBranchBaseData hb) q a i =
      restartFourWeightQReducedArithmetic a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourMinusRootBranch q (restartFourCoreIndex i)) := by
  let x := restartFourMinusRootBranch q (restartFourCoreIndex i)
  let H := (x - restartFourMinusRootBranch q 2) *
    (x - restartFourMinusRootBranch q 5)
  let Dp := (restartFourDelta (restartFourBranchBaseData hb) q).derivative.eval x
  have hR := restartFourR_eval_minusRootBranch_ne_zero hq
    (restartFourCoreIndex i)
  change restartFourR.eval x ≠ 0 at hR
  have hFP := restartFourFminus_derivative_mul_R_eq_denominator
    (restartFourMinusRootBranch_spec hq (restartFourCoreIndex i)).2 hR
  have hDH := restartFourDelta_derivative_core_mul_H_eq_fminus_derivative
    hb hq i
  have hdeneq : restartFourFminusPrimeDenominatorArithmetic x =
      Dp * H * restartFourR.eval x := by
    dsimp [x, Dp, H]
    rw [← hFP, ← hDH]
  have hprodNon : Dp * H * restartFourR.eval x ≠ 0 := by
    rw [← hdeneq]
    exact hden
  have hDp : Dp ≠ 0 := by
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprodNon).1).1
  have hH : H ≠ 0 := by
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprodNon).1).2
  change (x - a) * restartFourP.eval x / Dp =
    (x - a) * restartFourPArithmeticValue x *
      restartFourRArithmetic x * H /
        restartFourFminusPrimeDenominatorArithmetic x
  rw [← restartFourPScalar_eq_arithmetic, restartFourPScalar_eq_eval,
    ← restartFourR_eval_eq_arithmetic, hdeneq]
  field_simp [hDp, hH, hR]

end

end ProofProject
