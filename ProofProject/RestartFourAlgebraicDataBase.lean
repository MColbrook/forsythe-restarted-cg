module

public import ProofProject.RestartFourRootBranchConstruction

@[expose] public section


/-!
# Shared algebraic skeleton for the restart-four certificate

The difficult scalar choices (`alpha`, amplitudes, tangent vectors, and the
Hopf point) are parameters here.  The two root sheets and all consequences
that depend only on them are fixed once and for all.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

def restartFourDataOf
    (alpha : ℝ → ℝ)
    (amplitude : ℝ → Fin 2 → ℝ)
    (tangent : ℝ → ℝ → Fin 2 → Fin 3 → ℝ)
    (qStar omegaStar : ℝ) : RestartFourAlgebraicData where
  minusRoots := restartFourMinusRootBranch
  plusRoots := restartFourPlusRootBranch
  alpha := alpha
  amplitude := amplitude
  tangent := tangent
  qStar := qStar
  omegaStar := omegaStar

@[simp] theorem restartFourDataOf_minusRoots
    (alpha amplitude tangent qStar omegaStar) :
    (restartFourDataOf alpha amplitude tangent qStar omegaStar).minusRoots =
      restartFourMinusRootBranch := rfl

@[simp] theorem restartFourDataOf_plusRoots
    (alpha amplitude tangent qStar omegaStar) :
    (restartFourDataOf alpha amplitude tangent qStar omegaStar).plusRoots =
      restartFourPlusRootBranch := rfl

@[simp] theorem restartFourDataOf_alpha
    (alpha amplitude tangent qStar omegaStar) :
    (restartFourDataOf alpha amplitude tangent qStar omegaStar).alpha = alpha := rfl

@[simp] theorem restartFourDataOf_amplitude
    (alpha amplitude tangent qStar omegaStar) :
    (restartFourDataOf alpha amplitude tangent qStar omegaStar).amplitude =
      amplitude := rfl

@[simp] theorem restartFourDataOf_tangent
    (alpha amplitude tangent qStar omegaStar) :
    (restartFourDataOf alpha amplitude tangent qStar omegaStar).tangent =
      tangent := rfl

@[simp] theorem restartFourDataOf_qStar
    (alpha amplitude tangent qStar omegaStar) :
    (restartFourDataOf alpha amplitude tangent qStar omegaStar).qStar = qStar := rfl

@[simp] theorem restartFourDataOf_omegaStar
    (alpha amplitude tangent qStar omegaStar) :
    (restartFourDataOf alpha amplitude tangent qStar omegaStar).omegaStar =
      omegaStar := rfl

theorem restartFourDataOf_minusRoots_analyticOnNhd
    (alpha amplitude tangent qStar omegaStar) :
    AnalyticOnNhd ℝ
      (restartFourDataOf alpha amplitude tangent qStar omegaStar).minusRoots
      restartFourQInterval :=
  restartFourMinusRootBranch_analyticOnNhd_pi

theorem restartFourDataOf_plusRoots_analyticOnNhd
    (alpha amplitude tangent qStar omegaStar) :
    AnalyticOnNhd ℝ
      (restartFourDataOf alpha amplitude tangent qStar omegaStar).plusRoots
      restartFourQInterval :=
  restartFourPlusRootBranch_analyticOnNhd_pi

theorem restartFourDataOf_minus_orderedRootFactorization
    (alpha amplitude tangent qStar omegaStar)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    IsOrderedEightRootFactorization (restartFourFminus q)
      ((restartFourDataOf alpha amplitude tangent qStar omegaStar).minusRoots q) :=
  restartFourFminus_orderedRootFactorization hq

theorem restartFourDataOf_plus_orderedRootFactorization
    (alpha amplitude tangent qStar omegaStar)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    IsOrderedEightRootFactorization (restartFourFplus q)
      ((restartFourDataOf alpha amplitude tangent qStar omegaStar).plusRoots q) :=
  restartFourFplus_orderedRootFactorization hq

private theorem restartFourCoreIndex_strictMono :
    StrictMono restartFourCoreIndex := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> decide

theorem restartFourDataOf_coreRoot_strictMono
    (alpha amplitude tangent qStar omegaStar)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    StrictMono
      (restartFourCoreRoot
        (restartFourDataOf alpha amplitude tangent qStar omegaStar) q) :=
  (restartFourMinusRootBranch_strictMono hq).comp
    restartFourCoreIndex_strictMono

private theorem finEightProd_removed_mul_core
    (f : Fin 8 → Polynomial ℝ) :
    (∏ i : Fin 8, f i) =
      (∏ i : Fin 2, f (restartFourRemovedIndex i)) *
        ∏ i : Fin 6, f (restartFourCoreIndex i) := by
  simp [Fin.prod_univ_succ, restartFourRemovedIndex,
    restartFourCoreIndex]
  ring

theorem restartFourDataOf_Fminus_eq_H_mul_Delta
    (alpha amplitude tangent qStar omegaStar)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourFminus q =
      restartFourH (restartFourDataOf alpha amplitude tangent qStar omegaStar) q *
      restartFourDelta
        (restartFourDataOf alpha amplitude tangent qStar omegaStar) q := by
  rw [(restartFourFminus_orderedRootFactorization hq).2]
  change (∏ i : Fin 8,
      (X - C (restartFourMinusRootBranch q i))) =
    (∏ i : Fin 2,
      (X - C (restartFourMinusRootBranch q (restartFourRemovedIndex i)))) *
    ∏ i : Fin 6,
      (X - C (restartFourMinusRootBranch q (restartFourCoreIndex i)))
  exact finEightProd_removed_mul_core
    (fun i ↦ X - C (restartFourMinusRootBranch q i))

private theorem restartFourWeightNumeratorP_isMonicOfDegree (q a : ℝ) :
    IsMonicOfDegree ((X - C a) * restartFourQ q) 5 := by
  simpa using (isMonicOfDegree_X_sub_one a).mul
    (restartFourQ_isMonicOfDegree q)

private theorem restartFourWeightNumeratorQ_isMonicOfDegree (a : ℝ) :
    IsMonicOfDegree ((X - C a) * restartFourP) 5 := by
  simpa using (isMonicOfDegree_X_sub_one a).mul
    restartFourP_isMonicOfDegree

theorem restartFourDataOf_sum_weightP_eq_one
    (alpha amplitude tangent qStar omegaStar)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (a : ℝ) :
    (∑ i : Fin 6,
      restartFourWeightP
        (restartFourDataOf alpha amplitude tangent qStar omegaStar) q a i) = 1 := by
  let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
  let lam : Fin 6 → ℝ := restartFourCoreRoot d q
  have hlam : Function.Injective lam :=
    (restartFourDataOf_coreRoot_strictMono alpha amplitude tangent
      qStar omegaStar hq).injective
  have hsum := sum_eval_div_nodal_derivative_eq_one lam hlam
    (restartFourWeightNumeratorP_isMonicOfDegree q a).monic
    (restartFourWeightNumeratorP_isMonicOfDegree q a).natDegree_eq
  simpa [restartFourWeightP, restartFourDelta, Lagrange.nodal,
    lam, d, eval_mul, eval_sub, eval_X, eval_C] using hsum

theorem restartFourDataOf_sum_weightQ_eq_one
    (alpha amplitude tangent qStar omegaStar)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (a : ℝ) :
    (∑ i : Fin 6,
      restartFourWeightQ
        (restartFourDataOf alpha amplitude tangent qStar omegaStar) q a i) = 1 := by
  let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
  let lam : Fin 6 → ℝ := restartFourCoreRoot d q
  have hlam : Function.Injective lam :=
    (restartFourDataOf_coreRoot_strictMono alpha amplitude tangent
      qStar omegaStar hq).injective
  have hsum := sum_eval_div_nodal_derivative_eq_one lam hlam
    (restartFourWeightNumeratorQ_isMonicOfDegree a).monic
    (restartFourWeightNumeratorQ_isMonicOfDegree a).natDegree_eq
  simpa [restartFourWeightQ, restartFourDelta, Lagrange.nodal,
    lam, d, eval_mul, eval_sub, eval_X, eval_C] using hsum

end

end ProofProject
