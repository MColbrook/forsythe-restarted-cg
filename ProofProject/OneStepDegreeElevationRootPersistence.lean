module

public import ProofProject.OneStepDegreeElevationAlgebra
public import ProofProject.AnalyticImplicitFunction
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section


/-!
# Simple-root persistence under one-step degree elevation

Writing `epsilon = 1/R`, the bounded phase factors are

`(1-epsilon*t) P(t)` and
`(1-epsilon/(1+epsilon)*t) Q(t)`.

At `epsilon = 0` their scalar sheet equation is the old equation
`P(t)Q(t)=sheet*C`. Thus every old simple root has a labelled analytic
continuation for sufficiently large `R`. This is the first substantive
input to the shadow-level one-step elevation constructor.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

/-- The bounded scalar sheet equation in the inverse-distance parameter
`epsilon`.  Use `sheet=1` for `PQ-C` and `sheet=-1` for `PQ+C`. -/
def oneStepNormalizedElevationSheetResidual
    (P Q : ℝ[X]) (C0 sheet : ℝ) (et : ℝ × ℝ) : ℝ :=
  let epsilon := et.1
  let t := et.2
  (1 - epsilon * t) *
      (1 - epsilon / (1 + epsilon) * t) *
      P.eval t * Q.eval t - sheet * C0

theorem oneStepNormalizedElevationSheetResidual_zero
    (P Q : ℝ[X]) (C0 sheet t : ℝ) :
    oneStepNormalizedElevationSheetResidual P Q C0 sheet (0, t) =
      P.eval t * Q.eval t - sheet * C0 := by
  simp [oneStepNormalizedElevationSheetResidual]

theorem oneStepNormalizedElevationSheetResidual_analyticAt
    (P Q : ℝ[X]) (C0 sheet x : ℝ) :
    AnalyticAt ℝ
      (oneStepNormalizedElevationSheetResidual P Q C0 sheet) (0, x) := by
  have hepsilon : AnalyticAt ℝ (fun et : ℝ × ℝ ↦ et.1) (0, x) :=
    analyticAt_fst
  have ht : AnalyticAt ℝ (fun et : ℝ × ℝ ↦ et.2) (0, x) :=
    analyticAt_snd
  have honePlus : (1 : ℝ) + (0 : ℝ) ≠ 0 := by norm_num
  have hratio : AnalyticAt ℝ
      (fun et : ℝ × ℝ ↦ et.1 / (1 + et.1)) (0, x) :=
    hepsilon.div (analyticAt_const.add hepsilon) honePlus
  have hP : AnalyticAt ℝ (fun et : ℝ × ℝ ↦ P.eval et.2) (0, x) := by
    simpa [aeval_def] using ht.aeval_polynomial P
  have hQ : AnalyticAt ℝ (fun et : ℝ × ℝ ↦ Q.eval et.2) (0, x) := by
    simpa [aeval_def] using ht.aeval_polynomial Q
  unfold oneStepNormalizedElevationSheetResidual
  exact (((analyticAt_const.sub (hepsilon.mul ht)).mul
    (analyticAt_const.sub (hratio.mul ht))).mul hP).mul hQ
      |>.sub analyticAt_const

theorem oneStepNormalizedElevationSheetResidual_partial_isInvertible
    {P Q : ℝ[X]} {C0 sheet x : ℝ}
    (hsimple : deriv (fun t ↦ P.eval t * Q.eval t) x ≠ 0) :
    (fderiv ℝ (oneStepNormalizedElevationSheetResidual P Q C0 sheet)
        (0, x) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let hf := oneStepNormalizedElevationSheetResidual_analyticAt
    P Q C0 sheet x
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  simpa [oneStepNormalizedElevationSheetResidual] using hsimple

/-- The canonical local continuation of one old simple sheet root. -/
def oneStepNormalizedElevationRootBranch
    (P Q : ℝ[X]) (C0 sheet x : ℝ)
    (hsimple : deriv (fun t ↦ P.eval t * Q.eval t) x ≠ 0) : ℝ → ℝ :=
  let hf := oneStepNormalizedElevationSheetResidual_analyticAt
    P Q C0 sheet x
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (oneStepNormalizedElevationSheetResidual_partial_isInvertible hsimple)

theorem oneStepNormalizedElevationRootBranch_analyticAt
    (P Q : ℝ[X]) (C0 sheet x : ℝ)
    (hsimple : deriv (fun t ↦ P.eval t * Q.eval t) x ≠ 0) :
    AnalyticAt ℝ
      (oneStepNormalizedElevationRootBranch P Q C0 sheet x hsimple) 0 := by
  let hf := oneStepNormalizedElevationSheetResidual_analyticAt
    P Q C0 sheet x
  simpa [oneStepNormalizedElevationRootBranch, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (oneStepNormalizedElevationSheetResidual_partial_isInvertible hsimple)

theorem oneStepNormalizedElevationRootBranch_tendsto
    (P Q : ℝ[X]) (C0 sheet x : ℝ)
    (hsimple : deriv (fun t ↦ P.eval t * Q.eval t) x ≠ 0) :
    Tendsto (oneStepNormalizedElevationRootBranch
      P Q C0 sheet x hsimple) (nhds 0) (nhds x) := by
  let hf := oneStepNormalizedElevationSheetResidual_analyticAt
    P Q C0 sheet x
  simpa [oneStepNormalizedElevationRootBranch, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (oneStepNormalizedElevationSheetResidual_partial_isInvertible hsimple)

@[simp]
theorem oneStepNormalizedElevationRootBranch_zero
    (P Q : ℝ[X]) (C0 sheet x : ℝ)
    (hsimple : deriv (fun t ↦ P.eval t * Q.eval t) x ≠ 0) :
    oneStepNormalizedElevationRootBranch P Q C0 sheet x hsimple 0 = x := by
  exact eq_of_tendsto_nhds
    (oneStepNormalizedElevationRootBranch_tendsto
      P Q C0 sheet x hsimple)

/-- The selected analytic branch solves the bounded elevated sheet equation
on a neighbourhood of inverse distance zero. -/
theorem oneStepNormalizedElevationRootBranch_eventually_eq_zero
    {P Q : ℝ[X]} {C0 sheet x : ℝ}
    (hroot : P.eval x * Q.eval x = sheet * C0)
    (hsimple : deriv (fun t ↦ P.eval t * Q.eval t) x ≠ 0) :
    ∀ᶠ epsilon in nhds 0,
      oneStepNormalizedElevationSheetResidual P Q C0 sheet
        (epsilon,
          oneStepNormalizedElevationRootBranch
            P Q C0 sheet x hsimple epsilon) = 0 := by
  let hf := oneStepNormalizedElevationSheetResidual_analyticAt
    P Q C0 sheet x
  have heq :=
    hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      (oneStepNormalizedElevationSheetResidual_partial_isInvertible hsimple)
  have hbase :
      oneStepNormalizedElevationSheetResidual P Q C0 sheet (0, x) = 0 := by
    rw [oneStepNormalizedElevationSheetResidual_zero, hroot, sub_self]
  simpa [oneStepNormalizedElevationRootBranch, hf, hbase] using heq

/-- The labelled collection of old-root continuations. -/
def oneStepNormalizedElevationOldRootFamily
    {n : ℕ} (P Q : ℝ[X]) (C0 sheet : ℝ) (root : Fin n → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) (i : Fin n) : ℝ :=
  oneStepNormalizedElevationRootBranch
    P Q C0 sheet (root i) (hsimple i) epsilon

theorem oneStepNormalizedElevationOldRootFamily_tendsto
    {n : ℕ} (P Q : ℝ[X]) (C0 sheet : ℝ) (root : Fin n → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0) :
    Tendsto (oneStepNormalizedElevationOldRootFamily
      P Q C0 sheet root hsimple) (nhds 0) (nhds root) := by
  rw [tendsto_pi_nhds]
  intro i
  exact oneStepNormalizedElevationRootBranch_tendsto
    P Q C0 sheet (root i) (hsimple i)

/-- A strictly ordered old root sheet stays strictly ordered for all
sufficiently small inverse distances.  This supplies injectivity and keeps
all old labels separated in the elevated spectrum. -/
theorem oneStepNormalizedElevationOldRootFamily_eventually_strictMono
    {n : ℕ} {P Q : ℝ[X]} {C0 sheet : ℝ} {root : Fin n → ℝ}
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (hrootOrder : StrictMono root) :
    ∀ᶠ epsilon in nhds 0,
      StrictMono (oneStepNormalizedElevationOldRootFamily
        P Q C0 sheet root hsimple epsilon) := by
  cases n with
  | zero =>
      filter_upwards [] with epsilon
      intro i
      exact Fin.elim0 i
  | succ k =>
      have hadj : ∀ᶠ epsilon in nhds 0, ∀ i : Fin k,
          oneStepNormalizedElevationOldRootFamily
              P Q C0 sheet root hsimple epsilon (Fin.castSucc i) <
            oneStepNormalizedElevationOldRootFamily
              P Q C0 sheet root hsimple epsilon i.succ := by
        rw [Filter.eventually_all]
        intro i
        let left := root (Fin.castSucc i)
        let right := root i.succ
        let middle := (left + right) / 2
        have hlr : left < right := hrootOrder Fin.castSucc_lt_succ
        have hlm : left < middle := by
          dsimp [middle]
          linarith
        have hmr : middle < right := by
          dsimp [middle]
          linarith
        have hleft := oneStepNormalizedElevationRootBranch_tendsto
          P Q C0 sheet left (hsimple (Fin.castSucc i))
        have hright := oneStepNormalizedElevationRootBranch_tendsto
          P Q C0 sheet right (hsimple i.succ)
        filter_upwards [hleft.eventually_lt_const hlm,
          hright.eventually_const_lt hmr] with epsilon hle hre
        exact hle.trans hre
      filter_upwards [hadj] with epsilon hepsilon
      exact Fin.strictMono_iff_lt_succ.mpr hepsilon

/-- Arbitrarily labelled distinct old roots remain distinct; no global
ordering of the labels is needed. -/
theorem oneStepNormalizedElevationOldRootFamily_eventually_injective
    {n : ℕ} {P Q : ℝ[X]} {C0 sheet : ℝ} {root : Fin n → ℝ}
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (hrootInjective : Function.Injective root) :
    ∀ᶠ epsilon in nhds 0,
      Function.Injective (oneStepNormalizedElevationOldRootFamily
        P Q C0 sheet root hsimple epsilon) := by
  suffices ∀ᶠ epsilon in nhds 0, ∀ i j,
      oneStepNormalizedElevationOldRootFamily
          P Q C0 sheet root hsimple epsilon i =
        oneStepNormalizedElevationOldRootFamily
          P Q C0 sheet root hsimple epsilon j → i = j by
    simpa only [Function.Injective] using this
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i = j
  · filter_upwards [] with epsilon
    intro _
    exact hij
  · have hrootNe : root i ≠ root j := hrootInjective.ne hij
    rcases lt_or_gt_of_ne hrootNe with hlt | hlt
    · have heventual :=
        (oneStepNormalizedElevationRootBranch_tendsto
          P Q C0 sheet (root i) (hsimple i)).eventually_lt
        (oneStepNormalizedElevationRootBranch_tendsto
          P Q C0 sheet (root j) (hsimple j)) hlt
      filter_upwards [heventual] with epsilon hepsilon
      intro heq
      exact (ne_of_lt hepsilon heq).elim
    · have heventual :=
        (oneStepNormalizedElevationRootBranch_tendsto
          P Q C0 sheet (root j) (hsimple j)).eventually_lt
        (oneStepNormalizedElevationRootBranch_tendsto
          P Q C0 sheet (root i) (hsimple i)) hlt
      filter_upwards [heventual] with epsilon hepsilon
      intro heq
      exact (ne_of_lt hepsilon heq.symm).elim

/-- If all labelled old points solve the old sheet equation, then all of
their analytic continuations solve the normalized elevated equation
simultaneously on one neighbourhood of `epsilon=0`. -/
theorem oneStepNormalizedElevationOldRootFamily_eventually_eq_zero
    {n : ℕ} {P Q : ℝ[X]} {C0 sheet : ℝ} {root : Fin n → ℝ}
    (hroot : ∀ i, P.eval (root i) * Q.eval (root i) = sheet * C0)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0) :
    ∀ᶠ epsilon in nhds 0, ∀ i,
      oneStepNormalizedElevationSheetResidual P Q C0 sheet
        (epsilon, oneStepNormalizedElevationOldRootFamily
          P Q C0 sheet root hsimple epsilon i) = 0 := by
  rw [Filter.eventually_all]
  intro i
  exact oneStepNormalizedElevationRootBranch_eventually_eq_zero
    (hroot i) (hsimple i)

/-- At `epsilon=1/R`, the bounded scalar equation is the product
of the normalized elevated phase polynomials from the Hopf crossing. -/
theorem oneStepNormalizedElevationSheetResidual_inv_eq_elevated_eval
    {R C0 sheet t : ℝ} (hR : R ≠ 0) (hRone : R + 1 ≠ 0)
    (P Q : ℝ[X]) :
    oneStepNormalizedElevationSheetResidual P Q C0 sheet (R⁻¹, t) =
      (oneStepNormalizedElevatedP R P *
          oneStepNormalizedElevatedQ R Q - C (sheet * C0)).eval t := by
  rw [eval_sub, eval_mul, eval_C,
    oneStepNormalizedElevatedP_eval hR,
    oneStepNormalizedElevatedQ_eval hRone]
  simp only [oneStepNormalizedElevationSheetResidual]
  have hratio : R⁻¹ / (1 + R⁻¹) = (R + 1)⁻¹ := by
    field_simp [hR, hRone]
  rw [hratio]
  ring

end

end ProofProject
