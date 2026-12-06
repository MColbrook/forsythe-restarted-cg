module

public import ProofProject.SpectralElevatedTangentColumn
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section


/-!
# Coefficientwise analytic polynomial families

The interface assumes analyticity of joint
polynomial evaluation rather than a topology on `Polynomial`. Fixed local
degree turns that hypothesis into coefficientwise analyticity by Lagrange
interpolation at fixed real nodes. The second half of this file packages a
monic family as a polynomial over the subring of functions analytic at the
base point. Mapping that polynomial to any nearby point recovers the
original pointwise polynomial.

This is the algebraic interface needed to transport every monic
division in the tangent column.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Fixed-node interpolation -/

def spectralInterpolationNode {n : ℕ} (i : Fin (n + 1)) : ℝ :=
  (i : ℕ)

theorem spectralInterpolationNode_injective {n : ℕ} :
    Function.Injective (@spectralInterpolationNode n) := by
  intro i j hij
  apply Fin.ext
  unfold spectralInterpolationNode at hij
  exact_mod_cast hij

def spectralInterpolatedCoeff (n j : ℕ) (P : E → ℝ[X])
    (y : E) : ℝ :=
  (Lagrange.interpolate Finset.univ (@spectralInterpolationNode n)
    (fun i ↦ (P y).eval (spectralInterpolationNode i))).coeff j

theorem spectralInterpolatedCoeff_analyticAt
    {x : E} {P : E → ℝ[X]} (n j : ℕ)
    (hEval : ∀ t : ℝ, AnalyticAt ℝ (fun y ↦ (P y).eval t) x) :
    AnalyticAt ℝ (spectralInterpolatedCoeff n j P) x := by
  unfold spectralInterpolatedCoeff
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  apply Finset.univ.analyticAt_fun_sum
  intro i _hi
  exact (hEval (spectralInterpolationNode i)).mul analyticAt_const

theorem polynomial_coeff_analyticAt_of_fixed_degree_evaluation
    {x : E} {P : E → ℝ[X]} (n j : ℕ)
    (hEval : ∀ t : ℝ, AnalyticAt ℝ (fun y ↦ (P y).eval t) x)
    (hDegree : ∀ᶠ y in nhds x, (P y).natDegree ≤ n) :
    AnalyticAt ℝ (fun y ↦ (P y).coeff j) x := by
  have hInterpolated := spectralInterpolatedCoeff_analyticAt
    (P := P) n j hEval
  have heq : (fun y ↦ (P y).coeff j) =ᶠ[nhds x]
      spectralInterpolatedCoeff n j P := by
    filter_upwards [hDegree] with y hy
    have hdegree : (P y).degree <
        ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hy))
    have hpoly := Lagrange.eq_interpolate
      (s := (Finset.univ : Finset (Fin (n + 1))))
      (v := @spectralInterpolationNode n)
      spectralInterpolationNode_injective.injOn hdegree
    exact congrArg (fun p : ℝ[X] ↦ p.coeff j) hpoly
  exact hInterpolated.congr heq.symm

/-! ## The local ring of analytic coefficient functions -/

def spectralAnalyticFunctionAtSubring (x : E) :
    Subring (E → ℝ) where
  carrier := {f | AnalyticAt ℝ f x}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := fun hf hg ↦ hf.add hg
  mul_mem' := fun hf hg ↦ hf.mul hg
  neg_mem' := fun hf ↦ hf.neg

def spectralAnalyticFunctionEvalRingHom (x y : E) :
    spectralAnalyticFunctionAtSubring x →+* ℝ :=
  (Pi.evalRingHom (fun _ : E ↦ ℝ) y).comp
    (spectralAnalyticFunctionAtSubring x).subtype

/-- The canonical monic polynomial over the local analytic-function ring.
The top coefficient is installed as `1`; the lower coefficients
are the analytic coefficient functions of the pointwise family. -/
def spectralAnalyticMonicPolynomialLift (x : E) (n : ℕ)
    (P : E → ℝ[X])
    (hCoeff : ∀ j, AnalyticAt ℝ (fun y ↦ (P y).coeff j) x) :
    Polynomial (spectralAnalyticFunctionAtSubring x) :=
  X ^ n + ∑ i : Fin n,
    C (⟨fun y ↦ (P y).coeff (i : ℕ), hCoeff (i : ℕ)⟩ :
      spectralAnalyticFunctionAtSubring x) * X ^ (i : ℕ)

theorem spectralAnalyticMonicPolynomialLift_monic
    (x : E) (n : ℕ) (P : E → ℝ[X])
    (hCoeff : ∀ j, AnalyticAt ℝ (fun y ↦ (P y).coeff j) x) :
    (spectralAnalyticMonicPolynomialLift x n P hCoeff).Monic := by
  unfold spectralAnalyticMonicPolynomialLift
  exact monic_X_pow_add (degree_sum_fin_lt _)

theorem spectralAnalyticMonicPolynomialLift_map_eq
    (x y : E) (n : ℕ) (P : E → ℝ[X])
    (hCoeff : ∀ j, AnalyticAt ℝ (fun z ↦ (P z).coeff j) x)
    (hMonic : IsMonicOfDegree (P y) n) :
    (spectralAnalyticMonicPolynomialLift x n P hCoeff).map
        (spectralAnalyticFunctionEvalRingHom x y) = P y := by
  unfold spectralAnalyticMonicPolynomialLift
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  change X ^ n + ∑ i : Fin n,
      C ((P y).coeff (i : ℕ)) * X ^ (i : ℕ) = P y
  change X ^ n + ∑ i : Fin n,
      (fun k : ℕ ↦ C ((P y).coeff k) * X ^ k) (i : ℕ) = P y
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ C ((P y).coeff k) * X ^ k) n]
  simpa [hMonic.natDegree_eq] using hMonic.monic.as_sum.symm

/-! ## Closure and monic division -/

/-- A polynomial family is analytic at a point when each scalar coefficient
is analytic there. Local degree bounds are kept as separate hypotheses,
because different constructions have different sharp bounds. -/
def SpectralPolynomialCoeffAnalyticAt (P : E → ℝ[X]) (x : E) :
    Prop :=
  ∀ j, AnalyticAt ℝ (fun y ↦ (P y).coeff j) x

theorem SpectralPolynomialCoeffAnalyticAt.add
    {x : E} {P Q : E → ℝ[X]}
    (hP : SpectralPolynomialCoeffAnalyticAt P x)
    (hQ : SpectralPolynomialCoeffAnalyticAt Q x) :
    SpectralPolynomialCoeffAnalyticAt (fun y ↦ P y + Q y) x := by
  intro j
  apply ((hP j).add (hQ j)).congr
  filter_upwards [] with y
  simp only [Pi.add_apply, coeff_add]

theorem SpectralPolynomialCoeffAnalyticAt.neg
    {x : E} {P : E → ℝ[X]}
    (hP : SpectralPolynomialCoeffAnalyticAt P x) :
    SpectralPolynomialCoeffAnalyticAt (fun y ↦ -P y) x := by
  intro j
  apply (hP j).neg.congr
  filter_upwards [] with y
  simp only [Pi.neg_apply, coeff_neg]

theorem SpectralPolynomialCoeffAnalyticAt.sub
    {x : E} {P Q : E → ℝ[X]}
    (hP : SpectralPolynomialCoeffAnalyticAt P x)
    (hQ : SpectralPolynomialCoeffAnalyticAt Q x) :
    SpectralPolynomialCoeffAnalyticAt (fun y ↦ P y - Q y) x := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg

theorem SpectralPolynomialCoeffAnalyticAt.mul
    {x : E} {P Q : E → ℝ[X]}
    (hP : SpectralPolynomialCoeffAnalyticAt P x)
    (hQ : SpectralPolynomialCoeffAnalyticAt Q x) :
    SpectralPolynomialCoeffAnalyticAt (fun y ↦ P y * Q y) x := by
  intro j
  simp only [Polynomial.coeff_mul]
  apply Finset.analyticAt_fun_sum
  intro ab _hab
  exact (hP ab.1).mul (hQ ab.2)

theorem spectralPolynomialC_coeffAnalyticAt
    {x : E} {f : E → ℝ} (hf : AnalyticAt ℝ f x) :
    SpectralPolynomialCoeffAnalyticAt (fun y ↦ C (f y)) x := by
  intro j
  by_cases hj : j = 0
  · subst j
    simpa using hf
  · have heq : (fun y ↦ (C (f y)).coeff j) = fun _ : E ↦ 0 := by
      funext y
      exact Polynomial.coeff_C_of_ne_zero hj
    rw [heq]
    exact analyticAt_const

/-- Evaluation at an analytic moving point preserves coefficientwise
analyticity when the polynomial degree is locally bounded. -/
theorem SpectralPolynomialCoeffAnalyticAt.eval
    {x : E} {P : E → ℝ[X]} {z : E → ℝ} {d : ℕ}
    (hP : SpectralPolynomialCoeffAnalyticAt P x)
    (hDegree : ∀ᶠ y in nhds x, (P y).natDegree < d)
    (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun y ↦ (P y).eval (z y)) x := by
  have hsum : AnalyticAt ℝ
      (fun y ↦ ∑ i ∈ Finset.range d, (P y).coeff i * z y ^ i) x := by
    apply Finset.analyticAt_fun_sum
    intro i _hi
    exact (hP i).mul (hz.pow i)
  have heq : (fun y ↦ (P y).eval (z y)) =ᶠ[nhds x]
      fun y ↦ ∑ i ∈ Finset.range d, (P y).coeff i * z y ^ i := by
    filter_upwards [hDegree] with y hy
    exact Polynomial.eval_eq_sum_range' hy (z y)
  exact hsum.congr heq.symm

/-- A bounded (not necessarily monic) polynomial family lifted to the local
analytic-function ring. -/
def spectralAnalyticPolynomialLift (x : E) (d : ℕ)
    (P : E → ℝ[X])
    (hCoeff : SpectralPolynomialCoeffAnalyticAt P x) :
    Polynomial (spectralAnalyticFunctionAtSubring x) :=
  ∑ i : Fin d,
    C (⟨fun y ↦ (P y).coeff (i : ℕ), hCoeff i⟩ :
      spectralAnalyticFunctionAtSubring x) * X ^ (i : ℕ)

theorem spectralAnalyticPolynomialLift_map_eq
    (x y : E) (d : ℕ) (P : E → ℝ[X])
    (hCoeff : SpectralPolynomialCoeffAnalyticAt P x)
    (hDegree : (P y).natDegree < d) :
    (spectralAnalyticPolynomialLift x d P hCoeff).map
        (spectralAnalyticFunctionEvalRingHom x y) = P y := by
  unfold spectralAnalyticPolynomialLift
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  change ∑ i : Fin d,
      (fun k : ℕ ↦ C ((P y).coeff k) * X ^ k) (i : ℕ) = P y
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ C ((P y).coeff k) * X ^ k) d]
  exact (Polynomial.as_sum_range_C_mul_X_pow' (P y) hDegree).symm

/-- Coefficients of pointwise division by a locally monic fixed-degree
family are analytic.  The proof performs the division once over the local
analytic-function ring and maps it back pointwise. -/
theorem SpectralPolynomialCoeffAnalyticAt.divByMonic
    {x : E} {P Q : E → ℝ[X]} {d n : ℕ}
    (hP : SpectralPolynomialCoeffAnalyticAt P x)
    (hQ : SpectralPolynomialCoeffAnalyticAt Q x)
    (hPDegree : ∀ᶠ y in nhds x, (P y).natDegree < d)
    (hQMonic : ∀ᶠ y in nhds x, IsMonicOfDegree (Q y) n) :
    SpectralPolynomialCoeffAnalyticAt (fun y ↦ P y /ₘ Q y) x := by
  let A := spectralAnalyticFunctionAtSubring x
  let PA : Polynomial A := spectralAnalyticPolynomialLift x d P hP
  let QA : Polynomial A :=
    spectralAnalyticMonicPolynomialLift x n Q hQ
  have hQA : QA.Monic :=
    spectralAnalyticMonicPolynomialLift_monic x n Q hQ
  intro j
  let RA : Polynomial A := PA /ₘ QA
  have hanalytic : AnalyticAt ℝ
      (fun y ↦ ((RA.coeff j : A) : E → ℝ) y) x :=
    (RA.coeff j).property
  apply hanalytic.congr
  filter_upwards [hPDegree, hQMonic] with y hyP hyQ
  let ev := spectralAnalyticFunctionEvalRingHom x y
  have hPmap : PA.map ev = P y :=
    spectralAnalyticPolynomialLift_map_eq x y d P hP hyP
  have hQmap : QA.map ev = Q y :=
    spectralAnalyticMonicPolynomialLift_map_eq x y n Q hQ hyQ
  calc
    ((RA.coeff j : A) : E → ℝ) y = (RA.map ev).coeff j := by
      rw [Polynomial.coeff_map]
      rfl
    _ = (P y /ₘ Q y).coeff j := by
      change ((PA /ₘ QA).map ev).coeff j = _
      rw [Polynomial.map_divByMonic ev hQA, hPmap, hQmap]

/-- The analogous coefficientwise analyticity theorem for the monic
remainder. -/
theorem SpectralPolynomialCoeffAnalyticAt.modByMonic
    {x : E} {P Q : E → ℝ[X]} {d n : ℕ}
    (hP : SpectralPolynomialCoeffAnalyticAt P x)
    (hQ : SpectralPolynomialCoeffAnalyticAt Q x)
    (hPDegree : ∀ᶠ y in nhds x, (P y).natDegree < d)
    (hQMonic : ∀ᶠ y in nhds x, IsMonicOfDegree (Q y) n) :
    SpectralPolynomialCoeffAnalyticAt (fun y ↦ P y %ₘ Q y) x := by
  let A := spectralAnalyticFunctionAtSubring x
  let PA : Polynomial A := spectralAnalyticPolynomialLift x d P hP
  let QA : Polynomial A :=
    spectralAnalyticMonicPolynomialLift x n Q hQ
  have hQA : QA.Monic :=
    spectralAnalyticMonicPolynomialLift_monic x n Q hQ
  intro j
  let RA : Polynomial A := PA %ₘ QA
  have hanalytic : AnalyticAt ℝ
      (fun y ↦ ((RA.coeff j : A) : E → ℝ) y) x :=
    (RA.coeff j).property
  apply hanalytic.congr
  filter_upwards [hPDegree, hQMonic] with y hyP hyQ
  let ev := spectralAnalyticFunctionEvalRingHom x y
  have hPmap : PA.map ev = P y :=
    spectralAnalyticPolynomialLift_map_eq x y d P hP hyP
  have hQmap : QA.map ev = Q y :=
    spectralAnalyticMonicPolynomialLift_map_eq x y n Q hQ hyQ
  calc
    ((RA.coeff j : A) : E → ℝ) y = (RA.map ev).coeff j := by
      rw [Polynomial.coeff_map]
      rfl
    _ = (P y %ₘ Q y).coeff j := by
      change ((PA %ₘ QA).map ev).coeff j = _
      rw [Polynomial.map_modByMonic ev hQA, hPmap, hQmap]

end

end ProofProject
