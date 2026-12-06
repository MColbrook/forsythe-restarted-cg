module

public import ProofProject.RestartFourPositiveMomentInjectivity
public import ProofProject.RestartFourFixedSheetRecognition

@[expose] public section


/-!
# The restart-four coefficient-to-weight chart

This file formalizes affine nodal identity before any inverse-function argument. Given a
recovery root `a` and an incoming monic quartic `A`, the six core weights are
the normalized Lagrange weights

`(xi - a) / (A(xi) * Delta'(xi))`.

On the regular locus their sum is one, and `A` is exactly the canonical monic
orthogonal polynomial of the resulting measure. Thus the coefficient chart
is tied to the squared-weight map rather than to an arbitrary affine
simplex direction.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- The unnormalised summand in the affine nodal identity. -/
def restartFourPhaseCoefficientRawWeight
    (d : RestartFourAlgebraicData) (q a : ℝ) (A : ℝ[X])
    (i : Fin 6) : ℝ :=
  (restartFourCoreRoot d q i - a) /
    (A.eval (restartFourCoreRoot d q i) *
      (restartFourDelta d q).derivative.eval
        (restartFourCoreRoot d q i))

/-- The scalar `nu` in the affine nodal identity. -/
def restartFourPhaseCoefficientNormalizer
    (d : RestartFourAlgebraicData) (q a : ℝ) (A : ℝ[X]) : ℝ :=
  (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q a A i)⁻¹

/-- The normalized six-node coefficient-to-weight map of the affine nodal identity. -/
def restartFourPhaseCoefficientWeight
    (d : RestartFourAlgebraicData) (q a : ℝ) (A : ℝ[X])
    (i : Fin 6) : ℝ :=
  restartFourPhaseCoefficientNormalizer d q a A *
    restartFourPhaseCoefficientRawWeight d q a A i

/-- The coefficient weights have total mass one whenever their normalizing
denominator is nonzero. -/
theorem restartFourPhaseCoefficientWeight_sum_eq_one
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hnormalizer :
      (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q a A i) ≠ 0) :
    ∑ i : Fin 6, restartFourPhaseCoefficientWeight d q a A i = 1 := by
  rw [show (∑ i : Fin 6,
      restartFourPhaseCoefficientWeight d q a A i) =
      restartFourPhaseCoefficientNormalizer d q a A *
        ∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q a A i by
    rw [Finset.mul_sum]
    rfl]
  exact inv_mul_cancel₀ hnormalizer

/-- The affine nodal identity really uses `A` as its incoming canonical phase
polynomial. This is the exact nonlinear counterpart of the two-restart expansion. -/
theorem restartFourPhasePolynomial_eq_canonicalMonicPolynomial
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hA : IsMonicOfDegree A 4)
    (hAeval : ∀ i : Fin 6, A.eval (restartFourCoreRoot d q i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a A)).det ≠ 0) :
    A = canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a A) := by
  apply eq_canonicalMonicPolynomial_of_monic_orthogonal
    (by norm_num) hdet hA
  intro j
  let R : ℝ[X] := (X - C a) * X ^ (j : ℕ)
  have hR : IsMonicOfDegree R (1 + (j : ℕ)) :=
    (isMonicOfDegree_X_sub_one a).mul
      (isMonicOfDegree_X_pow ℝ (j : ℕ))
  have hRdegree : R.natDegree < 5 := by
    rw [hR.natDegree_eq]
    omega
  have hlag := sum_eval_div_nodal_derivative_eq_zero
    (restartFourCoreRoot d q) hcore hRdegree
  have hlag' :
      (∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            restartFourCoreRoot d q i ^ (j : ℕ) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i)) = 0 := by
    simpa [R, restartFourDelta, Lagrange.nodal, eval_mul, eval_sub,
      eval_X, eval_C, eval_pow] using hlag
  rw [show (∑ i : Fin 6,
      restartFourPhaseCoefficientWeight d q a A i *
        A.eval (restartFourCoreRoot d q i) *
          restartFourCoreRoot d q i ^ (j : ℕ)) =
      restartFourPhaseCoefficientNormalizer d q a A *
        ∑ i : Fin 6,
          (restartFourCoreRoot d q i - a) *
              restartFourCoreRoot d q i ^ (j : ℕ) /
            (restartFourDelta d q).derivative.eval
              (restartFourCoreRoot d q i) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    simp only [restartFourPhaseCoefficientWeight,
      restartFourPhaseCoefficientRawWeight]
    field_simp [hAeval i]]
  rw [hlag', mul_zero]

/-- On the certified fixed sheet, specializes exactly to the
displayed `P`-phase core weight and has normalizer `C`. -/
theorem restartFourPhaseCoefficientWeight_P_eq_weightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    restartFourPhaseCoefficientNormalizer d q a restartFourP = restartFourC ∧
      restartFourPhaseCoefficientWeight d q a restartFourP =
        restartFourWeightP d q a := by
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hprod (i : Fin 6) :=
    restartFour_coreRoot_product_eq_C hfactor i
  have hPne (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hzero
    have hp := hprod i
    rw [hzero, zero_mul] at hp
    exact hC hp.symm
  have hraw (i : Fin 6) :
      restartFourC *
          restartFourPhaseCoefficientRawWeight d q a restartFourP i =
        restartFourWeightP d q a i := by
    simp only [restartFourPhaseCoefficientRawWeight, restartFourWeightP]
    rw [← hprod i]
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      (restartFourP.eval (restartFourCoreRoot d q i) *
            (restartFourQ q).eval (restartFourCoreRoot d q i)) *
          ((restartFourCoreRoot d q i - a) *
            (((restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i))⁻¹ *
              (restartFourP.eval (restartFourCoreRoot d q i))⁻¹)) =
        (restartFourP.eval (restartFourCoreRoot d q i) *
            (restartFourP.eval (restartFourCoreRoot d q i))⁻¹) *
          ((restartFourCoreRoot d q i - a) *
            (restartFourQ q).eval (restartFourCoreRoot d q i) *
              ((restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i))⁻¹) := by ring
      _ = (restartFourCoreRoot d q i - a) *
          (restartFourQ q).eval (restartFourCoreRoot d q i) *
            ((restartFourDelta d q).derivative.eval
              (restartFourCoreRoot d q i))⁻¹ := by
        rw [mul_inv_cancel₀ (hPne i), one_mul]
  have hsumP := restartFourWeightP_sum_eq_one (a := a) hcore
  have hsumRaw :
      restartFourC *
          (∑ i : Fin 6,
            restartFourPhaseCoefficientRawWeight d q a restartFourP i) = 1 := by
    rw [Finset.mul_sum]
    simpa only [hraw] using hsumP
  have hsumRawValue :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q a restartFourP i) =
        restartFourC⁻¹ := by
    apply (mul_left_cancel₀ hC)
    rw [hsumRaw]
    exact (mul_inv_cancel₀ hC).symm
  have hnormalizer :
      restartFourPhaseCoefficientNormalizer d q a restartFourP =
        restartFourC := by
    rw [restartFourPhaseCoefficientNormalizer, hsumRawValue]
    exact inv_inv restartFourC
  refine ⟨hnormalizer, ?_⟩
  funext i
  rw [restartFourPhaseCoefficientWeight, hnormalizer]
  exact hraw i

end

end ProofProject
