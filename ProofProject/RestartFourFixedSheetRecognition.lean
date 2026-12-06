module

public import ProofProject.RestartFourFixedSheetReturn
public import ProofProject.RestartFourExactRescaledReturn

@[expose] public section


/-!
# Recognition of the two restart-four core phases
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

theorem restartFour_weightP_mul_evalP_eq
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (i : Fin 6) :
    restartFourWeightP d q a i *
        restartFourP.eval (restartFourCoreRoot d q i) =
      restartFourC *
        ((restartFourCoreRoot d q i - a) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i)) := by
  have hprod := restartFour_coreRoot_product_eq_C hfactor i
  simp only [restartFourWeightP, div_eq_mul_inv]
  calc
    (restartFourCoreRoot d q i - a) *
          (restartFourQ q).eval (restartFourCoreRoot d q i) *
          ((restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i))⁻¹ *
        restartFourP.eval (restartFourCoreRoot d q i) =
      (restartFourP.eval (restartFourCoreRoot d q i) *
          (restartFourQ q).eval (restartFourCoreRoot d q i)) *
        ((restartFourCoreRoot d q i - a) *
          ((restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i))⁻¹) := by ring
    _ = restartFourC *
        ((restartFourCoreRoot d q i - a) *
          ((restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i))⁻¹) := by rw [hprod]
    _ = restartFourC *
        ((restartFourCoreRoot d q i - a) *
          ((restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i))⁻¹) := rfl

theorem restartFour_weightQ_mul_evalQ_eq
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (i : Fin 6) :
    restartFourWeightQ d q a i *
        (restartFourQ q).eval (restartFourCoreRoot d q i) =
      restartFourC *
        ((restartFourCoreRoot d q i - a) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i)) := by
  have hprod := restartFour_coreRoot_product_eq_C hfactor i
  simp only [restartFourWeightQ, div_eq_mul_inv]
  calc
    (restartFourCoreRoot d q i - a) *
          restartFourP.eval (restartFourCoreRoot d q i) *
          ((restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i))⁻¹ *
        (restartFourQ q).eval (restartFourCoreRoot d q i) =
      (restartFourP.eval (restartFourCoreRoot d q i) *
          (restartFourQ q).eval (restartFourCoreRoot d q i)) *
        ((restartFourCoreRoot d q i - a) *
          ((restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i))⁻¹) := by ring
    _ = restartFourC *
        ((restartFourCoreRoot d q i - a) *
          ((restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i))⁻¹) := by rw [hprod]
    _ = restartFourC *
        ((restartFourCoreRoot d q i - a) *
          ((restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i))⁻¹) := rfl

theorem restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0) :
    restartFourP = canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a) := by
  apply eq_canonicalMonicPolynomial_of_monic_orthogonal
    (by norm_num) hdet restartFourP_isMonicOfDegree
  intro j
  let R : Polynomial ℝ := (X - C a) * X ^ (j : ℕ)
  have hRmonic : IsMonicOfDegree R (1 + (j : ℕ)) := by
    exact (isMonicOfDegree_X_sub_one a).mul
      (isMonicOfDegree_X_pow ℝ (j : ℕ))
  have hRdegree : R.natDegree < 5 := by
    rw [hRmonic.natDegree_eq]
    omega
  have hlag := sum_eval_div_nodal_derivative_eq_zero
    (restartFourCoreRoot d q) hcore hRdegree
  simp only [R, eval_mul, eval_sub, eval_X, eval_C, eval_pow] at hlag
  have hlag' :
      (∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            restartFourCoreRoot d q i ^ (j : ℕ) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i)) = 0 := by
    simpa [restartFourDelta, Lagrange.nodal] using hlag
  have hmul (i : Fin 6) :=
    restartFour_weightP_mul_evalP_eq (a := a) hfactor i
  simp [restartFourEmbeddedWeightP, restartFourSelectedSpectrum,
    Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ] at hlag'
  rw [hmul 0, hmul 1, hmul 2, hmul 3, hmul 4, hmul 5]
  linear_combination restartFourC * hlag'

theorem restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0) :
    restartFourQ q = canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a) := by
  apply eq_canonicalMonicPolynomial_of_monic_orthogonal
    (by norm_num) hdet (restartFourQ_isMonicOfDegree q)
  intro j
  let R : Polynomial ℝ := (X - C a) * X ^ (j : ℕ)
  have hRmonic : IsMonicOfDegree R (1 + (j : ℕ)) := by
    exact (isMonicOfDegree_X_sub_one a).mul
      (isMonicOfDegree_X_pow ℝ (j : ℕ))
  have hRdegree : R.natDegree < 5 := by
    rw [hRmonic.natDegree_eq]
    omega
  have hlag := sum_eval_div_nodal_derivative_eq_zero
    (restartFourCoreRoot d q) hcore hRdegree
  simp only [R, eval_mul, eval_sub, eval_X, eval_C, eval_pow] at hlag
  have hlag' :
      (∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            restartFourCoreRoot d q i ^ (j : ℕ) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i)) = 0 := by
    simpa [restartFourDelta, Lagrange.nodal] using hlag
  have hmul (i : Fin 6) :=
    restartFour_weightQ_mul_evalQ_eq (a := a) hfactor i
  simp [restartFourEmbeddedWeightQ, restartFourSelectedSpectrum,
    Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ] at hlag'
  rw [hmul 0, hmul 1, hmul 2, hmul 3, hmul 4, hmul 5]
  linear_combination restartFourC * hlag'

end

end ProofProject
