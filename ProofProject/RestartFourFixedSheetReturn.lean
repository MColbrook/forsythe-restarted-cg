module

public import ProofProject.RestartFourAlgebraicDataBase
public import ProofProject.CanonicalTranslation

@[expose] public section


/-!
# The exact restart-four fixed-sheet two-cycle

The six core weights in the algebraic certificate are not merely normalized:
their canonical degree-four residuals are exactly the displayed quartics
`P` and `Q`.  Consequently one squared-weight step interchanges the two
weight vectors and the two-block return fixes the `P` phase exactly.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-! ## Two general recognition lemmas -/

/-- On `n+1` distinct nodes, the derivative-denominator Lagrange sum of a
polynomial of degree strictly below `n` vanishes. -/
theorem sum_eval_div_nodal_derivative_eq_zero
    {n : ℕ} (lam : Fin (n + 1) → ℝ) (hlam : Function.Injective lam)
    {R : Polynomial ℝ} (hdegree : R.natDegree < n) :
    ∑ i : Fin (n + 1),
      R.eval (lam i) /
        (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) = 0 := by
  classical
  have hdegree' : R.degree <
      ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by
      exact_mod_cast hdegree.trans (Nat.lt_succ_self n))
  have h := Lagrange.coeff_eq_sum
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (v := lam) hlam.injOn hdegree'
  have hcoeff : R.coeff n = 0 := coeff_eq_zero_of_natDegree_lt hdegree
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, hcoeff] at h
  calc
    (∑ i : Fin (n + 1),
        R.eval (lam i) /
          (Lagrange.nodal Finset.univ lam).derivative.eval (lam i)) =
        ∑ i : Fin (n + 1),
          R.eval (lam i) * Lagrange.nodalWeight Finset.univ lam i := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [div_eq_mul_inv,
              Lagrange.nodalWeight_eq_eval_derivative_nodal
                (Finset.mem_univ i)]
    _ = 0 := by
      simpa [Lagrange.nodalWeight, div_eq_mul_inv] using h.symm

/-- A displayed monic polynomial satisfying the canonical moment equations
is the canonical monic orthogonal polynomial. -/
theorem eq_canonicalMonicPolynomial_of_monic_orthogonal
    {iota : Type*} [Fintype iota]
    {r : ℕ} (hr : 0 < r) {lam w : iota → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    {p : Polynomial ℝ} (hp : IsMonicOfDegree p r)
    (horth : ∀ j : Fin r,
      ∑ i, w i * p.eval (lam i) * lam i ^ (j : ℕ) = 0) :
    p = canonicalMonicPolynomial r lam w := by
  let a : Fin r → ℝ := fun j ↦ p.coeff j
  have heval (x : ℝ) : p.eval x = generalMonicEval r a x :=
    eval_eq_generalMonicEval_of_isMonicOfDegree hr hp x
  have haorth : ∀ j : Fin r,
      ∑ i, w i * generalMonicEval r a (lam i) * lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa only [← heval] using horth j
  have ha : a = generalMonicCoefficients r lam w :=
    generalMonicCoefficients_eq_of_orthogonal hdet haorth
  apply Polynomial.funext
  intro x
  rw [canonicalMonicPolynomial_eval, ← ha]
  exact heval x

/-! ## Embedded core phases -/

local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- The six `P`-phase core weights, with zero mass on the two external
coordinates. -/
def restartFourEmbeddedWeightP
    (d : RestartFourAlgebraicData) (q a : ℝ) : RestartFourWeight :=
  ![restartFourWeightP d q a 0,
    restartFourWeightP d q a 1,
    restartFourWeightP d q a 2,
    restartFourWeightP d q a 3,
    restartFourWeightP d q a 4,
    restartFourWeightP d q a 5,
    0, 0]

/-- The six `Q`-phase core weights, with zero mass on the two external
coordinates. -/
def restartFourEmbeddedWeightQ
    (d : RestartFourAlgebraicData) (q a : ℝ) : RestartFourWeight :=
  ![restartFourWeightQ d q a 0,
    restartFourWeightQ d q a 1,
    restartFourWeightQ d q a 2,
    restartFourWeightQ d q a 3,
    restartFourWeightQ d q a 4,
    restartFourWeightQ d q a 5,
    0, 0]

/-- The core `P`-phase formula has mass one for every recovery root. -/
theorem restartFourWeightP_sum_eq_one
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    ∑ i : Fin 6, restartFourWeightP d q a i = 1 := by
  let R : Polynomial ℝ := (X - C a) * restartFourQ q
  have hR : IsMonicOfDegree R 5 :=
    (isMonicOfDegree_X_sub_one a).mul (restartFourQ_isMonicOfDegree q)
  have hsum := sum_eval_div_nodal_derivative_eq_one
    (restartFourCoreRoot d q) hcore hR.monic hR.natDegree_eq
  simpa [R, restartFourWeightP, restartFourDelta, Lagrange.nodal,
    eval_mul, eval_sub, eval_X, eval_C] using hsum

/-- The core `Q`-phase formula has mass one for every recovery root. -/
theorem restartFourWeightQ_sum_eq_one
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    ∑ i : Fin 6, restartFourWeightQ d q a i = 1 := by
  let R : Polynomial ℝ := (X - C a) * restartFourP
  have hR : IsMonicOfDegree R 5 :=
    (isMonicOfDegree_X_sub_one a).mul restartFourP_isMonicOfDegree
  have hsum := sum_eval_div_nodal_derivative_eq_one
    (restartFourCoreRoot d q) hcore hR.monic hR.natDegree_eq
  simpa [R, restartFourWeightQ, restartFourDelta, Lagrange.nodal,
    eval_mul, eval_sub, eval_X, eval_C] using hsum

/-- Every core root satisfies the exact product identity `P(ξ) Q(ξ)=C`
once the displayed completion factorization is known. -/
theorem restartFour_coreRoot_product_eq_C
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (i : Fin 6) :
    restartFourP.eval (restartFourCoreRoot d q i) *
        (restartFourQ q).eval (restartFourCoreRoot d q i) = restartFourC := by
  let xi := restartFourCoreRoot d q i
  have hDelta : (restartFourDelta d q).eval xi = 0 := by
    rw [restartFourDelta, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [xi]
  have hroot : (restartFourFminus q).eval xi = 0 := by
    rw [hfactor, eval_mul, hDelta, mul_zero]
  rw [restartFourFminus, eval_sub, eval_mul, eval_C] at hroot
  simpa [xi] using sub_eq_zero.mp hroot

end

end ProofProject
