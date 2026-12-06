module

public import ProofProject.RestartFourPhaseCoefficientWeight
public import ProofProject.RestartFourTangentAlgebra

@[expose] public section


/-!
# Factor coordinates for the restart-four phase chart

A polynomial of degree below six whose four Lagrange moments vanish
has degree at most one. Applied to the remainder of `(X-a) * A * B`
modulo the six-node completion polynomial, this identifies the next recovery factor.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- On six distinct nodes, the derivative-denominator sum reads the degree
five coefficient of every polynomial of degree at most five. -/
theorem sixNode_sum_eval_div_nodal_derivative_eq_coeff_five
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {R : ℝ[X]} (hdegree : R.natDegree ≤ 5) :
    (∑ i : Fin 6,
      R.eval (lam i) /
        (Lagrange.nodal Finset.univ lam).derivative.eval (lam i)) =
      R.coeff 5 := by
  classical
  have hdegree' : R.degree <
      ((Finset.univ : Finset (Fin 6)).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by
      exact_mod_cast hdegree.trans_lt (Nat.lt_succ_self 5))
  have h := Lagrange.coeff_eq_sum
    (s := (Finset.univ : Finset (Fin 6)))
    (v := lam) hlam.injOn hdegree'
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc
    (∑ i : Fin 6,
        R.eval (lam i) /
          (Lagrange.nodal Finset.univ lam).derivative.eval (lam i)) =
        ∑ i : Fin 6,
          R.eval (lam i) * Lagrange.nodalWeight Finset.univ lam i := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [div_eq_mul_inv,
              Lagrange.nodalWeight_eq_eval_derivative_nodal
                (Finset.mem_univ i)]
    _ = R.coeff 5 := by
      simpa [Lagrange.nodalWeight, div_eq_mul_inv,
        Finset.prod_inv_distrib] using h.symm

private theorem natDegree_le_of_succ_le_of_coeff_succ_eq_zero
    {R : ℝ[X]} {n : ℕ} (hdegree : R.natDegree ≤ n + 1)
    (hcoeff : R.coeff (n + 1) = 0) :
    R.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  by_cases htop : N = n + 1
  · simpa [htop] using hcoeff
  · apply coeff_eq_zero_of_natDegree_lt
    exact hdegree.trans_lt (by omega)

/-- Four vanishing nodal moments remove the four highest possible
coefficients of a six-node interpolation remainder. -/
theorem natDegree_le_one_of_sixNode_nodal_moments
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {R : ℝ[X]} (hdegree : R.natDegree ≤ 5)
    (hmoment : ∀ j : Fin 4,
      ∑ i : Fin 6,
        R.eval (lam i) * lam i ^ (j : ℕ) /
          (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) = 0) :
    R.natDegree ≤ 1 := by
  have hcoeff5 : R.coeff 5 = 0 := by
    calc
      R.coeff 5 =
          ∑ i : Fin 6,
            R.eval (lam i) /
              (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) :=
        (sixNode_sum_eval_div_nodal_derivative_eq_coeff_five
          lam hlam hdegree).symm
      _ = 0 := by simpa using hmoment (0 : Fin 4)
  have hdegree4 : R.natDegree ≤ 4 :=
    natDegree_le_of_succ_le_of_coeff_succ_eq_zero hdegree hcoeff5
  have hRXdegree : (R * X).natDegree ≤ 5 := by
    calc
      (R * X).natDegree ≤ R.natDegree + X.natDegree := natDegree_mul_le
      _ ≤ 4 + 1 := Nat.add_le_add hdegree4 (by simp)
      _ = 5 := by norm_num
  have hcoeff4 : R.coeff 4 = 0 := by
    have htop : (R * X).coeff 5 = 0 := by
      calc
        (R * X).coeff 5 =
            ∑ i : Fin 6,
              (R * X).eval (lam i) /
                (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) :=
          (sixNode_sum_eval_div_nodal_derivative_eq_coeff_five
            lam hlam hRXdegree).symm
        _ = 0 := by
          simpa [eval_mul] using hmoment (1 : Fin 4)
    simpa using htop
  have hdegree3 : R.natDegree ≤ 3 :=
    natDegree_le_of_succ_le_of_coeff_succ_eq_zero hdegree4 hcoeff4
  have hRX2degree : (R * X ^ 2).natDegree ≤ 5 := by
    calc
      (R * X ^ 2).natDegree ≤ R.natDegree + (X ^ 2).natDegree :=
        natDegree_mul_le
      _ ≤ 3 + 2 := Nat.add_le_add hdegree3 (by simp)
      _ = 5 := by norm_num
  have hcoeff3 : R.coeff 3 = 0 := by
    have htop : (R * X ^ 2).coeff 5 = 0 := by
      calc
        (R * X ^ 2).coeff 5 =
            ∑ i : Fin 6,
              (R * X ^ 2).eval (lam i) /
                (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) :=
          (sixNode_sum_eval_div_nodal_derivative_eq_coeff_five
            lam hlam hRX2degree).symm
        _ = 0 := by
          simpa [eval_mul] using hmoment (2 : Fin 4)
    rw [show 5 = 3 + 2 by norm_num, coeff_mul_X_pow] at htop
    exact htop
  have hdegree2 : R.natDegree ≤ 2 :=
    natDegree_le_of_succ_le_of_coeff_succ_eq_zero hdegree3 hcoeff3
  have hRX3degree : (R * X ^ 3).natDegree ≤ 5 := by
    calc
      (R * X ^ 3).natDegree ≤ R.natDegree + (X ^ 3).natDegree :=
        natDegree_mul_le
      _ ≤ 2 + 3 := Nat.add_le_add hdegree2 (by simp)
      _ = 5 := by norm_num
  have hcoeff2 : R.coeff 2 = 0 := by
    have htop : (R * X ^ 3).coeff 5 = 0 := by
      calc
        (R * X ^ 3).coeff 5 =
            ∑ i : Fin 6,
              (R * X ^ 3).eval (lam i) /
                (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) :=
          (sixNode_sum_eval_div_nodal_derivative_eq_coeff_five
            lam hlam hRX3degree).symm
        _ = 0 := by
          simpa [eval_mul] using hmoment (3 : Fin 4)
    rw [show 5 = 2 + 3 by norm_num, coeff_mul_X_pow] at htop
    exact htop
  exact natDegree_le_of_succ_le_of_coeff_succ_eq_zero hdegree2 hcoeff2

/-- The phase product occurring in the linearized factor identity. -/
def restartFourPhaseFactorProduct
    (a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  (X - C a) * A * B

/-- Quotient by the six-node completion polynomial. -/
def restartFourPhaseFactorQuotient
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  restartFourPhaseFactorProduct a A B /ₘ restartFourDelta d q

/-- Remainder by the six-node completion polynomial. -/
def restartFourPhaseFactorRemainder
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  restartFourPhaseFactorProduct a A B %ₘ restartFourDelta d q

/-- The exact quotient/remainder decomposition for the return map. -/
theorem restartFourPhaseFactor_decomposition
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) :
    restartFourPhaseFactorProduct a A B =
      restartFourPhaseFactorRemainder d q a A B +
        restartFourDelta d q * restartFourPhaseFactorQuotient d q a A B := by
  simpa [restartFourPhaseFactorRemainder,
    restartFourPhaseFactorQuotient] using
      (Polynomial.modByMonic_add_div
        (restartFourPhaseFactorProduct a A B) (restartFourDelta d q)).symm

/-- If the four phase orthogonality moments vanish, the factor remainder is
linear, exactly. -/
theorem restartFourPhaseFactorRemainder_natDegree_le_one
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hmoment : ∀ j : Fin 4,
      ∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            A.eval (restartFourCoreRoot d q i) *
            B.eval (restartFourCoreRoot d q i) *
            restartFourCoreRoot d q i ^ (j : ℕ) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i) = 0) :
    (restartFourPhaseFactorRemainder d q a A B).natDegree ≤ 1 := by
  let D := restartFourDelta d q
  let F := restartFourPhaseFactorProduct a A B
  let R := restartFourPhaseFactorRemainder d q a A B
  have hD := restartFourDelta_isMonicOfDegree d q
  have hRdegree : R.natDegree ≤ 5 := by
    have hDne : restartFourDelta d q ≠ 1 := by
      intro heq
      have hdegree := hD.natDegree_eq
      rw [heq] at hdegree
      norm_num at hdegree
    have hdegree := Polynomial.natDegree_modByMonic_lt
      (restartFourPhaseFactorProduct a A B) hD.monic hDne
    rw [hD.natDegree_eq] at hdegree
    dsimp only [R, restartFourPhaseFactorRemainder]
    omega
  apply natDegree_le_one_of_sixNode_nodal_moments
    (restartFourCoreRoot d q) hcore hRdegree
  intro j
  have hroot (i : Fin 6) : D.eval (restartFourCoreRoot d q i) = 0 := by
    simpa [D] using restartFourDelta_eval_coreRoot d q i
  have hremEval (i : Fin 6) :
      R.eval (restartFourCoreRoot d q i) =
        F.eval (restartFourCoreRoot d q i) := by
    dsimp only [R, restartFourPhaseFactorRemainder]
    exact Polynomial.eval₂_modByMonic_eq_self_of_root
      (f := RingHom.id ℝ) (p := F) (q := D) (hroot i)
  rw [show (∑ i : Fin 6,
      R.eval (restartFourCoreRoot d q i) *
          restartFourCoreRoot d q i ^ (j : ℕ) /
        (Lagrange.nodal Finset.univ (restartFourCoreRoot d q)).derivative.eval
          (restartFourCoreRoot d q i)) =
      ∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            A.eval (restartFourCoreRoot d q i) *
            B.eval (restartFourCoreRoot d q i) *
            restartFourCoreRoot d q i ^ (j : ℕ) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i) by
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hremEval i]
    simp [F, restartFourPhaseFactorProduct, restartFourDelta,
      Lagrange.nodal]
    ]
  exact hmoment j

end

end ProofProject
