module

public import ProofProject.RestartFourPhaseFactorChart

@[expose] public section


/-!
# Intrinsic coordinates in the restart-four phase factor equation

This file completes the exact algebraic passage from the four phase moments
to the linearized factor identity. The quotient of `(X-a)AB` by the completion polynomial is
split at `X-a` as `(X-a)H+U`, while its linear remainder is written uniquely
as `C(X-a')` when its linear coefficient is nonzero.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The scalar normal coordinate is the quotient evaluated at the incoming
recovery root. -/
def restartFourPhaseFactorU
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  (restartFourPhaseFactorQuotient d q a A B).eval a

/-- The fixed-sheet factor coordinate is the residual quotient after
division by the incoming recovery factor. -/
def restartFourPhaseFactorH
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  restartFourPhaseFactorQuotient d q a A B /ₘ (X - C a)

/-- The scalar coefficient of the outgoing recovery factor. -/
def restartFourPhaseFactorC
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  (restartFourPhaseFactorRemainder d q a A B).coeff 1

/-- The outgoing recovery root obtained from a nonconstant linear
remainder. -/
def restartFourPhaseNextRecoveryRoot
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  -(restartFourPhaseFactorRemainder d q a A B).coeff 0 /
    restartFourPhaseFactorC d q a A B

/-- Exact splitting of the quotient into its value at `a` and a multiple of
`X-a`. -/
theorem restartFourPhaseFactorQuotient_eq_S_mul_H_add_C_U
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) :
    restartFourPhaseFactorQuotient d q a A B =
      (X - C a) * restartFourPhaseFactorH d q a A B +
        C (restartFourPhaseFactorU d q a A B) := by
  rw [restartFourPhaseFactorH, restartFourPhaseFactorU]
  have h := Polynomial.modByMonic_add_div
    (restartFourPhaseFactorQuotient d q a A B) (X - C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  simpa [add_comm] using h.symm

/-- A nonconstant polynomial of degree at most one is its linear
coefficient times the monic factor at its unique root. -/
theorem polynomial_eq_coeff_one_mul_X_sub_C_neg_coeff_zero_div
    {R : ℝ[X]} (hdegree : R.natDegree ≤ 1) (hcoeff : R.coeff 1 ≠ 0) :
    R = C (R.coeff 1) * (X - C (-(R.coeff 0) / R.coeff 1)) := by
  calc
    R = C (R.coeff 1) * X + C (R.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hdegree
    _ = C (R.coeff 1) *
        (X - C (-(R.coeff 0) / R.coeff 1)) := by
      have hscalar :
          R.coeff 1 * (-(R.coeff 0) / R.coeff 1) = -R.coeff 0 := by
        field_simp [hcoeff]
      rw [mul_sub, ← C_mul, hscalar, C_neg]
      ring

/-- The phase remainder is exactly `C(X-a')`. -/
theorem restartFourPhaseFactorRemainder_eq_C_mul_nextFactor
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hdegree :
      (restartFourPhaseFactorRemainder d q a A B).natDegree ≤ 1)
    (hC : restartFourPhaseFactorC d q a A B ≠ 0) :
    restartFourPhaseFactorRemainder d q a A B =
      C (restartFourPhaseFactorC d q a A B) *
        (X - C (restartFourPhaseNextRecoveryRoot d q a A B)) := by
  exact polynomial_eq_coeff_one_mul_X_sub_C_neg_coeff_zero_div
    hdegree hC

/-- Exact linearized factor identity at restart length four. The only hypotheses are the four
phase moments and nonvanishing of the outgoing scalar coefficient. -/
theorem restartFourPhaseFactor_coordinate_identity
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hmoment : ∀ j : Fin 4,
      ∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            A.eval (restartFourCoreRoot d q i) *
            B.eval (restartFourCoreRoot d q i) *
            restartFourCoreRoot d q i ^ (j : ℕ) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i) = 0)
    (hC : restartFourPhaseFactorC d q a A B ≠ 0) :
    restartFourPhaseFactorProduct a A B =
      restartFourDelta d q *
          ((X - C a) * restartFourPhaseFactorH d q a A B +
            C (restartFourPhaseFactorU d q a A B)) +
        C (restartFourPhaseFactorC d q a A B) *
          (X - C (restartFourPhaseNextRecoveryRoot d q a A B)) := by
  have hdegree := restartFourPhaseFactorRemainder_natDegree_le_one
    hcore hmoment
  rw [restartFourPhaseFactor_decomposition,
    restartFourPhaseFactorRemainder_eq_C_mul_nextFactor hdegree hC,
    restartFourPhaseFactorQuotient_eq_S_mul_H_add_C_U]
  ring

/-- A degree-four incoming and outgoing phase pair gives a quotient of
degree at most three. -/
theorem restartFourPhaseFactorQuotient_natDegree_le_three
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hA : A.natDegree ≤ 4) (hB : B.natDegree ≤ 4) :
    (restartFourPhaseFactorQuotient d q a A B).natDegree ≤ 3 := by
  have hS : (X - C a : ℝ[X]).natDegree ≤ 1 := by
    exact (natDegree_sub_le X (C a)).trans (max_le (by simp) (by simp))
  have hproduct : (restartFourPhaseFactorProduct a A B).natDegree ≤ 9 := by
    calc
      (restartFourPhaseFactorProduct a A B).natDegree ≤
          (X - C a : ℝ[X]).natDegree + A.natDegree + B.natDegree := by
            unfold restartFourPhaseFactorProduct
            exact (natDegree_mul_le.trans
              (Nat.add_le_add_right natDegree_mul_le B.natDegree))
      _ ≤ 1 + 4 + 4 := by omega
      _ = 9 := by norm_num
  rw [restartFourPhaseFactorQuotient,
    Polynomial.natDegree_divByMonic _
      (restartFourDelta_isMonicOfDegree d q).monic,
    (restartFourDelta_isMonicOfDegree d q).natDegree_eq]
  omega

/-- Consequently the intrinsic fixed-sheet factor has degree at most two,
as required in the linearized factor identity. -/
theorem restartFourPhaseFactorH_natDegree_le_two
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hA : A.natDegree ≤ 4) (hB : B.natDegree ≤ 4) :
    (restartFourPhaseFactorH d q a A B).natDegree ≤ 2 := by
  rw [restartFourPhaseFactorH,
    Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C a),
    Polynomial.natDegree_X_sub_C]
  have hquotient := restartFourPhaseFactorQuotient_natDegree_le_three
    (d := d) (q := q) (a := a) hA hB
  omega

end

end ProofProject
