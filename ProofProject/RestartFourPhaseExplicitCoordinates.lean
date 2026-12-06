module

public import ProofProject.RestartFourPhaseExplicitQuotient

@[expose] public section


/-!
# Explicit intrinsic phase coordinates at restart four

The quotient cubic is split without another polynomial division. Its two
quadratic coefficients and its value at the incoming root give `H` and `U`
triangularly, while the linear coefficient of the explicit remainder is
`C`. These are exactly the four scalar coordinates in the linearized factor identity.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The quadratic coefficient of the triangular quotient. -/
def restartFourPhaseExplicitQ2
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  (restartFourPhaseFactorProduct a A B).coeff 8 -
    (restartFourDelta d q).coeff 5

/-- The linear coefficient of the triangular quotient. -/
def restartFourPhaseExplicitQ1
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  (restartFourPhaseFactorProduct a A B).coeff 7 -
    (restartFourDelta d q).coeff 5 *
      restartFourPhaseExplicitQ2 d q a A B -
    (restartFourDelta d q).coeff 4

/-- The constant coefficient of the triangular quotient. -/
def restartFourPhaseExplicitQ0
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  (restartFourPhaseFactorProduct a A B).coeff 6 -
    (restartFourDelta d q).coeff 5 *
      restartFourPhaseExplicitQ1 d q a A B -
    (restartFourDelta d q).coeff 4 *
      restartFourPhaseExplicitQ2 d q a A B -
    (restartFourDelta d q).coeff 3

/-- The explicit quadratic `H` obtained by synthetic division of the
explicit quotient cubic at the incoming recovery root. -/
def restartFourPhaseExplicitH
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  X ^ 2 + C (restartFourPhaseExplicitQ2 d q a A B + a) * X +
    C (restartFourPhaseExplicitQ1 d q a A B +
      a * (restartFourPhaseExplicitQ2 d q a A B + a))

/-- The explicit normal coordinate, equivalently the quotient evaluated at
the incoming recovery root. -/
def restartFourPhaseExplicitU
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  restartFourPhaseExplicitQ0 d q a A B +
    a * (restartFourPhaseExplicitQ1 d q a A B +
      a * (restartFourPhaseExplicitQ2 d q a A B + a))

/-- The explicit remainder after subtracting the triangular quotient. -/
def restartFourPhaseExplicitRemainder
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  restartFourPhaseFactorProduct a A B -
    restartFourDelta d q * restartFourPhaseExplicitQuotient d q a A B

/-- The scalar coefficient of the outgoing recovery factor. -/
def restartFourPhaseExplicitC
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  (restartFourPhaseExplicitRemainder d q a A B).coeff 1

/-- The four phase coordinates, ordered as `(U,C,H₀,H₁)`. -/
def restartFourPhaseExplicitCoordinates
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : Fin 4 → ℝ :=
  ![restartFourPhaseExplicitU d q a A B,
    restartFourPhaseExplicitC d q a A B,
    (restartFourPhaseExplicitH d q a A B).coeff 0,
    (restartFourPhaseExplicitH d q a A B).coeff 1]

/-- Synthetic division is an exact polynomial identity for the explicit
monic cubic. -/
theorem restartFourPhaseExplicitQuotient_split
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) :
    restartFourPhaseExplicitQuotient d q a A B =
      (X - C a) * restartFourPhaseExplicitH d q a A B +
        C (restartFourPhaseExplicitU d q a A B) := by
  unfold restartFourPhaseExplicitH restartFourPhaseExplicitU
    restartFourPhaseExplicitQ0 restartFourPhaseExplicitQ1
    restartFourPhaseExplicitQ2 restartFourPhaseExplicitQuotient
    restartFourMonicSexticTopCubic
  simp only [C_add, C_sub, C_mul, C_pow, C_neg]
  ring

theorem restartFourPhaseExplicitU_eq_eval
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) :
    restartFourPhaseExplicitU d q a A B =
      (restartFourPhaseExplicitQuotient d q a A B).eval a := by
  have hsplit := restartFourPhaseExplicitQuotient_split d q a A B
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval a) hsplit
  simpa [eval_mul, eval_sub, eval_X, eval_C] using heval.symm

/-- On the four-moment locus, the explicit remainder is the actual monic
division remainder. -/
theorem restartFourPhaseExplicitRemainder_eq_factorRemainder
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hA : IsMonicOfDegree A 4) (hB : IsMonicOfDegree B 4)
    (hremainder :
      (restartFourPhaseFactorRemainder d q a A B).natDegree ≤ 1) :
    restartFourPhaseExplicitRemainder d q a A B =
      restartFourPhaseFactorRemainder d q a A B := by
  rw [restartFourPhaseExplicitRemainder,
    restartFourPhaseExplicitQuotient_eq_factorQuotient hA hB hremainder,
    restartFourPhaseFactor_decomposition]
  ring

/-- The explicit quadratic is the actual quotient by `X-a`. -/
theorem restartFourPhaseExplicitH_eq_factorH
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hA : IsMonicOfDegree A 4) (hB : IsMonicOfDegree B 4)
    (hremainder :
      (restartFourPhaseFactorRemainder d q a A B).natDegree ≤ 1) :
    restartFourPhaseExplicitH d q a A B =
      restartFourPhaseFactorH d q a A B := by
  have hq := restartFourPhaseExplicitQuotient_eq_factorQuotient
    hA hB hremainder
  have hsplit := restartFourPhaseExplicitQuotient_split d q a A B
  have hdecomp :
      C (restartFourPhaseExplicitU d q a A B) +
          (X - C a) * restartFourPhaseExplicitH d q a A B =
        restartFourPhaseFactorQuotient d q a A B := by
    rw [← hq, hsplit]
    ring
  have hdegree :
      (C (restartFourPhaseExplicitU d q a A B) : ℝ[X]).degree <
        (X - C a : ℝ[X]).degree := by
    rw [degree_X_sub_C]
    exact degree_C_lt
  have hu := Polynomial.div_modByMonic_unique
    (restartFourPhaseExplicitH d q a A B)
    (C (restartFourPhaseExplicitU d q a A B))
    (monic_X_sub_C a) ⟨hdecomp, hdegree⟩
  rw [restartFourPhaseFactorH]
  exact hu.1.symm

/-- The four explicit scalars agree componentwise with the intrinsic
quotient/remainder definitions. -/
theorem restartFourPhaseExplicitCoordinates_eq_factorCoordinates
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hA : IsMonicOfDegree A 4) (hB : IsMonicOfDegree B 4)
    (hremainder :
      (restartFourPhaseFactorRemainder d q a A B).natDegree ≤ 1) :
    restartFourPhaseExplicitCoordinates d q a A B =
      ![restartFourPhaseFactorU d q a A B,
        restartFourPhaseFactorC d q a A B,
        (restartFourPhaseFactorH d q a A B).coeff 0,
        (restartFourPhaseFactorH d q a A B).coeff 1] := by
  have hq := restartFourPhaseExplicitQuotient_eq_factorQuotient
    hA hB hremainder
  have hR := restartFourPhaseExplicitRemainder_eq_factorRemainder
    hA hB hremainder
  have hH := restartFourPhaseExplicitH_eq_factorH hA hB hremainder
  funext j
  fin_cases j <;>
    simp [restartFourPhaseExplicitCoordinates, restartFourPhaseFactorU,
      restartFourPhaseExplicitC, restartFourPhaseFactorC,
      restartFourPhaseExplicitU_eq_eval, hq, hR, hH]

end

end ProofProject
