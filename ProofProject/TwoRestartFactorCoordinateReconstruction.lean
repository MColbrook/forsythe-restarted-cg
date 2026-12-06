module

public import ProofProject.TwoRestartNonlinearCoefficientChart

@[expose] public section


/-!
# Degree-uniform factor-coordinate reconstruction for two-restart expansion

This module treats the polynomial-algebra part of the nonlinear
coordinate chart. The `r` intrinsic coordinates are ordered as
`(U,C,H₀,…,H_{r-3})`. Together with the recovery root they reconstruct the
entire product `(X-a) A B`; no choice or global totalization is used.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The intrinsic factor-coordinate state, with coordinates ordered as
`(a,U,C,H₀,…,H_{r-3})`. -/
abbrev TwoRestartPhaseFactorState (r : ℕ) :=
  ℝ × (Fin r → ℝ)

/-- The degree-`2r+1` phase product before division by the core factor. -/
def twoRestartPhaseFactorProduct
    (a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  (X - C a) * A * B

/-- Quotient of the phase product by the monic core factor. -/
def twoRestartPhaseFactorQuotient
    (Delta : ℝ[X]) (a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  twoRestartPhaseFactorProduct a A B /ₘ Delta

/-- Remainder of the phase product modulo the monic core factor. -/
def twoRestartPhaseFactorRemainder
    (Delta : ℝ[X]) (a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  twoRestartPhaseFactorProduct a A B %ₘ Delta

/-- The quotient split once more by the recovery factor `X-a`. -/
def twoRestartPhaseFactorH
    (Delta : ℝ[X]) (a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  twoRestartPhaseFactorQuotient Delta a A B /ₘ (X - C a)

/-- The intrinsic normal coordinate, namely the quotient evaluated at `a`. -/
def twoRestartPhaseFactorU
    (Delta : ℝ[X]) (a : ℝ) (A B : ℝ[X]) : ℝ :=
  (twoRestartPhaseFactorQuotient Delta a A B).eval a

/-- The scalar coefficient of the degree-at-most-one remainder. -/
def twoRestartPhaseFactorC
    (Delta : ℝ[X]) (a : ℝ) (A B : ℝ[X]) : ℝ :=
  (twoRestartPhaseFactorRemainder Delta a A B).coeff 1

/-- Pack the exact factor coordinates in the order `(U,C,H₀,…,H_{r-3})`. -/
def twoRestartPhaseFactorCoordinates
    {r : ℕ} (hr : 2 ≤ r) (Delta : ℝ[X])
    (a : ℝ) (A B : ℝ[X]) : Fin r → ℝ :=
  fun j ↦
    if j.1 = 0 then twoRestartPhaseFactorU Delta a A B
    else if j.1 = 1 then twoRestartPhaseFactorC Delta a A B
    else (twoRestartPhaseFactorH Delta a A B).coeff (j.1 - 2)

/-- Recover the monic `H` polynomial from the tail of a factor state. -/
def twoRestartPhaseFactorStateH
    {r : ℕ} (hr : 2 ≤ r)
    (y : TwoRestartPhaseFactorState r) : ℝ[X] :=
  generalMonicPolynomial (r - 2)
    (fun j : Fin (r - 2) ↦ y.2 ⟨(j : ℕ) + 2, by omega⟩)

/-- Reconstruct the entire factor product from `(a,U,C,H)`.  The constant
coefficient of the linear remainder is forced by evaluation at `a`. -/
def twoRestartPhaseFactorCoordinateReconstruction
    {r : ℕ} (hr : 2 ≤ r) (Delta : ℝ[X])
    (y : TwoRestartPhaseFactorState r) : ℝ[X] :=
  let a := y.1
  let U := y.2 ⟨0, by omega⟩
  let c := y.2 ⟨1, by omega⟩
  let H := twoRestartPhaseFactorStateH hr y
  Delta * ((X - C a) * H + C U) +
    C c * X + C (-(Delta.eval a) * U - a * c)

@[simp] theorem twoRestartPhaseFactorCoordinates_zero
    {r : ℕ} (hr : 2 ≤ r) (Delta : ℝ[X])
    (a : ℝ) (A B : ℝ[X]) :
    twoRestartPhaseFactorCoordinates hr Delta a A B ⟨0, by omega⟩ =
      twoRestartPhaseFactorU Delta a A B := by
  simp [twoRestartPhaseFactorCoordinates]

@[simp] theorem twoRestartPhaseFactorCoordinates_one
    {r : ℕ} (hr : 2 ≤ r) (Delta : ℝ[X])
    (a : ℝ) (A B : ℝ[X]) :
    twoRestartPhaseFactorCoordinates hr Delta a A B ⟨1, by omega⟩ =
      twoRestartPhaseFactorC Delta a A B := by
  simp [twoRestartPhaseFactorCoordinates]

@[simp] theorem twoRestartPhaseFactorCoordinates_tail
    {r : ℕ} (hr : 2 ≤ r) (Delta : ℝ[X])
    (a : ℝ) (A B : ℝ[X]) (j : Fin (r - 2)) :
    twoRestartPhaseFactorCoordinates hr Delta a A B
      ⟨(j : ℕ) + 2, by omega⟩ =
      (twoRestartPhaseFactorH Delta a A B).coeff (j : ℕ) := by
  simp [twoRestartPhaseFactorCoordinates]

/-- Polynomial division by `X-a` gives the exact triangular quotient split. -/
theorem twoRestartPhaseFactorQuotient_split
    (Delta : ℝ[X]) (a : ℝ) (A B : ℝ[X]) :
    twoRestartPhaseFactorQuotient Delta a A B =
      (X - C a) * twoRestartPhaseFactorH Delta a A B +
        C (twoRestartPhaseFactorU Delta a A B) := by
  unfold twoRestartPhaseFactorH twoRestartPhaseFactorU
  have h := modByMonic_add_div
    (twoRestartPhaseFactorQuotient Delta a A B) (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  simpa [add_comm] using h.symm

/-- The coordinate tail reconstructs the actual quotient factor whenever
that factor is monic of the expected degree. -/
theorem twoRestartPhaseFactorStateH_coordinates
    {r : ℕ} (hr : 4 ≤ r) (Delta : ℝ[X])
    (a : ℝ) (A B : ℝ[X])
    (hH : IsMonicOfDegree
      (twoRestartPhaseFactorH Delta a A B) (r - 2)) :
    twoRestartPhaseFactorStateH (by omega : 2 ≤ r)
        (a, twoRestartPhaseFactorCoordinates
          (by omega : 2 ≤ r) Delta a A B) =
      twoRestartPhaseFactorH Delta a A B := by
  unfold twoRestartPhaseFactorStateH
  rw [show (fun j : Fin (r - 2) ↦
      (twoRestartPhaseFactorCoordinates
        (by omega : 2 ≤ r) Delta a A B)
        ⟨(j : ℕ) + 2, by omega⟩) =
      fun j : Fin (r - 2) ↦
        (twoRestartPhaseFactorH Delta a A B).coeff (j : ℕ) by
    funext j
    exact twoRestartPhaseFactorCoordinates_tail
      (by omega : 2 ≤ r) Delta a A B j]
  exact twoRestart_generalMonicPolynomial_lowerCoefficients_eq
    (by omega) hH

/-- The monic division decomposition for the phase product. -/
theorem twoRestartPhaseFactor_decomposition
    {Delta : ℝ[X]} (hDelta : Delta.Monic)
    (a : ℝ) (A B : ℝ[X]) :
    twoRestartPhaseFactorProduct a A B =
      Delta * twoRestartPhaseFactorQuotient Delta a A B +
        twoRestartPhaseFactorRemainder Delta a A B := by
  unfold twoRestartPhaseFactorQuotient
    twoRestartPhaseFactorRemainder
  simpa [add_comm] using (modByMonic_add_div
    (twoRestartPhaseFactorProduct a A B) Delta).symm

/-- On the degree-one remainder locus, the intrinsic coordinates reconstruct
the complete nonlinear factor product exactly. -/
theorem twoRestartPhaseFactorCoordinateReconstruction_exact
    {r : ℕ} (hr : 4 ≤ r) {Delta : ℝ[X]}
    (hDelta : Delta.Monic) (a : ℝ) (A B : ℝ[X])
    (hrem :
      (twoRestartPhaseFactorRemainder Delta a A B).natDegree ≤ 1)
    (hH : IsMonicOfDegree
      (twoRestartPhaseFactorH Delta a A B) (r - 2)) :
    twoRestartPhaseFactorCoordinateReconstruction
        (by omega : 2 ≤ r) Delta
        (a, twoRestartPhaseFactorCoordinates
          (by omega : 2 ≤ r) Delta a A B) =
      twoRestartPhaseFactorProduct a A B := by
  let R := twoRestartPhaseFactorRemainder Delta a A B
  let Q := twoRestartPhaseFactorQuotient Delta a A B
  let U := twoRestartPhaseFactorU Delta a A B
  let c := twoRestartPhaseFactorC Delta a A B
  have hRform : R = C c * X + C (R.coeff 0) := by
    exact Polynomial.eq_X_add_C_of_natDegree_le_one hrem
  have hReval : R.eval a = -(Delta.eval a) * U := by
    have hdecomp := twoRestartPhaseFactor_decomposition hDelta a A B
    have heval := congrArg (fun p : ℝ[X] ↦ p.eval a) hdecomp
    simp only [twoRestartPhaseFactorProduct, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul] at heval
    change 0 = Delta.eval a * U + R.eval a at heval
    linarith
  have hRzero : R.coeff 0 = -(Delta.eval a) * U - a * c := by
    have hevalForm := congrArg (fun p : ℝ[X] ↦ p.eval a) hRform
    simp only [eval_add, eval_mul, eval_C, eval_X] at hevalForm
    rw [hReval] at hevalForm
    linarith
  have hsplit := twoRestartPhaseFactorQuotient_split Delta a A B
  have hHrec := twoRestartPhaseFactorStateH_coordinates
    hr Delta a A B hH
  rw [twoRestartPhaseFactorCoordinateReconstruction]
  simp only [twoRestartPhaseFactorCoordinates_zero,
    twoRestartPhaseFactorCoordinates_one]
  rw [hHrec]
  rw [twoRestartPhaseFactor_decomposition hDelta a A B]
  change Delta * ((X - C a) * _ + C U) +
      C c * X + C (-(Delta.eval a) * U - a * c) =
    Delta * Q + R
  rw [← hsplit, hRform, hRzero]
  ring

end

end ProofProject
