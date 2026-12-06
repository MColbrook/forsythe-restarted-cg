module

public import Mathlib

@[expose] public section


namespace RestartedCG

open Matrix

/-- The first-order linearization of z″ − z′ = D z. -/
def secondOrderLinearization {ι R : Type*} [DecidableEq ι] [CommRing R]
    (D : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 0 1 D 1

/-- The characteristic determinant in equation (neg-char), over any
commutative coefficient ring. -/
def secondOrderDeterminantStatement : Prop :=
  ∀ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (D : Matrix ι ι R) (t : R),
    (t • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) - secondOrderLinearization D).det =
      ((t * (t - 1)) • (1 : Matrix ι ι R) - D).det

/-- In the decomposition into a recovery variable and two logarithmic
variables, H is the coordinate change in equation (neg-matrix). -/
def hopfRecoveryChange (κ : ℝ) (ell : Matrix (Fin 2) (Fin 1) ℝ) :
    Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks (κ • 1) 0 ell 1

/-- The inverse of H for a nonzero recovery derivative. -/
noncomputable def hopfRecoveryChangeInv (κ : ℝ) (ell : Matrix (Fin 2) (Fin 1) ℝ) :
    Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks (κ⁻¹ • 1) 0 ((-κ⁻¹) • ell) 1

/-- The linearization of the two equation blocks at an equilibrium where Ac
vanishes. The blocks p and g are A′c and T′c respectively. -/
def hopfForceDerivative (κ : ℝ) (p : Matrix (Fin 1) (Fin 1) ℝ)
    (b : Matrix (Fin 1) (Fin 2) ℝ) (g ell : Matrix (Fin 2) (Fin 1) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks (κ • p) (κ • b) (g + ell * p) (S + ell * b)

/-- The certificate matrix in the recovery and logarithmic variables. -/
def hopfCertificateMatrix (κ : ℝ) (p : Matrix (Fin 1) (Fin 1) ℝ)
    (b : Matrix (Fin 1) (Fin 2) ℝ) (g ell : Matrix (Fin 2) (Fin 1) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks (κ • p + b * ell) b (κ • g + S * ell) S

/-- The exact similarity in (neg-matrix), once the derivative blocks have
been identified. -/
def hopfDerivativeSimilarityStatement : Prop :=
  ∀ (κ : ℝ), κ ≠ 0 →
  ∀ (p : Matrix (Fin 1) (Fin 1) ℝ) (b : Matrix (Fin 1) (Fin 2) ℝ)
    (g ell : Matrix (Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
    hopfRecoveryChange κ ell * hopfRecoveryChangeInv κ ell = 1 ∧
    hopfRecoveryChangeInv κ ell * hopfRecoveryChange κ ell = 1 ∧
    hopfForceDerivative κ p b g ell S =
      hopfRecoveryChange κ ell * hopfCertificateMatrix κ p b g ell S *
        hopfRecoveryChangeInv κ ell

open Polynomial

/-- The trace coefficient of the remaining quadratic after removing the root 2. -/
def hopfTraceCoefficient (κ : ℝ) (p : Matrix (Fin 1) (Fin 1) ℝ)
    (b : Matrix (Fin 1) (Fin 2) ℝ) (ell : Matrix (Fin 2) (Fin 1) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  κ * p 0 0 + b 0 0 * (ell 0 0 - ell 1 0) + (2 - (S 0 1 + S 1 0))

/-- The constant coefficient of the same quadratic. -/
def hopfConstantCoefficient (κ : ℝ) (p : Matrix (Fin 1) (Fin 1) ℝ)
    (b : Matrix (Fin 1) (Fin 2) ℝ) (g : Matrix (Fin 2) (Fin 1) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  κ * ((2 - (S 0 1 + S 1 0)) * p 0 0 - b 0 0 * (g 0 0 - g 1 0))

/-- At a critical equilibrium, the row balances give the degree-six
factorization for the reduced first-order ODE. Here b = A diag(c),
S = T diag(c), p = A′c, g = T′c, and θ = X(X−1). -/
def hopfReducedCharpolyStatement : Prop :=
  ∀ (κ : ℝ), κ ≠ 0 →
  ∀ (p : Matrix (Fin 1) (Fin 1) ℝ) (b : Matrix (Fin 1) (Fin 2) ℝ)
    (g ell : Matrix (Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
    b 0 0 + b 0 1 = 0 → S 0 0 + S 0 1 = 2 → S 1 0 + S 1 1 = 2 →
    (secondOrderLinearization (hopfForceDerivative κ p b g ell S)).charpoly =
      let θ : ℝ[X] := X * (X - 1)
      (X + 1) * (X - C 2) *
        (θ ^ 2 - C (hopfTraceCoefficient κ p b ell S) * θ +
          C (hopfConstantCoefficient κ p b g S))

end RestartedCG
