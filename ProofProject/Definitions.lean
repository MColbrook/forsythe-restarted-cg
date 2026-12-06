module

public import Mathlib

@[expose] public section


/-!
# Definitions for the classification and algebraic Hopf certificate

This module defines exact trajectories, signed Euclidean convergence,
counterexamples, and the rational data of the algebraic Hopf certificate.
`Challenge.lean` and `Solution.lean` share these definitions.

The classification uses the predicates through `HasDiagonalForsytheCounterexample`.
-/

namespace ProofProject

noncomputable section

/-- Real vectors in the fixed coordinate basis. -/
abbrev RealVector (n : ℕ) := Fin n → ℝ

/-- Real square matrices in the fixed coordinate basis. -/
abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The Euclidean norm, written explicitly so that the theorem does not depend
on the default `Pi` norm on `Fin n → ℝ`. -/
def euclideanNorm {n : ℕ} (x : RealVector n) : ℝ :=
  Real.sqrt (dotProduct x x)

/-- Convergence in the Euclidean norm. -/
def ConvergesInEuclideanNorm {n : ℕ} (u : ℕ → RealVector n)
    (y : RealVector n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → euclideanNorm (u k - y) < ε

/-- The exact solution `x_* = A⁻¹b`. -/
def exactSolution {n : ℕ} (A : RealMatrix n) (b : RealVector n) : RealVector n :=
  (A⁻¹).mulVec b

/-- The residual `b - Ax`. -/
def residual {n : ℕ} (A : RealMatrix n) (b x : RealVector n) : RealVector n :=
  b - A.mulVec x

/-- The energy norm of the error, `‖x_* - x‖_A`. -/
def errorANorm {n : ℕ} (A : RealMatrix n) (b x : RealVector n) : ℝ :=
  let e := exactSolution A b - x
  Real.sqrt (dotProduct e (A.mulVec e))

/-- A vector in `span {r, Ar, …, Aˢ⁻¹r}`, represented by its `s`
coefficients.  For `s = 0` this is the zero vector. -/
def krylovCombination {n : ℕ} (s : ℕ) (A : RealMatrix n) (r : RealVector n)
    (c : Fin s → ℝ) : RealVector n :=
  ∑ j : Fin s, c j • ((A ^ (j : ℕ)).mulVec r)

/-- The affine Krylov space `x + K_s(A,r)`. -/
def affineKrylovSpace {n : ℕ} (s : ℕ) (A : RealMatrix n)
    (r x : RealVector n) : Set (RealVector n) :=
  {z | ∃ c : Fin s → ℝ, z = x + krylovCombination s A r c}

/-- `y` is the unique minimizer of `f` on `S`. -/
def IsUniqueMinimizerOn {X : Type*} (f : X → ℝ) (S : Set X) (y : X) : Prop :=
  y ∈ S ∧
    (∀ z ∈ S, f y ≤ f z) ∧
    ∀ z, z ∈ S → (∀ u ∈ S, f z ≤ f u) → z = y

/-- A sequence of exact restarted CG iterates. Each nonzero residual determines the next restart; subsequent iterates are unrestricted after termination. -/
def IsRestartedCGTrajectory {n : ℕ} (s : ℕ) (A : RealMatrix n)
    (b x₀ : RealVector n) (x : ℕ → RealVector n) : Prop :=
  x 0 = x₀ ∧
    ∀ k : ℕ, residual A b (x k) ≠ 0 →
      IsUniqueMinimizerOn (errorANorm A b)
        (affineKrylovSpace s A (residual A b (x k)) (x k)) (x (k + 1))

/-- Some restart-boundary residual is zero, including the exceptional case
`r₀ = 0`. -/
def Terminates {n : ℕ} (A : RealMatrix n) (b : RealVector n)
    (x : ℕ → RealVector n) : Prop :=
  ∃ K : ℕ, residual A b (x K) = 0

/-- No restart-boundary residual is zero. -/
def NeverTerminates {n : ℕ} (A : RealMatrix n) (b : RealVector n)
    (x : ℕ → RealVector n) : Prop :=
  ∀ K : ℕ, residual A b (x K) ≠ 0

/-- The signed normalized residual.  Its value at a zero residual is immaterial:
all uses either assume nontermination or take the termination branch. -/
def normalizedResidual {n : ℕ} (A : RealMatrix n) (b x : RealVector n) :
    RealVector n :=
  (euclideanNorm (residual A b x))⁻¹ • residual A b x

/-- The positive conclusion in Forsythe's conjecture at restart length `s`:
every exact real SPD problem terminates or its signed even and odd normalized
residuals converge separately to Euclidean unit vectors. -/
def ForsytheConvergenceAt (s : ℕ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (A : RealMatrix n) (b x₀ : RealVector n) (x : ℕ → RealVector n),
      A.PosDef → IsRestartedCGTrajectory s A b x₀ x →
        Terminates A b x ∨
          (NeverTerminates A b x ∧
            ∃ yₑ yₒ : RealVector n,
              euclideanNorm yₑ = 1 ∧ euclideanNorm yₒ = 1 ∧
              ConvergesInEuclideanNorm
                (fun k ↦ normalizedResidual A b (x (2 * k))) yₑ ∧
              ConvergesInEuclideanNorm
                (fun k ↦ normalizedResidual A b (x (2 * k + 1))) yₒ)

/-- An indefinite exact trajectory on a real SPD system of order `s + 4` whose even normalized residuals fail to converge. -/
def HasForsytheCounterexample (s : ℕ) : Prop :=
  ∃ (A : RealMatrix (s + 4)) (b x₀ : RealVector (s + 4))
      (x : ℕ → RealVector (s + 4)),
    A.PosDef ∧ IsRestartedCGTrajectory s A b x₀ x ∧
      NeverTerminates A b x ∧
      ¬ ∃ y : RealVector (s + 4),
        ConvergesInEuclideanNorm
          (fun k ↦ normalizedResidual A b (x (2 * k))) y

/-- A diagonal positive definite counterexample of order `s + 4`. -/
def HasDiagonalForsytheCounterexample (s : ℕ) : Prop :=
  ∃ (A : RealMatrix (s + 4)) (b x₀ : RealVector (s + 4))
      (x : ℕ → RealVector (s + 4)),
    A.IsDiag ∧ A.PosDef ∧ IsRestartedCGTrajectory s A b x₀ x ∧
      NeverTerminates A b x ∧
      ¬ ∃ y : RealVector (s + 4),
        ConvergesInEuclideanNorm
          (fun k ↦ normalizedResidual A b (x (2 * k))) y

/-! ## Algebraic certificate for the quartic Hopf crossing

Rational intervals isolate the roots, equilibrium and transverse crossing. -/

open Polynomial

/-- Exact rational constant `C` from the quartic crossing. -/
def restartFourC : ℝ := 31355365301369736 / 100000000000000000

/-- The four exact rational roots defining `P` in the quartic crossing. -/
def restartFourPRoot : Fin 4 → ℝ :=
  ![-3812196375334383 / 1000000000000000,
    -3408184613601878 / 10000000000000000,
    15054785540322202 / 10000000000000000,
    2190808973956946 / 1000000000000000]

/-- The three fixed exact rational roots in `Q_q` from the quartic crossing. -/
def restartFourQFixedRoot : Fin 3 → ℝ :=
  ![-23304189906225 / 10000000000000,
    6733921795528344 / 10000000000000000,
    4323444838404325 / 1000000000000000]

/-- The exact monic quartic `P`. -/
def restartFourP : Polynomial ℝ :=
  ∏ i : Fin 4, (X - C (restartFourPRoot i))

/-- The exact monic quartic `Q_q`. -/
def restartFourQ (q : ℝ) : Polynomial ℝ :=
  (X - C q) * ∏ i : Fin 3, (X - C (restartFourQFixedRoot i))

def restartFourFminus (q : ℝ) : Polynomial ℝ :=
  restartFourP * restartFourQ q - C restartFourC

def restartFourFplus (q : ℝ) : Polynomial ℝ :=
  restartFourP * restartFourQ q + C restartFourC

/-- Exact closed parameter interval. -/
def restartFourQInterval : Set ℝ :=
  Set.Icc (-1851888497035 / 1000000000000) (-1851888497033 / 1000000000000)

/-- Exact closed critical-root interval. -/
def restartFourAlphaInterval : Set ℝ :=
  Set.Icc (2952193 / 10000000) (29521955 / 100000000)

/-- The kept minus-sheet root indices `(1,2,4,5,7,8)` in one-based source
notation. -/
def restartFourCoreIndex : Fin 6 → Fin 8 := ![0, 1, 3, 4, 6, 7]

/-- The removed third and sixth minus-sheet roots. -/
def restartFourRemovedIndex : Fin 2 → Fin 8 := ![2, 5]

/-- The selected second and seventh plus-sheet roots. -/
def restartFourExternalIndex : Fin 2 → Fin 8 := ![1, 6]

/-- A complete strictly ordered enumeration of the eight real roots of a
monic degree-eight polynomial. -/
def IsOrderedEightRootFactorization (f : Polynomial ℝ) (r : Fin 8 → ℝ) : Prop :=
  StrictMono r ∧ f = ∏ i : Fin 8, (X - C (r i))

/-- Witness functions for the exact algebraic certificate. -/
structure RestartFourAlgebraicData where
  minusRoots : ℝ → Fin 8 → ℝ
  plusRoots : ℝ → Fin 8 → ℝ
  alpha : ℝ → ℝ
  amplitude : ℝ → Fin 2 → ℝ
  /-- Components are ordered `(B_C,B_0,B_1)`. -/
  tangent : ℝ → ℝ → Fin 2 → Fin 3 → ℝ
  qStar : ℝ
  omegaStar : ℝ

def restartFourCoreRoot (d : RestartFourAlgebraicData) (q : ℝ) (i : Fin 6) : ℝ :=
  d.minusRoots q (restartFourCoreIndex i)

def restartFourRemovedRoot (d : RestartFourAlgebraicData) (q : ℝ) (i : Fin 2) : ℝ :=
  d.minusRoots q (restartFourRemovedIndex i)

def restartFourExternalRoot (d : RestartFourAlgebraicData) (q : ℝ) (i : Fin 2) : ℝ :=
  d.plusRoots q (restartFourExternalIndex i)

/-- The exact degree-six completion factor `Δ`. -/
def restartFourDelta (d : RestartFourAlgebraicData) (q : ℝ) : Polynomial ℝ :=
  ∏ i : Fin 6, (X - C (restartFourCoreRoot d q i))

/-- The exact quadratic removed factor `H`. -/
def restartFourH (d : RestartFourAlgebraicData) (q : ℝ) : Polynomial ℝ :=
  ∏ i : Fin 2, (X - C (restartFourRemovedRoot d q i))

def restartFourWeightP (d : RestartFourAlgebraicData) (q a : ℝ) (i : Fin 6) : ℝ :=
  let ξ := restartFourCoreRoot d q i
  (ξ - a) * (restartFourQ q).eval ξ / (restartFourDelta d q).derivative.eval ξ

def restartFourWeightQ (d : RestartFourAlgebraicData) (q a : ℝ) (i : Fin 6) : ℝ :=
  let ξ := restartFourCoreRoot d q i
  (ξ - a) * restartFourP.eval ξ / (restartFourDelta d q).derivative.eval ξ

/-- The normal forcing coefficient `A_g` from the quartic crossing. -/
def restartFourNormalCoeff (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : ℝ :=
  let x := restartFourExternalRoot d q g
  4 * restartFourP.eval x / (x - a) *
    (restartFourP.eval x / restartFourP.eval a -
      (restartFourQ q).eval x / (restartFourQ q).eval a)

/-- The external linear coefficient `ℓ_g` from the quartic crossing. -/
def restartFourEll (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) : ℝ :=
  let x := restartFourExternalRoot d q g
  (-2 / restartFourC) *
    ((restartFourDelta d q).eval x - (restartFourDelta d q).eval a) / (x - a)

/-- The functional `d_h` from the quartic crossing, applied to `(B_C,B_0,B_1)`. -/
def restartFourDApply (d : RestartFourAlgebraicData) (q : ℝ)
    (h : Fin 2) (B : Fin 3 → ℝ) : ℝ :=
  let x := restartFourExternalRoot d q h
  (-2 / restartFourC) *
    ((restartFourDelta d q).eval x * (B 2 * x + B 1) + 2 * B 0)

def restartFourTangentRate (d : RestartFourAlgebraicData)
    (q a : ℝ) (h g : Fin 2) : ℝ :=
  restartFourDApply d q h (d.tangent q a g)

/-- Exact polynomial identities defining one tangent
forcing vector. Degree bounds make the quotient/remainder data unique. -/
def IsRestartFourTangentConstruction (d : RestartFourAlgebraicData)
    (q a : ℝ) (g : Fin 2) : Prop :=
  let P := restartFourP
  let Q := restartFourQ q
  let Δ := restartFourDelta d q
  let x := restartFourExternalRoot d q g
  ∃ AP BP AQ BQ UP UQ KP KQ L : Polynomial ℝ,
    Δ = AP * P + BP ∧ BP.natDegree < 4 ∧
    Δ = AQ * Q + BQ ∧ BQ.natDegree < 4 ∧
    C restartFourC * (X - C a) * UP = C (BP.eval a / P.eval a) * P - BP ∧
    C restartFourC * (X - C a) * UQ = C (BQ.eval a / Q.eval a) * Q - BQ ∧
    (X - C x) * KP = C (UP.eval x) * P - C (P.eval x) * UP ∧
    (X - C x) * KQ = C (UQ.eval x) * Q - C (Q.eval x) * UQ ∧
    (X - C a) * L = Δ - C (Δ.eval a) ∧
    d.tangent q a g 0 = 4 * (P.eval x ^ 2 + restartFourC) ∧
    let pG := C (-4 * P.eval x) * KP
    let qG := C (4 * P.eval x) * KQ
    let VH := C (d.tangent q a g 1) + C (d.tangent q a g 2) * X
    pG * Q + P * qG - C (d.tangent q a g 0) -
        C (restartFourNormalCoeff d q a g) * L = Δ * VH

def RestartFourCriticalEquations (d : RestartFourAlgebraicData)
    (q a : ℝ) (c : Fin 2 → ℝ) : Prop :=
  (∑ g : Fin 2, c g * restartFourNormalCoeff d q a g) = 0 ∧
    ∀ h : Fin 2,
      (∑ g : Fin 2, c g * restartFourTangentRate d q a h g) = 2

def restartFourKappa (d : RestartFourAlgebraicData) (q a : ℝ) : ℝ :=
  2 * (restartFourDelta d q).eval a / restartFourC

def restartFourPLinear (d : RestartFourAlgebraicData) (q : ℝ) : ℝ :=
  ∑ g : Fin 2, d.amplitude q g *
    deriv (fun a ↦ restartFourNormalCoeff d q a g) (d.alpha q)

def restartFourGLinear (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2) : ℝ :=
  ∑ g : Fin 2, d.amplitude q g *
    deriv (fun a ↦ restartFourTangentRate d q a h g) (d.alpha q)

def restartFourThetaTrace (d : RestartFourAlgebraicData) (q : ℝ) : ℝ :=
  let a := d.alpha q
  let r := d.amplitude q 0 * restartFourNormalCoeff d q a 0
  let sigma := d.amplitude q 1 * restartFourTangentRate d q a 0 1 +
    d.amplitude q 0 * restartFourTangentRate d q a 1 0
  restartFourKappa d q a * restartFourPLinear d q +
    r * (restartFourEll d q a 0 - restartFourEll d q a 1) + (2 - sigma)

def restartFourThetaConstant (d : RestartFourAlgebraicData) (q : ℝ) : ℝ :=
  let a := d.alpha q
  let r := d.amplitude q 0 * restartFourNormalCoeff d q a 0
  let sigma := d.amplitude q 1 * restartFourTangentRate d q a 0 1 +
    d.amplitude q 0 * restartFourTangentRate d q a 1 0
  restartFourKappa d q a *
    ((2 - sigma) * restartFourPLinear d q -
      r * (restartFourGLinear d q 0 - restartFourGLinear d q 1))

def restartFourThetaDiscriminant (d : RestartFourAlgebraicData) (q : ℝ) : ℝ :=
  restartFourThetaTrace d q ^ 2 - 4 * restartFourThetaConstant d q

def restartFourHopfFunctional (d : RestartFourAlgebraicData) (q : ℝ) : ℝ :=
  restartFourThetaTrace d q / 2 - restartFourThetaDiscriminant d q / 4

/-- The exact seven-dimensional scalar-field Jacobian in the coordinate order
`(a,u,B_C,B_0,B_1,φ_-,φ_+)`. -/
def restartFourScalarJacobian (d : RestartFourAlgebraicData) (q : ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  let a := d.alpha q
  let c₀ := d.amplitude q 0
  let c₁ := d.amplitude q 1
  let k := restartFourKappa d q a
  let p := restartFourPLinear d q
  let q₀ := ∑ g : Fin 2, d.amplitude q g * deriv (fun x ↦ d.tangent q x g 0) a
  let q₁ := ∑ g : Fin 2, d.amplitude q g * deriv (fun x ↦ d.tangent q x g 1) a
  let q₂ := ∑ g : Fin 2, d.amplitude q g * deriv (fun x ↦ d.tangent q x g 2) a
  let x₀ := restartFourExternalRoot d q 0
  let x₁ := restartFourExternalRoot d q 1
  let δ₀ := (restartFourDelta d q).eval x₀
  let δ₁ := (restartFourDelta d q).eval x₁
  ![![0, k, 0, 0, 0,
       0, 0],
    ![p, 1, 0, 0, 0,
       c₀ * restartFourNormalCoeff d q a 0,
       c₁ * restartFourNormalCoeff d q a 1],
    ![q₀, 0, 1, 0, 0,
       c₀ * d.tangent q a 0 0, c₁ * d.tangent q a 1 0],
    ![q₁, 0, 0, 1, 0,
       c₀ * d.tangent q a 0 1, c₁ * d.tangent q a 1 1],
    ![q₂, 0, 0, 0, 1,
       c₀ * d.tangent q a 0 2, c₁ * d.tangent q a 1 2],
    ![0, restartFourEll d q a 0, -4 / restartFourC,
       (-2 / restartFourC) * δ₀,
       (-2 / restartFourC) * δ₀ * x₀, 0, 0],
    ![0, restartFourEll d q a 1, -4 / restartFourC,
       (-2 / restartFourC) * δ₁,
       (-2 / restartFourC) * δ₁ * x₁, 0, 0]]

/-- The exact characteristic factorization. -/
def restartFourExpectedCharpoly (d : RestartFourAlgebraicData) (q : ℝ) : Polynomial ℝ :=
  let theta := X * (X - C 1)
  (X + C 1) * (X - C 1) * (X - C 2) *
    (theta ^ 2 - C (restartFourThetaTrace d q) * theta +
      C (restartFourThetaConstant d q))

/-- The minimized, self-contained numerical certificate retained for the quartic construction.
It locks exact inputs, domains, selected indices, algebraic identities,
strictness, the simple transverse Hopf point, and its visible mode. -/
def IsRestartFourAlgebraicHopfCertificate (d : RestartFourAlgebraicData) : Prop :=
  AnalyticOnNhd ℝ d.minusRoots restartFourQInterval ∧
  AnalyticOnNhd ℝ d.plusRoots restartFourQInterval ∧
  AnalyticOnNhd ℝ d.alpha restartFourQInterval ∧
  AnalyticOnNhd ℝ d.amplitude restartFourQInterval ∧
  AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ d.tangent qa.1 qa.2)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) ∧
  (∀ q ∈ restartFourQInterval,
    IsOrderedEightRootFactorization (restartFourFminus q) (d.minusRoots q) ∧
    IsOrderedEightRootFactorization (restartFourFplus q) (d.plusRoots q) ∧
    restartFourFminus q = restartFourH d q * restartFourDelta d q ∧
    d.alpha q ∈ restartFourAlphaInterval ∧
    RestartFourCriticalEquations d q (d.alpha q) (d.amplitude q) ∧
    (∀ a ∈ restartFourAlphaInterval, ∀ c : Fin 2 → ℝ,
      (∀ g, 0 < c g) → RestartFourCriticalEquations d q a c →
        a = d.alpha q ∧ c = d.amplitude q) ∧
    (∀ a ∈ restartFourAlphaInterval, ∀ g : Fin 2,
      restartFourExternalRoot d q g ≠ a ∧
      restartFourP.eval a ≠ 0 ∧ (restartFourQ q).eval a ≠ 0 ∧
      IsRestartFourTangentConstruction d q a g) ∧
    (∀ i : Fin 6,
      1 / (2 : ℝ) ^ 19 < restartFourWeightP d q (d.alpha q) i ∧
      1 / (2 : ℝ) ^ 19 < restartFourWeightQ d q (d.alpha q) i ∧
      -4 < restartFourCoreRoot d q i ∧ restartFourCoreRoot d q i < 5) ∧
    (∑ i : Fin 6, restartFourWeightP d q (d.alpha q) i) = 1 ∧
    (∑ i : Fin 6, restartFourWeightQ d q (d.alpha q) i) = 1 ∧
    1 / (2 : ℝ) ^ 15 < d.amplitude q 0 ∧
    1 / 4 < d.amplitude q 1 ∧
    (∀ g : Fin 2,
      -4 < restartFourExternalRoot d q g ∧ restartFourExternalRoot d q g < 5) ∧
    restartFourThetaDiscriminant d q < -(277 / 5 : ℝ) ∧
    (restartFourScalarJacobian d q).charpoly = restartFourExpectedCharpoly d q ∧
    10989 / 100 < deriv (restartFourHopfFunctional d) q ∧
    deriv (restartFourHopfFunctional d) q < 5541 / 50) ∧
  d.qStar ∈ restartFourQInterval ∧
  d.qStar - (-1851888497035 / 1000000000000 : ℝ) > 1 / (2 : ℝ) ^ 41 ∧
  (-1851888497033 / 1000000000000 : ℝ) - d.qStar > 1 / (2 : ℝ) ^ 41 ∧
  (∀ q ∈ restartFourQInterval,
    restartFourHopfFunctional d q = 0 ↔ q = d.qStar) ∧
  restartFourThetaTrace d d.qStar = -2 * d.omegaStar ^ 2 ∧
  restartFourThetaConstant d d.qStar =
    d.omegaStar ^ 2 * (d.omegaStar ^ 2 + 1) ∧
  93 / 25 < d.omegaStar ∧ d.omegaStar < 931 / 250 ∧
  abs
      (-deriv (restartFourHopfFunctional d) d.qStar /
        (1 + 4 * d.omegaStar ^ 2)) > 97 / 50 ∧
  (∀ u v : Fin 7 → ℝ,
    (u ≠ 0 ∨ v ≠ 0) →
    (restartFourScalarJacobian d d.qStar).mulVec u = (-d.omegaStar) • v →
    (restartFourScalarJacobian d d.qStar).mulVec v = d.omegaStar • u →
    u 0 ≠ 0 ∨ v 0 ≠ 0)

def RestartFourAlgebraicHopfCertificate : Prop :=
  ∃ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d

end

end ProofProject
