module
public import Mathlib

/-! # Real positive definite matrices and minimum residual polynomials

The matrix iterations minimise the Euclidean residual norm or the energy norm of the error on
an affine Krylov space. The corresponding spectral measures have finite support.
-/
@[expose] public section
noncomputable section
open scoped BigOperators MatrixOrder
open Polynomial Filter

namespace ForsytheKrylov.HermitianContract

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def length {n : ℕ} (v : Vec n) := Real.sqrt (dotProduct v v)
def res {n : ℕ} (A : Mat n) (b x : Vec n) := b - A.mulVec x
def errorLength {n : ℕ} (A : Mat n) (b x : Vec n) :=
  let e := (A⁻¹).mulVec b - x
  Real.sqrt (dotProduct e (A.mulVec e))
def space {n : ℕ} (s : ℕ) (A : Mat n) (r x : Vec n) : Set (Vec n) :=
  {z | ∃ c : Fin s → ℝ, z = x + ∑ j : Fin s, c j • (A^(j:ℕ)).mulVec r}
def minimum {n : ℕ} (f : Vec n → ℝ) (V : Set (Vec n)) (y : Vec n) : Prop :=
  y ∈ V ∧ (∀ z ∈ V, f y ≤ f z) ∧ ∀ z, z ∈ V → (∀ u ∈ V, f z ≤ f u) → z = y
def run {n : ℕ} (s : ℕ) (A : Mat n) (b x₀ : Vec n) (x : ℕ → Vec n)
    (f : Vec n → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ k, res A b (x k) ≠ 0 →
    minimum f (space s A (res A b (x k)) (x k)) (x (k+1))
def convergence {n : ℕ} (v : ℕ → Vec n) (y : Vec n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → length (v k-y) < ε
def directions {n : ℕ} (A : Mat n) (b : Vec n) (x : ℕ → Vec n) (k : ℕ) :=
  (length (res A b (x k)))⁻¹ • res A b (x k)

/-- The same SPD matrix of the prescribed order can serve all three
methods. GMRES and MINRES both minimize the Euclidean residual norm on
this Krylov space for a real SPD matrix. -/
def PositiveWitness : Prop :=
  ∀ s n : ℕ, 4 ≤ s → s+4 ≤ n → ∃ A : Mat n, A.IsDiag ∧ A.PosDef ∧
    ∀ euclidean : Bool, ∃ (b x₀ : Vec n) (x : ℕ → Vec n),
      run s A b x₀ x (if euclidean then (fun v ↦ length (res A b v)) else errorLength A b) ∧
      (∀ k, res A b (x k) ≠ 0) ∧
      ¬ ∃ y, convergence (fun k ↦ directions A b x (2*k)) y

/-- Conjugacy and equality of objectives for every real SPD matrix. -/
def SquareRootChange : Prop :=
  ∀ (n s : ℕ) (A : Mat n), A.PosDef → ∀ (b x₀ : Vec n) (x : ℕ → Vec n),
    let B := CFC.sqrt A
    (∀ v, errorLength A (B.mulVec b) (B.mulVec v) = length (res A b v)) ∧
    ((run s A (B.mulVec b) (B.mulVec x₀) (fun k ↦ B.mulVec (x k)) (errorLength A (B.mulVec b))) ↔
      run s A b x₀ x (fun v ↦ length (res A b v))) ∧
    ∀ k, res A (B.mulVec b) (B.mulVec (x k)) = B.mulVec (res A b (x k))

/-- The already classified lengths two and three apply to all three
real SPD methods, in every positive dimension. -/
def SmallPositive : Prop :=
  ∀ (s n : ℕ), s = 2 ∨ s = 3 → 1 ≤ n → ∀ (A : Mat n), A.PosDef →
    ∀ (euclidean : Bool) (b x₀ : Vec n) (x : ℕ → Vec n),
    run s A b x₀ x (if euclidean then (fun v ↦ length (res A b v)) else errorLength A b) →
    (∃ k, res A b (x k) = 0) ∨ ((∀ k, res A b (x k) ≠ 0) ∧ ∃ ye yo,
      length ye = 1 ∧ length yo = 1 ∧
      convergence (fun k ↦ directions A b x (2*k)) ye ∧
      convergence (fun k ↦ directions A b x (2*k+1)) yo)

def admissible (s : ℕ) (p : ℝ[X]) := p.eval 0 = 1 ∧ p.natDegree ≤ s
def energy {ι : Type} [Fintype ι] (x w : ι → ℝ) (p : ℝ[X]) := ∑ i, w i * p.eval (x i)^2
def minimizes {ι : Type} [Fintype ι] (s : ℕ) (x w : ι → ℝ) (p : ℝ[X]) : Prop :=
  admissible s p ∧ ∀ q, admissible s q → energy x w p ≤ energy x w q

def GradeTermination : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x w : ι → ℝ) (p : ℝ[X]) (S : Finset ℝ),
    (∀ i, 0 ≤ w i) → (∀ t ∈ S, t ≠ 0) → (∀ i, w i ≠ 0 → x i ∈ S) →
    S.card ≤ s → minimizes s x w p → energy x w p = 0

def QuadraticBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x w : ι → ℝ) (p : ℝ[X]) (a b : ℝ),
    2 ≤ s → 0 < a → a ≤ b → (∀ i, a ≤ |x i| ∧ |x i| ≤ b) →
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → minimizes s x w p →
    energy x w p ≤ ((b^2-a^2)/(b^2+a^2))^2 ∧ ((b^2-a^2)/(b^2+a^2))^2 < 1

def Moments : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x w : ι → ℝ) (p q : ℝ[X]),
    (∑ i, w i) = 1 → minimizes s x w p → admissible s q → energy x w p ≠ 0 →
    let H := energy x w p
    let H' := energy x (fun i ↦ w i * p.eval (x i)^2 / H) q
    let Q := fun i ↦ p.eval (x i) * q.eval (x i)
    (∑ i, w i * Q i) = H ∧ (∑ i, w i * Q i^2) = H*H' ∧
      (∑ i, w i * (Q i-H')^2) = H'*(H'-H)

def EnergyLimit : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x : ι → ℝ) (w : ℕ → ι → ℝ) (p : ℕ → ℝ[X]),
    (∀ k i, 0 ≤ w k i) → (∀ k, (∑ i, w k i) = 1) →
    (∀ k, minimizes s x (w k) (p k)) →
    let H := fun k ↦ energy x (w k) (p k)
    (∀ k, 0 < H k) → (∀ k i, w (k+1) i = w k i * (p k).eval (x i)^2 / H k) →
    Monotone H ∧ ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ Tendsto H atTop (nhds h)

def LimitingGrade : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x : ι → ℝ) (w : ℕ → ι → ℝ) (p : ℕ → ℝ[X])
    (ν : ι → ℝ) (seq : ℕ → ℕ) (c : ℝ) (S : Finset ℝ),
    0 < c → (∀ k, c ≤ energy x (w k) (p k)) → (∀ k, minimizes s x (w k) (p k)) →
    (∀ i, Tendsto (fun j ↦ w (seq j) i) atTop (nhds (ν i))) →
    (∀ t ∈ S, t ≠ 0) → (∀ i, ν i ≠ 0 → x i ∈ S) → s+1 ≤ S.card

/-- The residual-polynomial lemma in the section on initial grade, in its
finite real spectral coordinates. The norm uses all coefficients through
degree 2s, including zeros. -/
def ResidualPolynomialLimits : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x : ι → ℝ) (w : ℕ → ι → ℝ) (p : ℕ → ℝ[X]),
    Function.Injective x → (∀ i, x i ≠ 0) → (∀ k i, 0 ≤ w k i) →
    (∀ k, (∑ i, w k i) = 1) → (∀ k, minimizes s x (w k) (p k)) →
    let H := fun k ↦ energy x (w k) (p k)
    let q := fun k ↦ p k*p (k+1)
    let normCoeffs := fun F : ℝ[X] ↦ Real.sqrt (∑ j ∈ Finset.range (2*s+1), F.coeff j ^ 2)
    (∀ k, 0 < H k) → (∀ k i, w (k+1) i = w k i * (p k).eval (x i)^2 / H k) →
    ∃ (h C : ℝ) (Pe Po : ℝ[X]), 0 < h ∧ h ≤ 1 ∧ (2 ≤ s → h < 1) ∧
      Monotone H ∧ Tendsto H atTop (nhds h) ∧ 0 < C ∧
      admissible s Pe ∧ admissible s Po ∧
      (∀ j, Tendsto (fun k ↦ (p (2*k)).coeff j) atTop (nhds (Pe.coeff j))) ∧
      (∀ j, Tendsto (fun k ↦ (p (2*k+1)).coeff j) atTop (nhds (Po.coeff j))) ∧
      (∀ k, normCoeffs (p (k+2)-p k) + normCoeffs (q (k+1)-q k) ≤ C*(H (k+1)-H k)) ∧
      (∀ k, normCoeffs (q k-Pe*Po) ≤ C*(h-H k)) ∧
      ∀ (W : ι → ℝ) (seq : ℕ → ℕ), Tendsto seq atTop atTop →
        Tendsto (w ∘ seq) atTop (nhds W) →
        let J := (Finset.univ.filter (fun i ↦ 0 < W i)).image x
        (∀ t ∈ J, (Pe*Po).eval t = h) ∧ s+1 ≤ J.card ∧ (h < 1 → J.card ≤ 2*s)

end ForsytheKrylov.HermitianContract
