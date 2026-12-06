module

public import Mathlib

/-!
# A sharp classification for restarted conjugate gradients

The statements concern restarted Krylov methods on real and complex systems,
Euclidean-normalized residuals, and exact orbits near periodic solutions.
-/

@[expose] public section

namespace ForsythePalomar

noncomputable section

/-- A real vector in the coordinate basis in dimension n. -/
abbrev RealVector (n : ℕ) := Fin n → ℝ
/-- A real square matrix of order n. -/
abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The Euclidean norm in the coordinate basis. -/
def euclideanNorm {n : ℕ} (x : RealVector n) : ℝ :=
  Real.sqrt (dotProduct x x)

/-- Sequential convergence in the Euclidean norm. -/
def ConvergesInEuclideanNorm {n : ℕ} (u : ℕ → RealVector n)
    (y : RealVector n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → euclideanNorm (u k - y) < ε

/-- The solution obtained from the matrix inverse for a positive definite system. -/
def exactSolution {n : ℕ} (A : RealMatrix n) (b : RealVector n) : RealVector n :=
  (A⁻¹).mulVec b

/-- The residual of the linear system at the given iterate. -/
def residual {n : ℕ} (A : RealMatrix n) (b x : RealVector n) : RealVector n :=
  b - A.mulVec x

/-- The energy norm of the error relative to the exact solution. -/
def errorANorm {n : ℕ} (A : RealMatrix n) (b x : RealVector n) : ℝ :=
  let e := exactSolution A b - x
  Real.sqrt (dotProduct e (A.mulVec e))

/-- The affine space through the current iterate in the first `s` Krylov directions. -/
def affineKrylovSpace {n : ℕ} (s : ℕ) (A : RealMatrix n)
    (r x : RealVector n) : Set (RealVector n) :=
  {z | ∃ c : Fin s → ℝ, z = x + ∑ j : Fin s, c j • ((A ^ (j : ℕ)).mulVec r)}

/-- Membership, minimality, and uniqueness of a minimizer on a set. -/
def IsUniqueMinimizerOn {X : Type*} (f : X → ℝ) (S : Set X) (y : X) : Prop :=
  y ∈ S ∧
    (∀ z ∈ S, f y ≤ f z) ∧
    ∀ z, z ∈ S → (∀ u ∈ S, f z ≤ f u) → z = y

/-- Each step minimizes the energy norm over the current affine Krylov space
whenever the current residual is nonzero. -/
def IsRestartedCGTrajectory {n : ℕ} (s : ℕ) (A : RealMatrix n)
    (b x₀ : RealVector n) (x : ℕ → RealVector n) : Prop :=
  x 0 = x₀ ∧
    ∀ k : ℕ, residual A b (x k) ≠ 0 →
      IsUniqueMinimizerOn (errorANorm A b)
        (affineKrylovSpace s A (residual A b (x k)) (x k)) (x (k + 1))

/-- Some iterate has zero residual. -/
def Terminates {n : ℕ} (A : RealMatrix n) (b : RealVector n)
    (x : ℕ → RealVector n) : Prop :=
  ∃ K : ℕ, residual A b (x K) = 0

/-- Every iterate has nonzero residual. -/
def NeverTerminates {n : ℕ} (A : RealMatrix n) (b : RealVector n)
    (x : ℕ → RealVector n) : Prop :=
  ∀ K : ℕ, residual A b (x K) ≠ 0

/-- The signed residual divided by its Euclidean norm. -/
def normalizedResidual {n : ℕ} (A : RealMatrix n) (b x : RealVector n) : RealVector n :=
  (euclideanNorm (residual A b x))⁻¹ • residual A b x

/-- The termination or parity convergence conclusion at a fixed restart length. -/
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

/-- A positive diagonal system of order s + 4 with no even residual-direction limit. -/
def HasDiagonalForsytheCounterexample (s : ℕ) : Prop :=
  ∃ (A : RealMatrix (s + 4)) (b x₀ : RealVector (s + 4))
      (x : ℕ → RealVector (s + 4)),
    A.IsDiag ∧ A.PosDef ∧ IsRestartedCGTrajectory s A b x₀ x ∧
      NeverTerminates A b x ∧
      ¬ ∃ y : RealVector (s + 4),
        ConvergesInEuclideanNorm
          (fun k ↦ normalizedResidual A b (x (2 * k))) y

/-- Convergence and counterexamples for real positive definite restarted CG. -/
theorem classification :
    ∀ s : ℕ, 2 ≤ s →
      ((s = 2 ∨ s = 3) → ForsytheConvergenceAt s) ∧
      (4 ≤ s → HasDiagonalForsytheCounterexample s) :=
  by sorry

open Polynomial

/-- The rational offset in the two spectral polynomials. -/
def restartFourC : ℝ := 31355365301369736 / 100000000000000000

/-- The four exact rational roots used to define P. -/
def restartFourPRoot : Fin 4 → ℝ :=
  ![-3812196375334383 / 1000000000000000,
    -3408184613601878 / 10000000000000000,
    15054785540322202 / 10000000000000000,
    2190808973956946 / 1000000000000000]

/-- The three fixed rational roots used to define Q. -/
def restartFourQFixedRoot : Fin 3 → ℝ :=
  ![-23304189906225 / 10000000000000,
    6733921795528344 / 10000000000000000,
    4323444838404325 / 1000000000000000]

/-- The first quartic in the spectral construction. -/
def restartFourP : Polynomial ℝ :=
  ∏ i : Fin 4, (X - C (restartFourPRoot i))

/-- The second quartic, with q as its remaining root. -/
def restartFourQ (q : ℝ) : Polynomial ℝ :=
  (X - C q) * ∏ i : Fin 3, (X - C (restartFourQFixedRoot i))

/-- The minus spectral polynomial PQ − C. -/
def restartFourFminus (q : ℝ) : Polynomial ℝ :=
  restartFourP * restartFourQ q - C restartFourC

/-- The plus spectral polynomial PQ + C. -/
def restartFourFplus (q : ℝ) : Polynomial ℝ :=
  restartFourP * restartFourQ q + C restartFourC

/-- The closed interval for the spectral parameter. -/
def restartFourQInterval : Set ℝ :=
  Set.Icc (-1851888497035 / 1000000000000) (-1851888497033 / 1000000000000)

/-- The rational endpoints of the root intervals in (S.3.3a). -/
def prescribedMinusLower : Fin 8 → ℝ :=
  ![-3812224 / 1000000, -2329779 / 1000000, -1859053 / 1000000, -339465 / 1000000,
    671419 / 1000000, 1507016 / 1000000, 2190298 / 1000000, 4323453 / 1000000]

/-- Upper endpoints of the minus root intervals in (S.3.3a). -/
def prescribedMinusUpper : Fin 8 → ℝ :=
  ![-3812222 / 1000000, -2329767 / 1000000, -1852044 / 1000000, -339456 / 1000000,
    671428 / 1000000, 1507022 / 1000000, 2190302 / 1000000, 4323455 / 1000000]

/-- Lower endpoints of the plus root intervals in (S.3.3a). -/
def prescribedPlusLower : Fin 8 → ℝ :=
  ![-3812171 / 1000000, -2331069 / 1000000, -1856952 / 1000000, -342178 / 1000000,
    675358 / 1000000, 1503932 / 1000000, 2191315 / 1000000, 4323434 / 1000000]

/-- Upper endpoints of the plus root intervals in (S.3.3a). -/
def prescribedPlusUpper : Fin 8 → ℝ :=
  ![-3812168 / 1000000, -2331056 / 1000000, -1849955 / 1000000, -342169 / 1000000,
    675367 / 1000000, 1503938 / 1000000, 2191319 / 1000000, 4323437 / 1000000]

/-- The six core nodes and two external nodes in the order of (S.9.1). -/
def prescribedSelectedIndex : Fin 8 → Fin 8 :=
  ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
    ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩]

/-- Lower endpoint for the selected core or external root. -/
def prescribedSelectedLower (i : Fin 8) : ℝ :=
  if i.val < 6 then prescribedMinusLower (prescribedSelectedIndex i)
  else prescribedPlusLower (prescribedSelectedIndex i)

/-- Upper endpoint for the selected core or external root. -/
def prescribedSelectedUpper (i : Fin 8) : ℝ :=
  if i.val < 6 then prescribedMinusUpper (prescribedSelectedIndex i)
  else prescribedPlusUpper (prescribedSelectedIndex i)

/-- The prescribed closed interval for the selected unshifted root. -/
def prescribedSelectedBox (i : Fin 8) : Set ℝ :=
  Set.Icc (prescribedSelectedLower i) (prescribedSelectedUpper i)

/-- The spectral polynomial whose root defines the selected node. -/
def prescribedSelectedPolynomial (q : ℝ) (i : Fin 8) : ℝ[X] :=
  if i.val < 6 then restartFourFminus q else restartFourFplus q

/-- The polynomial map given by a Chebyshev polynomial of the first kind. -/
def chebyshevMap (m : ℕ) : ℝ[X] :=
  C 16 * (1 - C ((-1 : ℝ) ^ m) * (Chebyshev.T ℝ (m : ℤ)).comp (X - 1))

/-- The prescribed quartic CG trajectory and the trajectories obtained from it
by Chebyshev lifting, with spectral root boxes and signed residual directions. -/
theorem restartFourAndChebyshevLifts :
    ∃ q ∈ restartFourQInterval, ∃ lam : Fin 8 → ℝ,
      (∀ i, lam i - 5 ∈ prescribedSelectedBox i ∧
        (prescribedSelectedPolynomial q i).eval (lam i - 5) = 0) ∧
      Function.Injective lam ∧ (∀ i, lam i ∈ Set.Ioo 1 10) ∧
      let A := Matrix.diagonal lam
      ∃ (b : RealVector 8) (x : ℕ → RealVector 8),
        A.PosDef ∧ x 0 = 0 ∧ euclideanNorm b = 1 ∧ (∀ i, 0 < b i) ∧
        IsRestartedCGTrajectory 4 A b 0 x ∧ NeverTerminates A b x ∧
        (∀ k i, residual A b (x k) i ≠ 0) ∧
        (¬ ∃ y : RealVector 8,
          ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2 * k))) y) ∧
        ∀ m : ℕ, 0 < m →
          ∃ ξ : Fin 8 → Fin m → ℝ, ∃ e : Fin 8 × Fin m ≃ Fin (8 * m),
            (∀ i a, ξ i a ∈ Set.Ioo 0 2) ∧
            (∀ i a, (chebyshevMap m).eval (ξ i a) = lam i) ∧
            Function.Injective (fun ia : Fin 8 × Fin m ↦ ξ ia.1 ia.2) ∧
            let Aₘ := Matrix.diagonal (fun j ↦ ξ (e.symm j).1 (e.symm j).2)
            ∃ (bₘ : RealVector (8 * m)) (xₘ : ℕ → RealVector (8 * m)),
              Aₘ.PosDef ∧ (∀ i a, bₘ (e (i, a)) = b i / Real.sqrt m) ∧ xₘ 0 = 0 ∧
              IsRestartedCGTrajectory (4 * m) Aₘ bₘ 0 xₘ ∧ NeverTerminates Aₘ bₘ xₘ ∧
              (∀ k i a, residual Aₘ bₘ (xₘ k) (e (i, a)) =
                residual A b (x k) i / Real.sqrt m) ∧
              (∀ k j, residual Aₘ bₘ (xₘ k) j ≠ 0) ∧
              ∃ y z : RealVector (8 * m), y ≠ z ∧
                ∃ j₁ j₂ : ℕ → ℕ, StrictMono j₁ ∧ StrictMono j₂ ∧
                  ConvergesInEuclideanNorm
                    (fun k ↦ normalizedResidual Aₘ bₘ (xₘ (2 * j₁ k))) y ∧
                  ConvergesInEuclideanNorm
                    (fun k ↦ normalizedResidual Aₘ bₘ (xₘ (2 * j₂ k))) z :=
  by sorry

end
end ForsythePalomar

/-! Exact complex Krylov minimisation, initial grade, and diagonal witnesses. -/

namespace ForsytheKrylov.ClassificationTarget
open Filter Set
open scoped Topology BigOperators
noncomputable section

abbrev CVec (n : ℕ) := Fin n → ℂ
abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def length {n : ℕ} (v : CVec n) : ℝ := Real.sqrt (∑ i, Complex.normSq (v i))
def residual {n : ℕ} (A : CMat n) (b x : CVec n) : CVec n := b - A.mulVec x
def direction {n : ℕ} (v : CVec n) : CVec n := ((length v)⁻¹ : ℝ) • v

/-- Activity means the residual has a nonzero inner product with a vector
in the eigenspace; repeated eigenvalues enter the grade just once. -/
def active {n : ℕ} (A : CMat n) (r : CVec n) (t : ℂ) : Prop :=
  ∃ v : CVec n, A.mulVec v = t • v ∧ (∑ i, star (v i) * r i) ≠ 0

def gradeLE {n : ℕ} (A : CMat n) (r : CVec n) (m : ℕ) : Prop :=
  ∃ S : Finset ℂ, S.card ≤ m ∧ ∀ t, active A r t → t ∈ S

/-- On nonsingular Hermitian systems GMRES and MINRES solve the same exact
Euclidean minimisation problem. The update is only required before termination. -/
def mrRun {n : ℕ} (s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n) : Prop :=
  ∀ k, residual A b (x k) ≠ 0 →
    let S : Set (CVec n) := {z | ∃ c : Fin s → ℂ,
      z = x k + ∑ j : Fin s, c j • (A^(j : ℕ)).mulVec (residual A b (x k))}
    x (k+1) ∈ S ∧ ∀ z ∈ S, length (residual A b (x (k+1))) ≤ length (residual A b z)

def good {n : ℕ} (r : ℕ → CVec n) :=
  (∃ k, r k = 0) ∨ ∀ j : Fin 2, ∃ y, Tendsto (fun k : ℕ ↦ direction (r (2*k+j.val))) atTop (𝓝 y)

def badEven {n : ℕ} (r : ℕ → CVec n) :=
  (∀ k, r k ≠ 0) ∧ ¬ ∃ y, Tendsto (fun k : ℕ ↦ direction (r (2*k))) atTop (𝓝 y)

def GradeBound : Prop := ∀ (n s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
  2 ≤ s → A.IsHermitian → IsUnit A.det → gradeLE A (residual A b (x 0)) (s+3) →
  mrRun s A b x → good (fun k ↦ residual A b (x k))

def MixedWitness (s n : ℕ) : Prop :=
  ∃ (nodes : Fin n → ℝ) (b : CVec n) (x : ℕ → CVec n),
    let A : CMat n := Matrix.diagonal (fun i ↦ (nodes i : ℂ))
    (∀ i, nodes i ≠ 0) ∧ (∀ i, (b i).im = 0) ∧ (∀ k i, ((x k) i).im = 0) ∧
    mrRun s A b x ∧ badEven (fun k ↦ residual A b (x k)) ∧
    (∀ k, (∃ t : ℝ, t < 0 ∧ active A (residual A b (x k)) t) ∧
      ∃ t : ℝ, 0 < t ∧ active A (residual A b (x k)) t) ∧
    (n = s+4 → Function.Injective nodes ∧ ∀ k i, active A (residual A b (x k)) (nodes i))

def HermitianClassification : Prop :=
  ∀ n s : ℕ, 1 ≤ s →
    ((∃ (A : CMat n) (b : CVec n) (x : ℕ → CVec n), A.IsHermitian ∧ IsUnit A.det ∧
      mrRun s A b x ∧ badEven (fun k ↦ residual A b (x k))) ↔ (4 ≤ s ∧ s+4 ≤ n)) ∧
    (¬(4 ≤ s ∧ s+4 ≤ n) → ∀ (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
      A.IsHermitian → IsUnit A.det → mrRun s A b x → good (fun k ↦ residual A b (x k))) ∧
    ((4 ≤ s ∧ s+4 ≤ n) → MixedWitness s n)

end
end ForsytheKrylov.ClassificationTarget

noncomputable section
namespace ForsytheKrylov.PositiveComplexContract
open ClassificationTarget Filter WithLp
open scoped Topology InnerProductSpace BigOperators ComplexOrder

def energyError {n : ℕ} (A : CMat n) (b z : CVec n) : ℝ :=
  let e := A⁻¹.mulVec b-z
  Real.sqrt (inner ℂ (toLp 2 e : EuclideanSpace ℂ (Fin n)) (toLp 2 (A.mulVec e))).re

def cgRun {n : ℕ} (s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n) : Prop :=
  ∀ k,residual A b (x k)≠0 →
    let U : Set (CVec n) := {z | ∃ c : Fin s → ℂ,z=x k+∑ j : Fin s,c j • (A^j.val).mulVec (residual A b (x k))}
    x (k+1)∈U ∧ ∀ z∈U,energyError A b (x (k+1))≤energyError A b z

def methodRun {n} (euclidean : Bool) (s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n) : Prop :=
  if euclidean then mrRun s A b x else cgRun s A b x

def CGGrade : Prop := ∀ n s (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
  2 ≤ s → A.PosDef → gradeLE A (residual A b (x 0)) (s+3) → cgRun s A b x →
  good (fun k => residual A b (x k))

def DiagonalWitness (s n : ℕ) (euclidean : Bool) : Prop :=
  ∃ (nodes : Fin n → ℝ) (b : CVec n) (x : ℕ → CVec n),
    let A : CMat n := Matrix.diagonal (fun i => (nodes i : ℂ))
    (∀ i,0<nodes i) ∧ (∀ i,(b i).im=0) ∧ (∀ k i,(x k i).im=0) ∧
    methodRun euclidean s A b x ∧ badEven (fun k => residual A b (x k))

def PositiveClassification : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ euclidean : Bool,
  ((∃ (A : CMat n) (b : CVec n) (x : ℕ → CVec n), A.PosDef ∧ methodRun euclidean s A b x ∧
     badEven (fun k => residual A b (x k))) ↔ 4 ≤ s ∧ s+4 ≤ n) ∧
  (¬(4 ≤ s ∧ s+4 ≤ n) → ∀ (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
    A.PosDef → methodRun euclidean s A b x → good (fun k => residual A b (x k))) ∧
  ((4 ≤ s ∧ s+4 ≤ n) → DiagonalWitness s n euclidean)

end ForsytheKrylov.PositiveComplexContract
end

namespace ForsythePalomar
open Filter ForsytheKrylov.ClassificationTarget ForsytheKrylov.PositiveComplexContract
open scoped Topology ComplexOrder

/-- Parity convergence for positive definite Hermitian CG and sharp real diagonal counterexamples. -/
theorem restartedCGClassification :
    (∀ (n s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
    s = 2 ∨ s = 3 → A.PosDef → cgRun s A b x →
    (∃ k, ForsytheKrylov.ClassificationTarget.residual A b (x k) = 0) ∨
    ((∀ k, ForsytheKrylov.ClassificationTarget.residual A b (x k) ≠ 0) ∧
      ∃ ye yo : CVec n, length ye = 1 ∧ length yo = 1 ∧
        Tendsto (fun k : ℕ => direction (ForsytheKrylov.ClassificationTarget.residual A b (x (2*k)))) atTop (𝓝 ye) ∧
        Tendsto (fun k : ℕ => direction (ForsytheKrylov.ClassificationTarget.residual A b (x (2*k+1)))) atTop (𝓝 yo))) ∧
  (∀ s : ℕ, 4 ≤ s → DiagonalWitness s (s+4) false) :=
  by sorry

/-- Initial grade and least dimension for restarted CG and minimum residual on Hermitian systems. -/
theorem leastDimensionClassification :
    (GradeBound ∧ CGGrade) ∧ ForsytheKrylov.PositiveComplexContract.PositiveClassification ∧
    HermitianClassification :=
  by sorry

end ForsythePalomar

namespace ForsythePalomar
open Filter Set
open scoped Topology

/-- Exact shadowing of a prescribed phase at logarithmic times. -/
theorem prescribedPhaseShadowing :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (G : E → E) (γ : ℝ → E) (T α : ℝ) (F : ℕ → E → E),
    IsOpen U → ContDiffOn ℝ 3 G U → 0 < T → Function.Periodic γ T →
    (∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t) → 0 < α →
    (∃ M : ℝ, 0 ≤ M ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ContDiffOn ℝ 1 (F n) U ∧ ∀ x ∈ U,
        ‖F n x - (x + (n : ℝ)⁻¹ • G x)‖ ≤ M / (n : ℝ) ^ (1 + α) ∧
        ‖fderiv ℝ (F n) x - (1 + (n : ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ M / (n : ℝ) ^ (1 + α)) →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ φ : ℝ, ∃ z : ℕ → E,
      (∀ k : ℕ, z k ∈ U ∧ z (k+1) = F (N+k) (z k) ∧
        ‖z k - γ (Real.log (((N+k : ℕ) : ℝ) / N) + φ)‖ ≤ C * ((N+k : ℕ) : ℝ) ^ (-η)) ∧
      {x | ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (z ∘ i) atTop (𝓝 x)} = γ '' Icc 0 T ∧
      (∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, ‖z (k+1) - z k‖ ≤ A / ((N+k : ℕ) : ℝ)) ∧
      ∀ (Y : Type) [MetricSpace Y] (Ψ : E → Y) (Ψn : ℕ → E → Y),
        ContinuousOn Ψ U → TendstoUniformlyOn Ψn Ψ atTop U →
        {y | ∃ i : ℕ → ℕ, StrictMono i ∧
          Tendsto (fun j ↦ Ψn (N+i j) (z (i j))) atTop (𝓝 y)} = Ψ '' (γ '' Icc 0 T) ∧
        ((∃ y, Tendsto (fun k ↦ Ψn (N+k) (z k)) atTop (𝓝 y)) ↔
          ∀ s t : ℝ, Ψ (γ s) = Ψ (γ t)) :=
  by sorry

/-- Range of a nonconstant real observation on a periodic trajectory. -/
theorem nonconstantObservableInterval :
    ∀ (E : Type) [MetricSpace E] (γ : ℝ → E) (T : ℝ) (Ψ : E → ℝ),
    0 < T → Function.Periodic γ T → Continuous γ → ContinuousOn Ψ (range γ) →
    (∃ s t, Ψ (γ s) ≠ Ψ (γ t)) →
    ∃ a b : ℝ, a < b ∧ Ψ '' (γ '' Icc 0 T) = Icc a b :=
  by sorry

end ForsythePalomar

noncomputable section
open Filter Topology Polynomial ComplexConjugate
open scoped BigOperators

namespace ForsytheKrylov.NormalOperatorContract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]

noncomputable local instance specFin (A : E →L[ℂ] E) : Fintype (spectrum ℂ A) := by
  apply Set.Finite.fintype
  rw [ContinuousLinearMap.spectrum_eq]
  exact Module.End.finite_spectrum _

def P (A : E →L[ℂ] E) (hA : IsStarNormal A) (z : spectrum ℂ A) : E →L[ℂ] E :=
  cfcHom hA (⟨fun w => if w = z then 1 else 0, continuous_of_discreteTopology⟩ : C(spectrum ℂ A,ℂ))

abbrev Active (A : E →L[ℂ] E) (hA : IsStarNormal A) (v : E) :=
  {z : spectrum ℂ A // P A hA z v ≠ 0}

noncomputable local instance activeFin (A : E →L[ℂ] E) (hA : IsStarNormal A) (v : E) :
    Fintype (Active A hA v) := by classical exact Subtype.fintype _

def OperatorPhases : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (A : V →L[ℂ] V) (hA : IsStarNormal A) (_ : IsUnit A)
    (s : ℕ) (_ : 1 ≤ s) (r : ℕ → V) (p : ℕ → ℂ[X]),
    (∀ k, (p k).degree ≤ s ∧ (p k).eval 0 = 1 ∧
      (∀ q : ℂ[X], q.degree ≤ s → q.eval 0 = 1 →
        ‖aeval A.toLinearMap (p k) (r k)‖^2 ≤ ‖aeval A.toLinearMap q (r k)‖^2) ∧
      r (k+1) = aeval A.toLinearMap (p k) (r k)) →
    Fintype.card (Active A hA (r 0)) = s+1 →
    let L := fun i => (Lagrange.basis Finset.univ
      (fun j : Active A hA (r 0) => (j.val.val : ℂ)) i).eval 0
    let w := fun k (i : Active A hA (r 0)) => ‖P A hA i.val (r k)‖^2/‖r k‖^2
    let y := fun k => (↑(‖r k‖⁻¹) : ℂ) • r k
    (∀ k i, w (k+2) i = w k i ∧ P A hA i.val (y (k+2)) =
      (conj (L i)/L i) • P A hA i.val (y k)) ∧
    (∀ k, ‖r (k+1)‖/‖r k‖ = (Real.sqrt (∑ i, Complex.normSq (L i) / w 0 i))⁻¹) ∧
    ∀ j : ℕ, (∃ l, Tendsto (fun k => y (2*k+j)) atTop (𝓝 l)) ↔ ∀ i, (L i).im = 0

end ForsytheKrylov.NormalOperatorContract
end

namespace ForsythePalomar
/-- Two-restart spectral phases and the residual norm ratio at initial grade one above the restart length. -/
theorem normalResidualPhases :
    ForsytheKrylov.NormalOperatorContract.OperatorPhases :=
  by sorry
end ForsythePalomar

namespace ForsythePalomar
open Filter Set
open scoped Topology

/-- One exact diagonal CG orbit has a nondegenerate interval of even weight limits
at each of its first s+2 eigenvalues. The same matrix and initial data work for all these nodes. -/
theorem coreWeightIntervals :
    ∀ s : ℕ, 4 ≤ s →
      ∃ (nodes : Fin (s+4) → ℝ) (b : RealVector (s+4)) (x : ℕ → RealVector (s+4)),
        Function.Injective nodes ∧ (∀ j, 0 < nodes j) ∧
        IsRestartedCGTrajectory s (Matrix.diagonal nodes) b 0 x ∧
        NeverTerminates (Matrix.diagonal nodes) b x ∧
        (∀ g : Fin 2,
          Tendsto (fun k ↦ (normalizedResidual (Matrix.diagonal nodes) b (x (2*k))
            (Fin.natAdd (s+2) g))^2) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ (normalizedResidual (Matrix.diagonal nodes) b (x (2*k+1))
            (Fin.natAdd (s+2) g))^2) atTop (𝓝 0)) ∧
        ∀ i : Fin (s+2), ∃ lo hi : ℝ, lo < hi ∧
          {y : ℝ | ∃ f : ℕ → ℕ, StrictMono f ∧
            Tendsto (fun j ↦ (normalizedResidual (Matrix.diagonal nodes) b (x (2*f j))
              (Fin.castAdd 2 i))^2) atTop (𝓝 y)} = Icc lo hi :=
  by sorry
end ForsythePalomar
