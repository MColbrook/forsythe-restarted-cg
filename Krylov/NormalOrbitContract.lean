module
public import Krylov.NormalOperatorContract
/-! # Closure of the unitary residual orbit and the least affine GMRES order -/
@[expose] public section
noncomputable section
open Filter Topology Polynomial Matrix ComplexConjugate Set
open scoped BigOperators
namespace ForsytheKrylov.NormalOrbitContract
open NormalOperatorContract
attribute [local instance] NormalOperatorContract.specFin NormalOperatorContract.activeFin

def UnitaryOrbit : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsStarNormal A) (_ : IsUnit A) (s : ℕ) (_ : 1≤ s) (r : ℕ → E) (p : ℕ → ℂ[X]),
    (∀ k, (p k).degree≤ s ∧ (p k).eval 0=1 ∧
      (∀ q : ℂ[X], q.degree≤ s → q.eval 0=1 → ‖aeval A.toLinearMap (p k) (r k)‖^2 ≤ ‖aeval A.toLinearMap q (r k)‖^2) ∧
      r (k+1)=aeval A.toLinearMap (p k) (r k)) →
    Fintype.card (Active A hA (r 0))=s+1 →
    let y := fun k => (↑(‖r k‖⁻¹) : ℂ) • r k
    let L := fun i => (Lagrange.basis Finset.univ (fun z : Active A hA (r 0) => (z.val.val : ℂ)) i).eval 0
    ∃ V : E →L[ℂ] E, star V*V=1 ∧ V*star V=1 ∧
      (∀ i : Active A hA (r 0), ∀ u : E, V (P A hA i.val u)=(conj (L i)/L i) • P A hA i.val u) ∧
      (∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (fun k => V^(φ k)) atTop (𝓝 1)) ∧
      ∀ j : ℕ, (∀ k : ℕ,y (2*k+j)=(V^k) (y j)) ∧
        (∀ k : ℕ, dist (y (2*(k+1)+j)) (y (2*k+j))=dist (V (y j)) (y j)) ∧
        {z | ∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (fun k => y (2*φ k+j)) atTop (𝓝 z)} =
          closure (range (fun k : ℕ => (V^k) (y j)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def mass (v : ι → ℂ) := ∑ i, ‖v i‖^2
def unit (v : ι → ℂ) := (↑(Real.sqrt (mass v))⁻¹ : ℂ) • v
def residual (A : Matrix ι ι ℂ) (b x : ι → ℂ) := b-A*ᵥx
def affine {s : ℕ} (A : Matrix ι ι ℂ) (b x : ι → ℂ) (c : Fin s → ℂ) :=
  x+∑ j, c j • ((A^(j:ℕ))*ᵥ(residual A b x))

def run (s : ℕ) (A : Matrix ι ι ℂ) (b : ι → ℂ) (x : ℕ → ι → ℂ) : Prop :=
  ∀ k, (∃ c : Fin s → ℂ,x (k+1)=affine A b (x k) c) ∧ ∀ c : Fin s → ℂ,
    mass (residual A b (x (k+1))) ≤ mass (residual A b (affine A b (x k) c))

def LeastAffineOrder : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (s : ℕ) (b : ι → ℂ) (x : ℕ → ι → ℂ),
    A.det ≠0 → Fintype.card ι≤ s → run s A b x → residual A b (x 1)=0) ∧
  ∀ s : ℕ, 1≤ s → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Matrix ι ι ℝ),
    Fintype.card ι=s+1 ∧ A.transpose*A=A*A.transpose ∧ A.det≠0 ∧
    (∃ v : ι → ℝ, ∀ q : ℂ[X], q.degree<(s+1:ℕ) → (aeval (A.map Complex.ofRealHom) q)*ᵥ(fun i => (v i : ℂ))=0 → q=0) ∧
    ∀ (b x₀ : ι → ℂ), let B := A.map Complex.ofRealHom
    let r₀ := residual B b x₀
    (∀ q : ℂ[X], q.degree<(s+1:ℕ) → (aeval B q)*ᵥr₀=0 → q=0) →
    (∃ x, x 0=x₀ ∧ run s B b x) ∧
    ∀ x, x 0=x₀ → run s B b x →
      let r := fun k => residual B b (x k)
      (∀ k, 0 < mass (r k) ∧ Real.sqrt (mass (r (k+1)))/Real.sqrt (mass (r k)) < 1) ∧
      ∀ j : ℕ, ∃ g : Circle → (ι → ℂ), Continuous g ∧ Function.Injective g ∧
        {z | ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun k => unit (r (2*f k+j))) atTop (𝓝 z)}=range g

end ForsytheKrylov.NormalOrbitContract
