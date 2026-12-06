module
public import Krylov.HermitianContract

/-! # Spectral statements in the proof of the Hermitian grade bound -/
@[expose] public section
noncomputable section
open Polynomial Filter Topology
open scoped BigOperators

namespace ForsytheKrylov.HermitianGradeContract
open HermitianContract (minimizes energy)

def signedRun {ι : Type} [Fintype ι] (s : ℕ) (x : ι → ℝ) (y : ℕ → ι → ℝ)
    (p : ℕ → ℝ[X]) : Prop :=
  let w := fun k (i : ι) ↦ y k i^2
  let H := fun k ↦ energy x (w k) (p k)
  (∀ k, ∑ i, w k i = 1) ∧ (∀ k, minimizes s x (w k) (p k)) ∧ (∀ k, 0 < H k) ∧
    ∀ k i, y (k+1) i = (p k).eval (x i)*y k i/Real.sqrt (H k)

def SignedAngles : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x : ι → ℝ) (y : ℕ → ι → ℝ) (p : ℕ → ℝ[X]),
    signedRun s x y p →
    let H := fun k ↦ ∑ i, y k i^2*(p k).eval (x i)^2
    (∀ k, (∑ i, y (k+2) i*y k i) = H k/(Real.sqrt (H k)*Real.sqrt (H (k+1)))) ∧
      Tendsto (fun k ↦ dist (y (k+2)) (y k)) atTop (𝓝 0)

def MinimalSupportParity : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x : ι → ℝ) (y : ℕ → ι → ℝ) (p : ℕ → ℝ[X]),
    Function.Injective x → (∀ i, x i ≠ 0) → signedRun s x y p →
    (∀ (φ : ℕ → ℕ) (v : ι → ℝ), StrictMono φ → Tendsto (y ∘ φ) atTop (𝓝 v) →
      ((Finset.univ.filter (fun i ↦ 0 < v i^2)).image x).card ≤ s+1) →
    ∃ a b, Tendsto (fun k ↦ y (2*k)) atTop (𝓝 a) ∧ Tendsto (fun k ↦ y (2*k+1)) atTop (𝓝 b)

def ReciprocalTransport : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (x : ι → ℝ) (w : ℕ → ι → ℝ) (p : ℕ → ℝ[X]),
    Function.Injective x → (∀ i, x i ≠ 0) → s < Fintype.card ι →
    (∀ k i, 0 < w k i) → (∀ k, minimizes s x (w k) (p k)) →
    let H := fun k ↦ energy x (w k) (p k)
    (∀ k, 0 < H k) → (∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2/H k) →
    let z := fun i ↦ (x i)⁻¹
    let D := Lagrange.nodal Finset.univ z
    let d := Fintype.card ι-s-1
    let v := fun k i ↦ x i^(2*s)*w k i
    let ν := fun k i ↦ ((D.derivative.eval (z i))^2*v k i)⁻¹
    ∃ K : ℕ → ℝ[X], (∀ k, (K k).Monic ∧ (K k).natDegree = d) ∧
      (∀ k i, v k i*(reflect s (p k)).eval (z i) = H k*(K k).eval (z i)/D.derivative.eval (z i)) ∧
      (∀ k (F : ℝ[X]), F.degree < d → ∑ i, ν k i*(K k).eval (z i)*F.eval (z i) = 0) ∧
      (∀ k i, H (k+1)*(K (k+1)).eval (z i) =
        (p k).eval (x i)*(p (k+1)).eval (x i)*(K k).eval (z i)) ∧
      ∀ k i, ν (k+2) i = (H k/H (k+1))*ν k i*((K k).eval (z i)/(K (k+1)).eval (z i))^2

end ForsytheKrylov.HermitianGradeContract
