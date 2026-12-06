module
public import Krylov.HermitianGradeContract
@[expose] public section
noncomputable section
open Polynomial
open scoped BigOperators
namespace ForsytheKrylov.OppositeSpectralContract
open HermitianContract (energy)

/-- Polynomial contraction by two takes coefficient 2j as coefficient j of the reduced polynomial. -/
def PairedWeights : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (a : ι → ℝ) (y : ℕ → Bool × ι → ℝ) (p : ℕ → ℝ[X]),
    let x := fun j : Bool × ι ↦ if j.1 then -a j.2 else a j.2
    HermitianGradeContract.signedRun s x y p → (∀ i, y 0 (false,i)^2 = y 0 (true,i)^2) →
    ∃ (e : ι → ℝ) (u : ℕ → ι → ℝ), (∀ i, e i^2 = 1) ∧
      HermitianGradeContract.signedRun (s/2) (fun i ↦ a i^2) u (fun k ↦ contract 2 (p k)) ∧
      (∀ k i, y k (false,i) = u k i/Real.sqrt 2 ∧ y k (true,i) = e i*u k i/Real.sqrt 2) ∧
      ∀ k, energy x (fun j ↦ y k j^2) (p k) =
        energy (fun i ↦ a i^2) (fun i ↦ u k i^2) (contract 2 (p k))

end ForsytheKrylov.OppositeSpectralContract
