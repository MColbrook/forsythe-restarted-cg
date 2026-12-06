module
public import Krylov.MatrixOperator
public import Krylov.NormalOperatorContract

@[expose] public section
noncomputable section
open Filter WithLp
open scoped Topology
namespace ForsytheKrylov.HermitianCompletionContract
open ClassificationTarget MatrixOperator NormalOperatorContract

/-- The three alternatives for one-step minimum residual iteration on a
nonsingular Hermitian matrix, in the coordinates of the iterates. -/
def MatrixOneStep : Prop :=
  ∀ (n : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n) (hA : A.IsHermitian),
    IsUnit A.det → mrRun 1 A b x →
    let r := fun k => residual A b (x k)
    let proj := P (op A) (selfAdjoint hA).isStarNormal
    let support := fun v : CVec n =>
      {t : ℝ | ∃ z : spectrum ℂ (op A), z.val.re = t ∧ proj z (embed v) ≠ 0}
    let surviving :=
      {t : ℝ | ∃ z : spectrum ℂ (op A), z.val.re = t ∧ ∀ k, proj z (embed (r k)) ≠ 0}
    (∃ K, r K = 0) ∨ (∃ K, ∀ k ≥ K, x k = x K) ∨
      ∃ (ρ a b : ℝ) (e o : CVec n), 0 < ρ ∧ ρ < 1 ∧
        Tendsto (fun k => length (r (k+1)) / length (r k)) atTop (𝓝 ρ) ∧
        (∀ k, length (r k) ≤ ρ^k * length (r 0)) ∧ a < b ∧
        Tendsto (fun k => direction (r (2*k))) atTop (𝓝 e) ∧
        Tendsto (fun k => direction (r (2*k+1))) atTop (𝓝 o) ∧
        support e = {a,b} ∧ support o = {a,b} ∧
        a ∈ surviving ∧ b ∈ surviving ∧
        (((∃ t ∈ surviving, t < 0) ∧ (∃ t ∈ surviving, 0 < t)) →
          a < 0 ∧ 0 < b ∧ (∀ t ∈ surviving, t < 0 → t ≤ a) ∧
            (∀ t ∈ surviving, 0 < t → b ≤ t))

end ForsytheKrylov.HermitianCompletionContract
