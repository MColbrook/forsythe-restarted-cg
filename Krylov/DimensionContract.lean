module
public import Krylov.ClassificationTarget
public import Krylov.RangeContract

@[expose] public section
namespace ForsytheKrylov.DimensionContract
open ClassificationTarget

def HermitianDimension : Prop := ∀ n s : ℕ, 1 ≤ s →
  ((∃ (A : CMat n) (b : CVec n) (x : ℕ → CVec n), A.IsHermitian ∧ IsUnit A.det ∧
     mrRun s A b x ∧ badEven (fun k => residual A b (x k))) ↔ 4 ≤ s ∧ s+4 ≤ n) ∧
  (¬(4 ≤ s ∧ s+4 ≤ n) → ∀ (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
     A.IsHermitian → IsUnit A.det → mrRun s A b x → good (fun k => residual A b (x k)))

def ShortRestarts : Prop := ∀ s : ℕ, 1 ≤ s → s ≤ 3 → RangeContract.ShortHermitian s

end ForsytheKrylov.DimensionContract
