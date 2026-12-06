module

public import Krylov.LowGradeWeightsContract
import Krylov.PositiveComplexClassification

@[expose] public section
namespace ForsytheKrylov.LowGradeWeights
open ClassificationTarget PositiveComplexContract Filter
open scoped Topology ComplexOrder

theorem parityObservations : ParityObservations := by
  intro n s m A b x hs hA hrun hgrade
  let u := fun k : ℕ ↦ x (m+k)
  have hu : cgRun s A b u := by
    intro k hk
    exact hrun (m+k) hk
  have hgood : good (fun k ↦ residual A b (u k)) := by
    by_cases h : 2 ≤ s
    · exact PositiveComplexClassification.cgGrade n s A b u h hA (by simpa [u] using hgrade) hu
    · exact PositiveComplexClassification.outside hs (by omega) A hA b u false hu
  rcases hgood with hz | hlim
  · exact Or.inl hz
  · right
    intro j
    obtain ⟨y, hy⟩ := hlim j
    exact ⟨y, fun f hf ↦ hf.continuousAt.tendsto.comp hy⟩

end ForsytheKrylov.LowGradeWeights
