module
public import Krylov.ClassificationAssembly
public import Krylov.HermitianRestriction
public import Krylov.HermitianGrade

/-! Classification by initial grade and dimension for positive definite matrices. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ForsytheKrylov.GradeMatrix
open ClassificationTarget

theorem gradeBound : GradeBound := by
  classical
  intro n s A b x _ hA hunit hg hm
  by_cases hz : ∃ k, residual A b (x k) = 0
  · exact Or.inl hz
  obtain ⟨I,fi,t,y,p,F,ht,h0,hactive,run,hF,hrec⟩ :=
    MatrixReduction.reduce A b x hA hunit hm (not_exists.mp hz)
  have hcard := MatrixReduction.card_of_grade ht hactive hg
  obtain ⟨ye,yo,he,ho⟩ := Hermitian.remove_lost_and_sort ht h0 hcard run
    (fun horder ht0 hcard' rr hpos => Hermitian.sorted_grade_parity horder ht0 hcard' rr hpos)
  refine Or.inr fun j => ?_
  fin_cases j
  · refine ⟨F ye,?_⟩
    simpa only [Fin.val_zero,Nat.add_zero,hrec,Function.comp_def] using hF.continuousAt.tendsto.comp he
  · refine ⟨F yo,?_⟩
    simpa only [Fin.val_one,hrec,Function.comp_def] using hF.continuousAt.tendsto.comp ho

theorem positiveClassification : PositiveClassification := ClassificationAssembly.positive_of_grade gradeBound

end ForsytheKrylov.GradeMatrix
