module
public import Krylov.ArnoldiComplexMatrix
public import Krylov.ArnoldiComplexWitness
public import Krylov.ClassificationAssembly
@[expose] public section
noncomputable section
namespace ForsytheKrylov.ArnoldiComplex
open ClassificationTarget

theorem classification : ArnoldiComplexContract.Classification := by
  intro n s cross hs
  refine ⟨fun _ _ _ hA run h ↦ good hs hA run h,⟨?_,fun h ↦ witness h.1 h.2 cross⟩⟩
  rintro ⟨A,v,p,hA,run,hn,hbad⟩
  by_contra h
  have outside : s≤3 ∨ gradeLE A (v 0) (s+3) := by
    by_cases h₁ : s≤3
    · exact Or.inl h₁
    exact Or.inr (ClassificationAssembly.grade_mono (ClassificationAssembly.grade_le_dimension _ _) (by omega))
  rcases good hs hA run outside with ⟨k,hk⟩|pr
  · exact hn k hk
  · exact hbad (pr 0)

#print axioms classification
end ForsytheKrylov.ArnoldiComplex
