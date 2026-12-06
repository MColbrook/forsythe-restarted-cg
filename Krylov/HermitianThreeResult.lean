module
public import Krylov.HermitianFiveConvergence
public import Krylov.HermitianFiveFace
public import Krylov.ClassificationEnd
public import Krylov.DimensionContract

@[expose] public section
noncomputable section
namespace ForsytheKrylov.Hermitian
open ClassificationTarget

theorem five : CubicFace 5 := by
  rintro I _ _ x y p h Q J hx hn r hp hh h1 _ _ hH hQ hJ hplus hminus
  exact five_face_of_dual (fun d => d.converges) hx hn r hp hh h1 hH hQ J hJ hplus hminus

theorem threeStep : SingularRange.SignedParity 3 := by
  intro I _ x y p hx hn r
  exact three_of_faces five ClassificationEnd.six hx hn r

theorem singularThree : RangeContract.ShortHermitian 3 := by
  intro n A b x hA hm
  exact SingularRange.complete A b x hA threeStep hm

theorem shortRestarts : DimensionContract.ShortRestarts := by
  intro s hs h
  interval_cases s
  · exact RangeResult.shortOne
  · exact RangeResult.shortTwo
  · exact singularThree

theorem hermitianDimension : DimensionContract.HermitianDimension := by
  intro n s hs
  have hall (outside : ¬(4 ≤ s ∧ s+4 ≤ n)) (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
      (hA : A.IsHermitian) (hu : IsUnit A.det) (mr : mrRun s A b x) :
      good (fun k => residual A b (x k)) := by
    by_cases h1 : s=1
    · subst s; exact MatrixReduction.oneStep A b x hA hu mr
    by_cases h2 : s=2
    · subst s; exact ClassificationEnd.nonsingular (fun _ _ _ _ _ ht hn r => two_parity ht hn r) A b x hA hu mr
    by_cases h3 : s=3
    · subst s; exact ClassificationEnd.nonsingular threeStep A b x hA hu mr
    exact GradeMatrix.gradeBound n s A b x (by omega) hA hu
      (ClassificationAssembly.grade_mono (ClassificationAssembly.grade_le_dimension _ _) (by omega)) mr
  refine ⟨⟨?_,fun h => ClassificationEnd.positive_as_complex h.1 h.2⟩,hall⟩
  rintro ⟨A,b,x,hA,hu,mr,hinf,hbad⟩
  by_contra hout
  rcases hall hout A b x hA hu mr with ⟨k,hk⟩ | h
  · exact hinf k hk
  · exact hbad (h 0)

theorem of_mixed (h : ∀ s, 4 ≤ s → Nonempty (MixedRealization.SpectralData s)) : LeastDimensionClassification :=
  ClassificationEnd.of_parity_and_mixed threeStep h

end ForsytheKrylov.Hermitian
