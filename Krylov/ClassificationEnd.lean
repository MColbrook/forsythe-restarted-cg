module
public import Krylov.GradeMatrix
public import Krylov.HermitianThreeAssembly
public import Krylov.HermitianSixFace
public import Krylov.RangeResult
public import Krylov.MixedRealization

/-! The logical assembly of the dimension classification from its spectral cases. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ForsytheKrylov.ClassificationEnd
open ClassificationTarget Hermitian

theorem six : CubicFace 6 := by
  rintro I _ _ x y p h Q J hx hn r hp hh h1 _ _ hH hQ hJ hplus hminus
  exact six_face_parity hx hn r hp hh h1 hH hQ J hJ hplus hminus

theorem nonsingular {s n} (hs : SingularRange.SignedParity s) (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
    (hA : A.IsHermitian) (hu : IsUnit A.det) (mr : mrRun s A b x) : good (fun k => residual A b (x k)) := by
  classical
  by_cases hz : ∃ k, residual A b (x k)=0
  · exact Or.inl hz
  obtain ⟨I,_,t,y,q,F,ht,ht0,_,r,hF,hrec⟩ := MatrixReduction.reduce A b x hA hu mr (not_exists.mp hz)
  obtain ⟨e,o,he,ho⟩ := hs _ t y q ht ht0 r
  refine Or.inr fun j => ?_
  fin_cases j
  · exact ⟨F e,by simpa only [Fin.val_zero,Nat.add_zero,hrec,Function.comp_def] using hF.continuousAt.tendsto.comp he⟩
  · exact ⟨F o,by simpa only [Fin.val_one,hrec,Function.comp_def] using hF.continuousAt.tendsto.comp ho⟩

theorem of_parity_and_mixed (three : SingularRange.SignedParity 3)
    (mixed : ∀ s, 4 ≤ s → Nonempty (MixedRealization.SpectralData s)) : LeastDimensionClassification := by
  refine ⟨GradeMatrix.gradeBound,GradeMatrix.positiveClassification,
    ClassificationAssembly.hermitian_of_components GradeMatrix.gradeBound ?_ ?_⟩
  · rintro n s A b x (rfl|rfl) hA hu mr
    · exact nonsingular (fun _ _ _ _ _ ht hn r => two_parity ht hn r) A b x hA hu mr
    · exact nonsingular three A b x hA hu mr
  · intro n s hs hn
    obtain ⟨d⟩ := mixed s hs
    exact MixedRealization.witness d hn

/-- All dimensions above the threshold already admit a real positive
diagonal witness in complex Hermitian GMRES. -/
theorem positive_as_complex {n s} (hs : 4 ≤ s) (hn : s+4 ≤ n) :
    ∃ (A : CMat n) (b : CVec n) (x : ℕ → CVec n), A.IsHermitian ∧ IsUnit A.det ∧ mrRun s A b x ∧
      badEven (fun k => residual A b (x k)) := by
  obtain ⟨B,_,hB,h⟩ := Hermitian.positiveWitness s n hs hn
  obtain ⟨b,x₀,x,hr,hinf,hbad⟩ := h true
  let A := RealSystems.cm B
  refine ⟨A,RealSystems.lift b,fun k => RealSystems.lift (x k),RealSystems.hermitian _ hB,RealSystems.unit _ hB,
    RealSystems.run _ _ _ _ hr,fun k hk => hinf k ?_,?_⟩
  · change residual (RealSystems.cm B) (RealSystems.lift b) (RealSystems.lift (x k))=0 at hk
    rw [RealSystems.cast_res] at hk
    exact congrArg RealSystems.part hk
  · rintro ⟨v,hv⟩
    apply hbad
    refine ⟨RealSystems.part v,RealSystems.converges.mpr ?_⟩
    have h := RealSystems.continuous_part.continuousAt.tendsto.comp hv
    simpa only [Function.comp_def,RealSystems.cast_direction,RealSystems.part_lift,A] using h

end ForsytheKrylov.ClassificationEnd
