module
public import Krylov.PositiveComplexTransfer
public import Krylov.ConsequenceClassification
@[expose] public section
noncomputable section
namespace ForsytheKrylov.PositiveComplexClassification
open ClassificationTarget PositiveComplexContract PositiveComplexTransfer
open scoped ComplexOrder MatrixOrder Topology

theorem cgGrade : CGGrade := by
  intro n s A b x hs ha hg run
  let T := (CFC.sqrt A)⁻¹
  obtain ⟨_,th,tc,_⟩ := inverse_root A ha
  apply cg_good_of_transformed A ha b x
  apply GradeMatrix.gradeBound n s A (T.mulVec b) (fun k => T.mulVec (x k)) hs ha.isHermitian
    ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit) _ ((cg_iff_mr A ha b x).mp run)
  rw [residual_commute A T tc]
  exact grade_transport A T th tc _ (s+3) hg

theorem outside {n s : ℕ} (hs : 1 ≤ s) (out : ¬(4 ≤ s ∧ s+4 ≤ n)) (A : CMat n)
    (ha : A.PosDef) (b : CVec n) (x : ℕ → CVec n) (euclidean : Bool)
    (run : methodRun euclidean s A b x) : good (fun k => residual A b (x k)) := by
  have h := (Hermitian.hermitianDimension n s hs).2 out A
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit
  cases euclidean with
  | true => exact h b x ha.isHermitian hi run
  | false =>
    apply cg_good_of_transformed A ha b x
    exact h _ _ ha.isHermitian hi ((cg_iff_mr A ha b x).mp run)

theorem of_diagonal (witness : ∀ s n,4 ≤ s → s+4 ≤ n → ∀ u,DiagonalWitness s n u) :
    PositiveComplexContract.LeastDimensionClassification := by
  refine ⟨⟨GradeMatrix.gradeBound,cgGrade⟩,?_,ForsytheKrylov.leastDimensionClassification.2.2⟩
  intro n s hs u
  refine ⟨⟨?_,?_⟩,fun hd A b x ha h => outside hs hd A ha b x u h,fun h => witness s n h.1 h.2 u⟩
  · rintro ⟨A,b,x,ha,h,inf,bad⟩
    by_contra hd
    rcases outside hs hd A ha b x u h with ⟨k,hk⟩|parity
    · exact inf k hk
    · exact bad (parity 0)
  · intro h
    obtain ⟨d,b,x,hd,_,_,hr,hbad⟩ := witness s n h.1 h.2 u
    refine ⟨Matrix.diagonal (fun i => (d i : ℂ)),b,x,Matrix.posDef_diagonal_iff.mpr ?_,hr,hbad⟩
    intro i
    exact_mod_cast hd i

end ForsytheKrylov.PositiveComplexClassification
