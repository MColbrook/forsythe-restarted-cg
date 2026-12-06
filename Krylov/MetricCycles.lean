module
public import Krylov.FixedMetric
/-! Affine Krylov spaces and minimizing iterates for two fixed metric changes. -/
@[expose] public section
noncomputable section
open Matrix Filter
open scoped BigOperators Topology InnerProductSpace MatrixOrder ComplexOrder
namespace ForsytheKrylov.MetricCycles
open FixedMetric MatrixOperator ClassificationTarget
variable {n : ℕ}
def affine (A : CMat n) (r x : CVec n) (s : ℕ) : Set (CVec n) :=
  {z | ∃ c : Fin s → ℂ, z=x+∑ j, c j • (A^j.val).mulVec r}
def least (f : CVec n → ℝ) (U : Set (CVec n)) (z : CVec n) :=
  z ∈ U ∧ ∀ v ∈ U, f z ≤ f v

theorem image {S A B : CMat n} (h : SemiconjBy S A B) (r x : CVec n) (s : ℕ) :
    S.mulVec '' (affine A r x s) = affine B (S.mulVec r) (S.mulVec x) s := by
  have he (c : Fin s → ℂ) :
      S.mulVec (x+∑ j, c j • (A^j.val).mulVec r) =
      S.mulVec x+∑ j, c j • (B^j.val).mulVec (S.mulVec r) := by
    rw [Matrix.mulVec_add,Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,fun j => (h.pow_right j).eq]
  ext v
  constructor
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩
    exact ⟨c,he c⟩
  · rintro ⟨c,rfl⟩
    exact ⟨_,⟨c,rfl⟩,he c⟩

theorem transfer {S : CMat n} (hS : IsUnit S) (U : Set (CVec n)) (f g : CVec n → ℝ)
    (he : ∀ v, f v = g (S.mulVec v)) (v : CVec n) :
    least f U v ↔ least g (S.mulVec '' U) (S.mulVec v) := by
  have hi := Matrix.mulVec_injective_of_isUnit hS
  constructor
  · rintro ⟨hv,hm⟩
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    simpa only [← he] using hm w hw
  · rintro ⟨⟨u,hu,heq⟩,hm⟩
    exact ⟨hi heq ▸ hu,fun w hw => by simpa only [he] using hm _ ⟨w,hw,rfl⟩⟩

theorem weighted (A W : CMat n) (hW : W.PosDef) (b x v : CVec n) (s : ℕ) :
    let S := CFC.sqrt W
    let B := S*A*S⁻¹
    least (fun z => weightedNorm W (residual A b z)) (affine A (residual A b x) x s) v ↔
    least (fun z => length (residual B (S.mulVec b) z))
      (affine B (residual B (S.mulVec b) (S.mulVec x)) (S.mulVec x) s) (S.mulVec v) := by
  intro S B
  have hu := sqrt_unit W hW
  have hs : SemiconjBy S A B := by
    change S*A=S*A*S⁻¹*S
    rw [mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),mul_one]
  have eq (z) : S.mulVec (residual A b z)=residual B (S.mulVec b) (S.mulVec z) := by
    rw [ClassificationTarget.residual,ClassificationTarget.residual,Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hs.eq]
  rw [← eq,← image hs]
  apply transfer hu
  intro z
  exact  (weight_norm W hW _).trans (congrArg length (eq z))

theorem split (A M : CMat n) (hA : A.PosDef) (hM : M.PosDef) (b sol x v : CVec n) (s : ℕ)
    (solves : A.mulVec sol = b) (mr : Bool) :
    let S := CFC.sqrt M
    let B := S⁻¹*A*S⁻¹
    let d := S⁻¹.mulVec b
    let f := fun z => if mr then length (S⁻¹.mulVec (residual A b z)) else weightedNorm A (sol-z)
    let g := fun z => if mr then length (residual B d z) else weightedNorm B (S.mulVec sol-z)
    B.mulVec (S.mulVec sol)=d ∧
    (least f (affine (M⁻¹*A) (M⁻¹.mulVec (residual A b x)) x s) v ↔
      least g (affine B (residual B d (S.mulVec x)) (S.mulVec x) s) (S.mulVec v)) := by
  intro S B d f g
  obtain ⟨hB,hres,hsemi⟩ := FixedMetric.split A M hM hA
  have hU := sqrt_unit M hM
  have hi := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hj := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hS : Sᴴ=S := sqrt_hermitian M
  have hS2 : S*S=M := by simpa only [pow_two] using CFC.sq_sqrt M hM.posSemidef.nonneg
  have hb (z) : B.mulVec (S.mulVec z) = S⁻¹.mulVec (A.mulVec z) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]; congr 1
    change (S⁻¹*A*S⁻¹)*S=S⁻¹*A; rw [mul_assoc,hi,mul_one]
  have hr (r : CVec n) : S.mulVec (M⁻¹.mulVec r) = S⁻¹.mulVec r := by
    rw [Matrix.mulVec_mulVec,← hS2,Matrix.mul_inv_rev,← mul_assoc,hj,one_mul]
  have obj (z) : weightedNorm B (S.mulVec z) = weightedNorm A z := by
    have hsa : (op S).adjoint=op S := MatrixOperator.selfAdjoint hS
    change Real.sqrt (inner ℂ (op S (embed z)) (embed (B.mulVec (S.mulVec z)))).re = _
    rw [hb,← hsa,ContinuousLinearMap.adjoint_inner_left]
    have hz : op S (embed (S⁻¹.mulVec (A.mulVec z)))=op A (embed z) := by
      change embed (S.mulVec (S⁻¹.mulVec (A.mulVec z)))=_
      rw [Matrix.mulVec_mulVec,hj,Matrix.one_mulVec]; rfl
    rw [hz]; rfl
  refine ⟨(hb sol).trans (congrArg S⁻¹.mulVec solves),?_⟩
  have hc := image hsemi (M⁻¹.mulVec (residual A b x)) x s
  rw [hr,← hres b x] at hc
  rw [← hc]
  apply transfer hU
  intro z
  cases mr
  · change weightedNorm A (sol-z) = weightedNorm B (S.mulVec sol - S.mulVec z)
    rw [← Matrix.mulVec_sub,obj]
  · exact congrArg length (hres b z).symm

end ForsytheKrylov.MetricCycles
