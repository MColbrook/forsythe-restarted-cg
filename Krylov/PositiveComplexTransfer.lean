module
public import Krylov.PositiveComplexContract
public import Krylov.MetricCycles
public import Krylov.DirectionMap
@[expose] public section
noncomputable section
namespace ForsytheKrylov.PositiveComplexTransfer
open ClassificationTarget PositiveComplexContract MatrixOperator Filter WithLp Matrix
open scoped MatrixOrder ComplexOrder InnerProductSpace BigOperators Topology
variable {n s : ℕ}

theorem residual_commute (A T : CMat n) (ht : Commute T A) (b x : CVec n) :
    residual A (T.mulVec b) (T.mulVec x)=T.mulVec (residual A b x) := by
  simp only [ClassificationTarget.residual,Matrix.mulVec_sub,Matrix.mulVec_mulVec,ht.eq]

theorem inverse_root (A : CMat n) (ha : A.PosDef) :
    let S := CFC.sqrt A
    let T := S⁻¹
    IsUnit T ∧ T.IsHermitian ∧ Commute T A ∧ T*A=S := by
  intro S T
  have su := FixedMetric.sqrt_unit A ha
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp su
  have hsq : S*S=A := by simpa only [pow_two] using CFC.sq_sqrt A ha.posSemidef.nonneg
  have lt : T*S=1 := Matrix.nonsing_inv_mul S hdet
  have rt : S*T=1 := Matrix.mul_nonsing_inv S hdet
  have ta : T*A=S := by rw [←hsq,←mul_assoc,lt,one_mul]
  have at' : A*T=S := by rw [←hsq,mul_assoc,rt,mul_one]
  refine ⟨?_,?_,ta.trans at'.symm,ta⟩
  · exact ⟨⟨T,S,lt,rt⟩,rfl⟩
  · change (S⁻¹)ᴴ=S⁻¹
    rw [Matrix.conjTranspose_nonsing_inv,show Sᴴ=S from FixedMetric.sqrt_hermitian A]

theorem cg_iff_mr (A : CMat n) (ha : A.PosDef) (b : CVec n) (x : ℕ → CVec n) :
    let T := (CFC.sqrt A)⁻¹
    cgRun s A b x ↔ mrRun s A (T.mulVec b) (fun k => T.mulVec (x k)) := by
  intro T
  obtain ⟨tu,_,comm,ta⟩ := inverse_root A ha
  have inj := Matrix.mulVec_injective_of_isUnit tu
  have sol : A.mulVec (A⁻¹.mulVec b)=b := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),Matrix.one_mulVec]
  have obj z : energyError A b z=length (residual A (T.mulVec b) (T.mulVec z)) := by
    change FixedMetric.weightedNorm A (A⁻¹.mulVec b-z)=_
    rw [FixedMetric.weight_norm A ha,residual_commute A T comm]
    have es : residual A b z=A.mulVec (A⁻¹.mulVec b-z) := by simp [ClassificationTarget.residual,Matrix.mulVec_sub,sol]
    rw [es,Matrix.mulVec_mulVec,ta]
  have equiv (k : ℕ) := MetricCycles.transfer (S:=T) tu
    (MetricCycles.affine A (residual A b (x k)) (x k) s) (energyError A b) (fun z => length (residual A (T.mulVec b) z)) obj (x (k+1))
  have cyc k : MetricCycles.least (energyError A b) (MetricCycles.affine A (residual A b (x k)) (x k) s) (x (k+1)) ↔
      MetricCycles.least (fun z => length (residual A (T.mulVec b) z))
        (MetricCycles.affine A (residual A (T.mulVec b) (T.mulVec (x k))) (T.mulVec (x k)) s) (T.mulVec (x (k+1))) := by
    rw [residual_commute A T comm,←MetricCycles.image comm]
    exact equiv k
  constructor
  · intro run k h
    apply (cyc k).mp (run k ?_)
    intro eq
    apply h
    simp [residual_commute A T comm,eq]
  · intro run k h
    apply (cyc k).mpr (run k ?_)
    rw [residual_commute A T comm]
    exact fun hz => h (inj (by simpa using hz))

theorem grade_transport (A T : CMat n) (ht : T.IsHermitian) (comm : Commute T A)
    (r : CVec n) (d : ℕ) (hr : gradeLE A r d) : gradeLE A (T.mulVec r) d := by
  obtain ⟨S,hs,hS⟩ := hr
  refine ⟨S,hs,fun t h => ?_⟩
  obtain ⟨v,ev,hv⟩ := h
  apply hS t
  refine ⟨T.mulVec v,?_,?_⟩
  · rw [Matrix.mulVec_mulVec,←comm.eq,←Matrix.mulVec_mulVec,ev,Matrix.mulVec_smul]
  · rw [←inner_embed] at hv ⊢
    have th : (op T).adjoint=op T := MatrixOperator.selfAdjoint ht
    change inner ℂ (embed v) (op T (embed r)) ≠ 0 at hv
    change inner ℂ (op T (embed v)) (embed r) ≠ 0
    rwa [←th,ContinuousLinearMap.adjoint_inner_left]

theorem parity_map (T : CMat n) (ht : IsUnit T) (r : ℕ → CVec n) (hn : ∀ k,r k≠0)
    (y : CVec n) (hy : Tendsto (fun k => direction (r k)) atTop (𝓝 y)) :
    ∃ z,Tendsto (fun k => direction (T.mulVec (r k))) atTop (𝓝 z) := by
  let U := KrylovAnalysis.DirectionMap.unit (E:=Space n)
  have id (v : CVec n) : U (embed v)=embed (direction v) := by
    unfold U KrylovAnalysis.DirectionMap.unit direction
    rw [norm_embed]; rfl
  have hv : Tendsto (fun k => U (embed (r k))) atTop (𝓝 (embed y)) := by
    simp only [id]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).continuousAt.tendsto.comp hy
  have ij := Matrix.mulVec_injective_of_isUnit ht
  have bij : Function.Bijective (op T).toLinearMap := by
    constructor
    · intro x z h
      exact congrArg (toLp 2) (ij (congrArg ofLp h))
    · intro z
      refine ⟨embed (T⁻¹.mulVec (ofLp z)),?_⟩
      apply_fun ofLp using (WithLp.equiv 2 (CVec n)).injective
      change T.mulVec (T⁻¹.mulVec _) = _
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht),Matrix.one_mulVec]
  let L := (LinearEquiv.ofBijective (op T).toLinearMap bij).toContinuousLinearEquiv.restrictScalars ℝ
  have h := KrylovAnalysis.DirectionMap.forward L (fun k => embed (r k)) (fun k eq => hn k (congrArg ofLp eq)) hv
  change Tendsto (fun k => U (embed (T.mulVec (r k)))) atTop (𝓝 _) at h
  simp only [id] at h
  exact ⟨_,(PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).continuousAt.tendsto.comp h⟩

theorem good_map (T : CMat n) (ht : IsUnit T) (r : ℕ → CVec n) (h : good r) :
    good (fun k => T.mulVec (r k)) := by
  by_cases ex : ∃ k,r k=0
  · obtain ⟨k,hk⟩ := ex
    exact Or.inl ⟨k,by simp [hk]⟩
  · refine Or.inr (fun j => ?_)
    obtain ⟨y,hy⟩ := h.resolve_left ex j
    exact parity_map T ht _ (fun k hk => ex ⟨_,hk⟩) y hy

theorem cg_good_of_transformed (A : CMat n) (ha : A.PosDef) (b : CVec n) (x : ℕ → CVec n)
    (h : good (fun k => residual A ((CFC.sqrt A)⁻¹.mulVec b) ((CFC.sqrt A)⁻¹.mulVec (x k)))) :
    good (fun k => residual A b (x k)) := by
  let S := CFC.sqrt A
  have su := FixedMetric.sqrt_unit A ha
  have hh := good_map S su _ h
  have comm := (inverse_root A ha).2.2.1
  simpa only [residual_commute A S⁻¹ comm,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).mp su),Matrix.one_mulVec,S] using hh

end ForsytheKrylov.PositiveComplexTransfer
