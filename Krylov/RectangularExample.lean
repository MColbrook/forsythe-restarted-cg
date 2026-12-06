module
public import Krylov.RangeResult
public import Krylov.GradeMatrix
public import Krylov.EuclideanResidual
/-! Appending a zero row to the square root of the diagonal SPD examples. -/
@[expose] public section
noncomputable section
open Filter WithLp Matrix
open scoped Topology MatrixOrder InnerProductSpace BigOperators
namespace KrylovAnalysis.RectangularExample
open ForsytheKrylov ForsytheKrylov.HermitianContract EuclideanResidual
variable {n : ℕ}
abbrev Data (n : ℕ) := WithLp 2 (Space n × ℝ)
def augment (B : Mat n) : Space n →ₗ[ℝ] Data n :=
  (WithLp.linearEquiv 2 ℝ (Space n × ℝ)).symm.toLinearMap.comp ((op (CFC.sqrt B)).prod 0)

theorem adjoint (B : Mat n) (v : Data n) :
    (augment B).adjoint v = op (CFC.sqrt B) (ofLp v).1 := by
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.adjoint_inner_left]
  change inner ℝ v (toLp 2 ((op (CFC.sqrt B)) w,0)) = _
  rw [WithLp.prod_inner_apply]
  simp only [inner_zero_right,add_zero]
  let S := Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (CFC.sqrt B)
  have h : S.adjoint = S := by
    change star (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (CFC.sqrt B)) = _
    rw [← map_star,(CFC.sqrt_nonneg B).isSelfAdjoint.star_eq]
  exact (ContinuousLinearMap.adjoint_inner_left S _ _).symm.trans (by rw [h]; rfl)

theorem root_sq (B : Mat n) (hB : B.PosDef) (v : Space n) :
    op (CFC.sqrt B) (op (CFC.sqrt B) v) = op B v := by
  have h : op (CFC.sqrt B)^2=op B := by
    ext1 w
    have hh := op_power (CFC.sqrt B) 2 (ofLp w)
    rw [CFC.sq_sqrt B hB.posSemidef.nonneg] at hh
    exact hh
  exact congrArg (fun T : Space n →ₗ[ℝ] Space n => T v) h

theorem normal (B : Mat n) (hB : B.PosDef) :
    (augment B).adjoint.comp (augment B) = op B := by
  ext1 v
  rw [LinearMap.comp_apply, adjoint]
  change op (CFC.sqrt B) (op (CFC.sqrt B) v) = op B v
  exact root_sq B hB v

def data (B : Mat n) (b : Vec n) : Data n :=
  toLp 2 (op (CFC.sqrt B) (embed (B⁻¹.mulVec b)),1)
def residualData (B : Mat n) (b x : Vec n) := data B b-augment B (embed x)

theorem normRes (B : Mat n) (hB : B.PosDef) (b x : Vec n) :
    (augment B).adjoint (residualData B b x) = embed (res B b x) := by
  have hn := normal B hB
  have hbase : (augment B).adjoint (data B b) = embed b := by
    rw [adjoint]
    change op (CFC.sqrt B) (op (CFC.sqrt B) (embed (B⁻¹.mulVec b))) = _
    rw [root_sq B hB]
    change embed (B.mulVec (B⁻¹.mulVec b)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),Matrix.one_mulVec]
  rw [residualData,map_sub,hbase,← LinearMap.comp_apply,hn]
  rfl

theorem dataLength (B : Mat n) (hB : B.PosDef) (b x : Vec n) :
    ‖residualData B b x‖^2 = (errorLength B b x)^2+1 := by
  let e := B⁻¹.mulVec b-x
  let S := CFC.sqrt B
  have he : residualData B b x = toLp 2 (op S (embed e),1) := by
    change toLp 2 (op S (embed (B⁻¹.mulVec b))-op S (embed x),1-0) = _
    rw [sub_zero,← map_sub]; rfl
  rw [he,WithLp.prod_norm_sq_eq_of_L2]
  change ‖op S (embed e)‖ ^2+‖(1:ℝ)‖^2=_
  simp only [norm_one,one_pow,add_left_inj]
  have hS : (op S).adjoint = op S := by
    ext1 w
    let v : Data n := toLp 2 (w,0)
    have h := adjoint B v
    apply ext_inner_right ℝ
    intro z
    rw [LinearMap.adjoint_inner_left,← h,LinearMap.adjoint_inner_left,WithLp.prod_inner_apply]
    simp [v,augment,S]
  rw [@norm_sq_eq_re_inner ℝ,← LinearMap.adjoint_inner_right,hS]
  have hpow : op S (op S (embed e)) = op B (embed e) := root_sq B hB _
  rw [hpow]
  change (inner ℝ (embed e) (op B (embed e))) = (Real.sqrt (dotProduct e (B.mulVec e)))^2
  have hpos := hB.posSemidef.dotProduct_mulVec_nonneg e
  rw [Real.sq_sqrt (by simpa using hpos)]
  simp [op,embed,PiLp.inner_apply,RCLike.inner_apply,dotProduct,mul_comm]

theorem affine (B : Mat n) (hB : B.PosDef) (s : ℕ) (b x : Vec n) (v : Space n) :
    v ∈ RangeContract.candidates (augment B) s (residualData B b x) ↔
      x+ofLp v ∈ space s B (res B b x) x := by
  change (∃ α : Fin s → ℝ, v=_) ↔ ∃ α : Fin s → ℝ, x+ofLp v=_
  rw [normal B hB,normRes B hB]
  have he (α : Fin s → ℝ) : ofLp (∑ j, α j • (op B^j.val) (embed (res B b x)))
      = ∑ j, α j • (B^j.val).mulVec (res B b x) := by
    simp_rw [op_power]
    ext i; simp [embed,Finset.sum_apply]
  constructor
  · rintro ⟨α,rfl⟩; exact ⟨α,congrArg (x+·) (he α)⟩
  · rintro ⟨α,hα⟩
    exact ⟨α,WithLp.ofLp_injective 2 ((add_left_cancel hα).trans (he α).symm)⟩

theorem physical_step (B : Mat n) (hB : B.PosDef) (s : ℕ) (b x x' : Vec n) (m : Bool)
    (hm : minimum (if m then (fun z => length (res B b z)) else errorLength B b)
      (space s B (res B b x) x) x') :
    RangeContract.lsCycle (augment B) s m (residualData B b x) (residualData B b x') := by
  let w := embed (x'-x)
  have hdiff : x+(ofLp w)=x' := by change x+(x'-x)=_; abel
  have hw := (affine B hB s b x w).mpr (hdiff ▸ hm.1)
  have hstep (u : Space n) :
      residualData B b (x+ofLp u) = residualData B b x-augment B u := by
    change data B b - augment B (embed x+u)=_
    rw [map_add]; unfold residualData; abel
  refine ⟨w,hw,hdiff ▸ hstep w,?_⟩
  intro v hv
  rw [← hstep]
  have hmin := hm.2.1 (x+ofLp v) ((affine B hB s b x v).mp hv)
  cases m with
  | true =>
    simp only [ite_true,normRes B hB,norm_embed] at *
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hmin _
  | false =>
    simp only [Bool.false_eq_true,ite_false,dataLength B hB,add_le_add_iff_right] at *
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hmin _

theorem counterexample (s n : ℕ) (hs : 4 ≤ s) (hsn : s+4 ≤ n) :
    ∃ B : Mat n, B.IsDiag ∧ B.PosDef ∧ ∀ m : Bool,
      ∃ (b : Data n) (x : ℕ → Space n),
        let C := augment B
        let r := fun k => b-C (x k)
        b ∉ C.range ∧ (∀ k, RangeContract.lsCycle C s m (r k) (r (k+1))) ∧
        (∀ k, C.adjoint (r k) ≠ 0) ∧
        (¬∃ v, Tendsto (fun k => ‖C.adjoint (r (2*k))‖⁻¹ • C.adjoint (r (2*k))) atTop (𝓝 v)) ∧
        ∃ v : Data n, v ≠ 0 ∧ Tendsto r atTop (𝓝 v) ∧
          Tendsto (fun k => ‖r k‖⁻¹ • r k) atTop (𝓝 (‖v‖⁻¹ • v)) := by
  obtain ⟨B,hd,hB,hex⟩ := Hermitian.positiveWitness s n hs hsn
  refine ⟨B,hd,hB,fun m => ?_⟩
  obtain ⟨b,x₀,x,hr,hn,hbad⟩ := hex m
  let C := augment B
  let r := fun k => residualData B b (x k)
  have hx (k) := physical_step B hB s b (x k) (x (k+1)) m (hr.2 k (hn k))
  have hinc : data B b ∉ C.range := by
    rintro ⟨w,hw⟩
    have he := congrArg (fun v : Data n => (ofLp v).2) hw
    exact zero_ne_one (show (0:ℝ)=1 from he)
  have hinc' : r 0 ∉ C.range := by
    intro hz; apply hinc
    have h := C.range.add_mem hz (LinearMap.mem_range_self C (embed (x 0)))
    change data B b-C (embed (x 0))+C (embed (x 0)) ∈ C.range at h
    simpa only [sub_add_cancel] using h
  refine ⟨data B b,fun k => embed (x k),hinc,hx,fun k hk => hn k ?_,?_,?_⟩
  · exact congrArg ofLp ((normRes B hB b (x k)).symm.trans hk)
  · rintro ⟨z,hz⟩
    apply hbad
    refine ⟨ofLp z,RealSystems.converges.mpr ?_⟩
    change Tendsto (fun k => ‖C.adjoint (r (2*k))‖⁻¹ • C.adjoint (r (2*k))) atTop (𝓝 z) at hz
    have hh := (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).continuousAt.tendsto.comp hz
    simp only [Function.comp_def,C,r,normRes B hB,norm_embed] at hh
    exact hh
  · let v := LeastSquares.nullResidual C (r 0)
    have hv : v ≠ 0 := by
      intro hh
      have hp : r 0 = C.range.starProjection (r 0) := sub_eq_zero.mp hh
      apply hinc'; nth_rw 1 [hp]
      exact (C.range.orthogonalProjectionOnto _).property
    have hvlim := (LeastSquares.decay C m (by omega : 1 ≤ s) r (fun k => RangeResult.toCycle C s m _ _ (hx k))).2
    exact ⟨v,hv,hvlim,(DirectionMap.continuousAt_unit hv).tendsto.comp hvlim⟩

end KrylovAnalysis.RectangularExample
