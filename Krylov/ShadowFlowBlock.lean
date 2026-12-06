module
public import Krylov.ShadowFlowData
public import Krylov.ShadowBlocks

/-! One Grönwall estimate for the numerical solution and its derivative
with respect to its initial condition. The exact solution in this
comparison starts at the same point of the initial ball. -/
@[expose] public section
noncomputable section
open Set
open scoped Topology BigOperators
namespace KrylovAnalysis.FlowComparison
open ForsytheCG
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jetStep (F : E → E) (z : Jet E) : Jet E := (F z.1,(fderiv ℝ F z.1).comp z.2)

theorem jet_defect (F G : E → E) (z : Jet E) (h M d : ℝ) (hM : 1≤M)
    (hd : 0≤d) (hJ : ‖z.2‖≤M)
    (v : ‖F z.1-(z.1+h • G z.1)‖≤d) (D : ‖fderiv ℝ F z.1-(1+h • fderiv ℝ G z.1)‖≤d) :
    ‖jetStep F z-(z+h • field G z)‖≤d*M := by
  rw [Prod.norm_def,max_le_iff]
  refine ⟨v.trans (le_mul_of_one_le_right hd hM),?_⟩
  change ‖fderiv ℝ F z.1*z.2-(z.2+h • (fderiv ℝ G z.1*z.2))‖≤_
  rw [show fderiv ℝ F z.1*z.2-(z.2+h • (fderiv ℝ G z.1*z.2))=
    (fderiv ℝ F z.1-(1+h • fderiv ℝ G z.1))*z.2 by rw [sub_mul,add_mul,one_mul,smul_mul_assoc]]
  exact (norm_mul_le _ _).trans (mul_le_mul D hJ (norm_nonneg _) hd)

theorem finite_block (U : Set E) (G : E → E) (Φ : ℝ → E → E) (K : Set E) (H r M : ℝ)
    (tube : Tube U G Φ K H r M) (ou : IsOpen U) (hM : 1≤M)
    (F : ℕ → E → E) (h : ℕ → ℝ) (m l : ℕ) (C R : ℝ)
    (hC : 0≤C) (hR : 0≤R) (steps : ∀ i<l,0≤h i ∧ h i≤R)
    (clock : eulerBlockTime h l≤H)
    (numerics : ∀ i<l,ContDiffOn ℝ 1 (F (m+i)) U ∧ ∀ z∈U,
       ‖F (m+i) z-(z+h i • G z)‖≤ C*(R*h i) ∧
       ‖fderiv ℝ (F (m+i)) z-(1+h i • fderiv ℝ G z)‖≤ C*(R*h i))
    (inside : (C*M+M)*R*H*Real.exp (M*H)≤r) :
    ∀ x∈K, let f := indexedComposition F m l
      DifferentiableAt ℝ f x ∧
      ‖(f x,fderiv ℝ f x)-curve Φ (eulerBlockTime h l) x‖ ≤ (C*M+M)*R*H*Real.exp (M*H) := by
  intro x hx f
  let τ := eulerBlockTime h
  let Y i := curve Φ (τ i) x
  let Z i := indexedComposition (fun k ↦ jetStep (F k)) m i (x,1)
  let d i := ‖Z i-Y i‖
  have hm : 0≤M := zero_le_one.trans hM
  have τpos i (hi : i≤l) : 0≤τ i := Finset.sum_nonneg fun k hk ↦ (steps k ((Finset.mem_range.mp hk).trans_le hi)).1
  have τI i (hi : i≤l) : τ i ∈ Icc 0 H :=
    ⟨τpos i hi,(Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      (fun k hk _ ↦ (steps k (Finset.mem_range.mp hk)).1)).trans clock⟩
  have τsucc i : τ (i+1)=τ i+h i := Finset.sum_range_succ h i
  have hH : 0≤H := (τpos l le_rfl).trans clock
  have d0 : d 0≤0 := by simp [d,Z,Y,τ,eulerBlockTime,indexedComposition,tube.initial x hx]
  have hRate : 0≤(C*M+M)*R := mul_nonneg (add_nonneg (mul_nonneg hC hm) hm) hR
  have near (i) (di : d i≤r) : Z i ∈ Metric.closedBall (Y i) r := by
    rwa [Metric.mem_closedBall,dist_eq_norm]
  have growth i (hi : i<l) (di : d i≤r) :
      d (i+1)≤(1+M*h i)*d i+((C*M+M)*R)*h i := by
    have hstep := steps i hi
    have fit := near i di
    have sx := tube.domain x hx _ (τI i hi.le) _ fit
    have mat := tube.matrix x hx _ (τI i hi.le) _ fit
    have lip := tube.spatial x hx _ (τI i hi.le) _ fit
    have hnext := (τI (i+1) hi).2
    rw [τsucc] at hnext
    have taylor := tube.taylor x hx _ (τI i hi.le) _ hstep.1 hnext
    have err := jet_defect (F (m+i)) G (Z i) (h i) M (C*(R*h i)) hM (by positivity [hstep.1])
      mat ((numerics i hi).2 _ sx).1 ((numerics i hi).2 _ sx).2
    have ez : ‖Z (i+1)-(Z i+h i • field G (Z i))‖≤C*(R*h i)*M := err
    have ey : ‖Y (i+1)-(Y i+h i • field G (Y i))‖≤M*(h i)^2 := by
      simpa only [Y,τsucc] using taylor
    have split : Z (i+1)-Y (i+1)=
        ((Z (i+1)-(Z i+h i • field G (Z i)))+((Z i-Y i)+h i • (field G (Z i)-field G (Y i))))
        -(Y (i+1)-(Y i+h i • field G (Y i))) := by rw [smul_sub]; abel
    change ‖Z (i+1)-Y (i+1)‖≤_
    rw [split]
    have lin : ‖(Z i-Y i)+h i • (field G (Z i)-field G (Y i))‖≤d i+h i*(M*d i) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hstep.1]
      exact mul_le_mul_of_nonneg_left lip hstep.1
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ez lin)) ey).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep.2 hstep.1) hm]
  have tracking := discreteTubeGronwall d h l 0 ((C*M+M)*R) M H r le_rfl hRate hm hH d0
    (fun i hi ↦ (steps i hi).1) clock (by simpa only [zero_add] using inside) growth
  have states (i) : (Z i).1=indexedComposition F m i x := by
    induction i with | zero => rfl | succ i ih => exact congrArg (F (m+i)) ih
  have deriv (i) (hi : i≤l) : HasFDerivAt (indexedComposition F m i) (Z i).2 x := by
    induction i with
    | zero => exact hasFDerivAt_id x
    | succ i ih =>
      have inU := tube.domain x hx _ (τI i (by omega)) _ (near i (tracking i (by omega)).2)
      have hd := (((numerics i hi).1.contDiffAt (ou.mem_nhds inU)).differentiableAt (by norm_num)).hasFDerivAt
      rw [states] at hd
      change HasFDerivAt (F (m+i) ∘ indexedComposition F m i)
        ((fderiv ℝ (F (m+i)) (Z i).1).comp (Z i).2) x
      rw [states]
      exact hd.comp x (ih (by omega))
  have df := deriv l le_rfl
  refine ⟨df.differentiableAt,?_⟩
  change ‖(indexedComposition F m l x,fderiv ℝ (indexedComposition F m l) x)-_‖≤_
  rw [df.fderiv,←states]
  simpa only [d,Y,τ,zero_add,Prod.mk.eta] using (tracking l le_rfl).1

end KrylovAnalysis.FlowComparison
