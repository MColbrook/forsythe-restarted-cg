module
public import Krylov.SignedRecoveryRaw
/-! Restricting the joint parameter and state estimate to an open
neighborhood of a periodic solution at a fixed parameter. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject

theorem leading_slice {s : ℕ} {g : ℝ × GenericWeightedState s → GenericWeightedState s}
    {q : ℝ} {x : GenericWeightedState s} (ha : AnalyticAt ℝ g (q,x)) :
    AnalyticAt ℝ (fun z ↦ genericWeightedLeading s g (q,z)) x := by
  have u : AnalyticAt ℝ (fun z ↦ g (q,z)) x := ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have two : AnalyticAt ℝ (fun _ : GenericWeightedState s ↦ (2 : ℝ)) x := analyticAt_const
  exact (analyticAt_fst.comp u).prod
    (((analyticAt_fst.comp analyticAt_snd).add (analyticAt_fst.comp (analyticAt_snd.comp u))).prod
      ((two.smul (analyticAt_snd.comp analyticAt_snd)).add (analyticAt_snd.comp (analyticAt_snd.comp u))))

theorem slice_bounds {s : ℕ} (raw : GenericWeightedPoint s → GenericWeightedState s)
    (g : ℝ × GenericWeightedState s → GenericWeightedState s)
    (q : ℝ) {V : Set (GenericWeightedState s)} (hV : IsOpen V)
    (hg : ∀ x ∈ V, AnalyticAt ℝ g (q,x))
    (est : ∀ K : Set (ℝ × GenericWeightedState s), IsCompact K → (∀ y ∈ K, y.1=q ∧ y.2 ∈ V) →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧ ∀ n ≥ N, ∀ y ∈ K,
        AnalyticAt ℝ (genericWeightedDefect s raw g n) y ∧
        ‖genericWeightedDefect s raw g n y‖ ≤ C/(n : ℝ)^2 ∧
        ‖fderiv ℝ (genericWeightedDefect s raw g n) y‖ ≤ C/(n : ℝ)^2)
    {S : Set (GenericWeightedState s)} (hS : IsCompact S) (inside : S ⊆ V) :
    let G := fun z ↦ genericWeightedLeading s g (q,z)
    let F := fun n z ↦ genericWeightedReturn s raw n ((q,z),(n : ℝ)⁻¹)
    ∃ U, IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ 3 G U ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ContDiffOn ℝ 1 (F n) U ∧ ∀ x ∈ U,
        ‖F n x - (x + (n : ℝ)⁻¹ • G x)‖ ≤ C/(n : ℝ)^2 ∧
        ‖fderiv ℝ (F n) x - (1 + (n : ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ C/(n : ℝ)^2 := by
  let G := fun z ↦ genericWeightedLeading s g (q,z)
  let F := fun n z ↦ genericWeightedReturn s raw n ((q,z),(n : ℝ)⁻¹)
  obtain ⟨U,ou,su,cv,ck⟩ := exists_open_between_and_isCompact_closure hS hV inside
  let I (x : GenericWeightedState s) := (q,x)
  have hI : Continuous I := continuous_const.prodMk continuous_id
  obtain ⟨C,N,hC,hN,bnd⟩ := est (I '' closure U) (ck.image hI)
    (fun _ ⟨x,hx,e⟩ ↦ e ▸ ⟨rfl,cv hx⟩)
  have ga (x) (hx : x ∈ U) : AnalyticAt ℝ G x := leading_slice (hg x (cv (subset_closure hx)))
  refine ⟨U,ou,su,fun x hx ↦ (ga x hx).contDiffAt.contDiffWithinAt,C,hC,N,hN,?_⟩
  intro n hn
  let E := genericWeightedDefect s raw g n
  have he x (hx : x ∈ U) := bnd n hn (q,x) ⟨x,subset_closure hx,rfl⟩
  have fa (x) (hx : x ∈ U) : AnalyticAt ℝ (F n) x := by
    have a := (he x hx).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have h : (fun z ↦ E (q,z)+(z+(n : ℝ)⁻¹ • G z))=F n := by
      funext z; exact sub_add_cancel _ _
    rw [←h]
    exact a.add (analyticAt_id.add ((analyticAt_const (v := (n:ℝ)⁻¹)).smul (ga x hx)))
  refine ⟨fun x hx ↦ (fa x hx).contDiffAt.contDiffWithinAt,fun x hx ↦ ⟨(he x hx).2.1,?_⟩⟩
  have hin : HasFDerivAt I (ContinuousLinearMap.inr ℝ ℝ (GenericWeightedState s)) x :=
    (hasFDerivAt_const (x:=x) (c:=q)).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have hd := (he x hx).1.differentiableAt.hasFDerivAt.comp x hin
  have ht := (fa x hx).differentiableAt.hasFDerivAt.sub
    ((hasFDerivAt_id (𝕜:=ℝ) x).add ((ga x hx).differentiableAt.hasFDerivAt.const_smul (n:ℝ)⁻¹))
  have eq : fderiv ℝ (F n) x-(1+(n:ℝ)⁻¹ • fderiv ℝ G x)=
    (fderiv ℝ E (q,x)).comp (ContinuousLinearMap.inr ℝ ℝ (GenericWeightedState s)) := ht.unique hd
  change ‖fderiv ℝ (F n) x-(1+(n:ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ _
  rw [eq]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans ?_ (he x hx).2.2)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (GenericWeightedState s)) (norm_nonneg (fderiv ℝ E (q,x)))

end ForsytheKrylov.SignedRecovery
