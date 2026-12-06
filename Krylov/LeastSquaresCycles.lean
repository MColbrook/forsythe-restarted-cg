module
public import Krylov.LeastSquares
public import Krylov.ResidualDecay
public import Krylov.DirectionMap

/-! Fresh LSQR and LSMR cycles on the range of the adjoint. All correction
spaces start from the current normal residual. -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped BigOperators Topology InnerProductSpace
namespace KrylovAnalysis.LeastSquares
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

def corrections (C : E →ₗ[𝕜] F) (r : F) (s : ℕ) : Set C.adjoint.range :=
  {u | ∃ α : Fin s → 𝕜, u=∑ j, α j • (((normal C).toLinearMap)^j.val) (g C r)}

def rangeResidual (C : E →ₗ[𝕜] F) (r : F) := C.range.orthogonalProjectionOnto r
def nullResidual (C : E →ₗ[𝕜] F) (r : F) := r-C.range.starProjection r

theorem projected_update (C : E →ₗ[𝕜] F) (r : F) (u : C.adjoint.range) :
    rangeResidual C (r-C u) = rangeResidual C r-rangeEquiv C u := by
  apply Subtype.ext
  simp [rangeResidual, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self C (u:E))]
  rfl

theorem normal_update (C : E →ₗ[𝕜] F) (r : F) (u : C.adjoint.range) :
    g C (r-C u) = g C r-normal C u := by
  apply Subtype.ext
  simp [g,normal_action]

theorem data_energy (C : E →ₗ[𝕜] F) (r : F) (u : C.adjoint.range) :
    ‖r-C u‖^2 = ‖nullResidual C r‖^2 + ‖rangeEquiv C ((normal C).symm (g C r)-u)‖^2 := by
  have hperp := C.range.sub_starProjection_mem_orthogonal r
  let p := rangeEquiv C ((normal C).symm (g C r)-u)
  have he : (p:F) = C.range.starProjection (r-C u) := by
    change ((rangeEquiv C ((normal C).symm (g C r)-u)):F) = _
    rw [map_sub,← projected_residual]
    change ((rangeResidual C r-rangeEquiv C u:C.range):F) = _
    rw [← projected_update,rangeResidual,Submodule.coe_orthogonalProjectionOnto_apply]
  have hsplit : r-C u = nullResidual C r + (p:F) := by
    rw [he,nullResidual,← fixed_component C r (u:E)]
    abel
  rw [hsplit]
  change ‖nullResidual C r+(p:F)‖^2=‖nullResidual C r‖^2+‖(p:F)‖^2
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (nullResidual C r) p.val
    ((C.range.mem_orthogonal' _).mp hperp p.val p.property)

theorem data_quadratic (C : E →ₗ[𝕜] F) (u : C.adjoint.range) :
    ‖rangeEquiv C u‖^2 = RCLike.re (inner 𝕜 u (normal C u)) := by
  change ‖C (u:E)‖^2 = RCLike.re (inner 𝕜 (u:E) (normal C u : E))
  rw [normal_action,LinearMap.adjoint_inner_right,@norm_sq_eq_re_inner 𝕜]

def objective (C : E →ₗ[𝕜] F) (normalNorm : Bool) (r : F) :=
  if normalNorm then ‖g C r‖^2 else ‖r‖^2

def cycle (C : E →ₗ[𝕜] F) (normalNorm : Bool) (s : ℕ) (r r' : F) :=
  ∃ u ∈ corrections C r s, r'=r-C u ∧
    ∀ v ∈ corrections C r s, objective C normalNorm r' ≤ objective C normalNorm (r-C v)

/-- In LSQR the objective is the squared error in the restricted normal
matrix norm. In LSMR it is the squared Euclidean normal residual. -/
theorem range_cycle (C : E →ₗ[𝕜] F) (b : Bool) (s : ℕ) (r r' : F) :
    cycle C b s r r' ↔ ∃ u ∈ corrections C r s, r'=r-C u ∧
    let B := normal C
    let e := B.symm (g C r)
    let f := fun v => if b then ‖g C r-B v‖^2 else RCLike.re (inner 𝕜 (e-v) (B (e-v)))
    ∀ v ∈ corrections C r s, f u ≤ f v := by
  constructor <;> rintro ⟨u,hu,rfl,hm⟩ <;> refine ⟨u,hu,rfl,fun v hv => ?_⟩ <;>
    have hh := hm v hv <;> cases b <;>
    simpa only [objective,Bool.false_eq_true,ite_false,ite_true,normal_update,data_energy,data_quadratic,add_le_add_iff_left] using hh

theorem first_direction (C : E →ₗ[𝕜] F) (r : F) {s : ℕ} (hs : 1 ≤ s) (c : 𝕜) :
    c • g C r ∈ corrections C r s := by
  classical
  let i : Fin s := ⟨0,hs⟩
  refine ⟨Pi.single i c,?_⟩
  rw [Finset.sum_eq_single i]
  · simp [i]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem data_positive (C : E →ₗ[𝕜] F) {v : C.range} (hv : v ≠ 0) :
    0 < RCLike.re (inner 𝕜 v (rangeEquiv C (adjRange C v))) := by
  change 0 < RCLike.re (inner 𝕜 (v:F) (C (adjRange C v:E)))
  rw [adjRange_apply,← LinearMap.adjoint_inner_left,← norm_sq_eq_re_inner]
  apply sq_pos_of_pos (norm_pos_iff.mpr _)
  exact fun hz => hv ((adjRange C).injective (Subtype.ext (by rw [adjRange_apply,map_zero]; exact hz)))

theorem decay (C : E →ₗ[𝕜] F) (b : Bool) {s : ℕ} (hs : 1 ≤ s) (r : ℕ → F)
    (hr : ∀ k, cycle C b s (r k) (r (k+1))) :
    Tendsto (fun k => g C (r k)) atTop (𝓝 0) ∧
    Tendsto r atTop (𝓝 (nullResidual C (r 0))) := by
  let p := fun k => rangeResidual C (r k)
  let z := fun k => g C (r k)
  have hpz (k : ℕ) : adjRange C (p k) = z k := by
    apply Subtype.ext
    rw [adjRange_apply]; exact adj_project C _
  have hfixed (k : ℕ) : nullResidual C (r k) = nullResidual C (r 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨u,_,h,_⟩ := hr k
      rw [h]; exact (fixed_component C _ (u:E)).trans ih
  have hz : Tendsto z atTop (𝓝 0) := by
    cases b
    · let D := ((adjRange C).trans (rangeEquiv C)).toLinearMap.toContinuousLinearMap
      have line (k) (c : ℝ) : ‖p (k+1)‖ ≤ ‖ResidualDecay.line D c (p k)‖ := by
        obtain ⟨u,_,he,hm⟩ := hr k
        let v := (c:𝕜) • z k
        have hmin := hm v (first_direction C _ hs (c:𝕜))
        rw [he] at hmin
        simp only [objective,Bool.false_eq_true,ite_false,data_energy,add_le_add_iff_left,map_sub,
          ← projected_residual] at hmin
        have hstep : p (k+1) = p k-rangeEquiv C u := by change rangeResidual C _ = _; rw [he,projected_update]
        rw [hstep,ResidualDecay.line]
        apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
        change ‖p k-rangeEquiv C u‖^2 ≤ ‖p k-(c:𝕜) • rangeEquiv C (adjRange C (p k))‖^2
        rw [hpz,← map_smul]
        exact hmin
      have hp := (ResidualDecay.geometric D (fun _ h => data_positive C h) p line).choose_spec.2.2.2
      have h := (adjRange C).toLinearMap.continuous_of_finiteDimensional.continuousAt.tendsto.comp hp
      simpa only [Function.comp_def,LinearEquiv.coe_coe,hpz,map_zero] using h
    · let B := (normal C).toLinearMap.toContinuousLinearMap
      have line (k) (c : ℝ) : ‖z (k+1)‖ ≤ ‖ResidualDecay.line B c (z k)‖ := by
        obtain ⟨_,_,_,hm⟩ := hr k
        have h := hm ((c:𝕜) • z k) (first_direction C _ hs (c:𝕜))
        apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
        change ‖g C (r (k+1))‖^2 ≤ ‖g C (r k)-(c:𝕜) • normal C (g C (r k))‖^2
        simpa only [objective,ite_true,normal_update,map_smul,z] using h
      exact (ResidualDecay.geometric B (fun _ h => strictly_positive C h) z line).choose_spec.2.2.2
  refine ⟨hz,?_⟩
  let J := (normal C).symm.trans (rangeEquiv C)
  have ht := continuous_subtype_val.continuousAt.tendsto.comp
    (J.toLinearMap.continuous_of_finiteDimensional.continuousAt.tendsto.comp hz)
  have hp : Tendsto (fun k => C.range.starProjection (r k)) atTop (𝓝 0) := by
    have h0 : (J 0:F) = 0 := by rw [map_zero]; rfl
    change Tendsto (fun k => (rangeEquiv C ((normal C).symm (g C (r k))) : F)) atTop (𝓝 (J 0:F)) at ht
    simpa only [← projected_residual,Submodule.coe_orthogonalProjectionOnto_apply,h0] using ht
  convert hp.add_const (nullResidual C (r 0)) using 1
  · funext k; rw [← hfixed k,nullResidual]; abel
  · simp

end KrylovAnalysis.LeastSquares
