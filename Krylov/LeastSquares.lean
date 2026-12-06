module
public import Mathlib

/-! Normal, projected and full residuals for a possibly rank-deficient rectangular operator. -/
@[expose] public section
noncomputable section
open Filter
open scoped InnerProductSpace Topology
namespace KrylovAnalysis.LeastSquares
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

def restricted (C : E →ₗ[𝕜] F) : C.adjoint.range →ₗ[𝕜] C.range where
  toFun x := ⟨C x,LinearMap.mem_range_self _ _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem restricted_injective (C : E →ₗ[𝕜] F) : Function.Injective (restricted C) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have he : (x : E) ∈ C.ker := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  have ho : (x : E) ∈ C.kerᗮ := C.orthogonal_ker.symm ▸ x.property
  have hzero := (Submodule.disjoint_def.mp C.ker.orthogonal_disjoint) x.val he ho
  exact Subtype.ext hzero

theorem restricted_surjective (C : E →ₗ[𝕜] F) : Function.Surjective (restricted C) := by
  rintro ⟨_,x,rfl⟩
  let S := C.adjoint.range
  let u := S.orthogonalProjectionOnto x
  have hx : x-u.val ∈ C.ker := by
    have h := S.sub_starProjection_mem_orthogonal x
    simpa only [u,Submodule.coe_orthogonalProjectionOnto_apply,S,LinearMap.orthogonal_range,LinearMap.adjoint_adjoint] using h
  refine ⟨u,Subtype.ext ?_⟩
  change C u.val = C x
  apply Eq.symm
  exact sub_eq_zero.mp (by simpa only [map_sub] using LinearMap.mem_ker.mp hx)

def rangeEquiv (C : E →ₗ[𝕜] F) : C.adjoint.range ≃ₗ[𝕜] C.range :=
  LinearEquiv.ofBijective (restricted C) ⟨restricted_injective C,restricted_surjective C⟩

theorem adj_project (C : E →ₗ[𝕜] F) (r : F) :
    C.adjoint (C.range.orthogonalProjectionOnto r) = C.adjoint r := by
  have hh := C.range.sub_starProjection_mem_orthogonal r
  rw [C.orthogonal_range] at hh
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact (sub_eq_zero.mp (by simpa only [map_sub] using LinearMap.mem_ker.mp hh)).symm

def adjOnRange (C : E →ₗ[𝕜] F) : C.range →ₗ[𝕜] C.adjoint.range where
  toFun x := ⟨C.adjoint x,LinearMap.mem_range_self _ _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def adjRange (C : E →ₗ[𝕜] F) : C.range ≃ₗ[𝕜] C.adjoint.range := by
  apply LinearEquiv.ofBijective (adjOnRange C)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have he : (x : F) ∈ C.adjoint.ker := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    rw [← C.orthogonal_range] at he
    exact Subtype.ext (Submodule.disjoint_def.mp C.range.orthogonal_disjoint x.val x.property he)
  · rintro ⟨_,r,rfl⟩
    exact ⟨C.range.orthogonalProjectionOnto r,Subtype.ext (adj_project C r)⟩

theorem adjRange_apply (C : E →ₗ[𝕜] F) (v : C.range) : (adjRange C v : E) = C.adjoint v := rfl

def normal (C : E →ₗ[𝕜] F) : C.adjoint.range ≃ₗ[𝕜] C.adjoint.range :=
  (rangeEquiv C).trans (adjRange C)

theorem normal_action (C : E →ₗ[𝕜] F) (u : C.adjoint.range) :
    (normal C u : E) = C.adjoint (C u) := adjRange_apply _ _

theorem strictly_positive (C : E →ₗ[𝕜] F) {v : C.adjoint.range} (hv : v ≠ 0) :
    0 < RCLike.re (inner 𝕜 v (normal C v)) := by
  change 0 < RCLike.re (inner 𝕜 (v : E) (normal C v : E))
  rw [normal_action, LinearMap.adjoint_inner_right, ← norm_sq_eq_re_inner]
  apply sq_pos_of_pos
  exact norm_pos_iff.mpr fun hz => hv (restricted_injective C (show restricted C v = restricted C 0 from
    Subtype.ext (by change C _ = C _; simpa using hz)))

def g (C : E →ₗ[𝕜] F) (r : F) : C.adjoint.range := ⟨C.adjoint r,LinearMap.mem_range_self _ _⟩

theorem projected_residual (C : E →ₗ[𝕜] F) (r : F) :
    C.range.orthogonalProjectionOnto r = rangeEquiv C ((normal C).symm (g C r)) := by
  apply (adjRange C).injective
  change _ = normal C ((normal C).symm (g C r))
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext ((adjRange_apply _ _).trans (adj_project C r))

theorem fixed_component (C : E →ₗ[𝕜] F) (b : F) (x : E) :
    (b-C x) - C.range.starProjection (b-C x) = b-C.range.starProjection b := by
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)]
  abel

theorem inconsistent_limit (C : E →ₗ[𝕜] F) (b : F) (x : ℕ → E)
    (hg : Tendsto (fun k => g C (b-C (x k))) atTop (𝓝 0)) :
    Tendsto (fun k => b-C (x k)) atTop (𝓝 (b-C.range.starProjection b)) := by
  let J := (normal C).symm.trans (rangeEquiv C)
  have hp := (continuous_subtype_val.continuousAt.tendsto.comp (J.toLinearMap.continuous_of_finiteDimensional.continuousAt.tendsto.comp hg))
  have hP : Tendsto (fun k => C.range.starProjection (b-C (x k))) atTop (𝓝 0) := by
    have h0 : (J 0 : F) = 0 := by rw [map_zero]; rfl
    change Tendsto (fun k => (rangeEquiv C ((normal C).symm (g C (b-C (x k)))) : F)) atTop (𝓝 (J 0 : F)) at hp
    simpa only [← projected_residual,Submodule.coe_orthogonalProjectionOnto_apply,h0] using hp
  have hlim := hP.add_const (b-C.range.starProjection b)
  convert hlim using 1
  · funext k; rw [← fixed_component C b (x k)]; abel
  · simp

end KrylovAnalysis.LeastSquares
