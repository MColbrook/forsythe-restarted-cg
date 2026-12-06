module
public import Krylov.HermitianCompletionContract
public import Krylov.OnePhysical

@[expose] public section
noncomputable section
open Filter WithLp
open scoped Topology
namespace ForsytheKrylov.HermitianCompletion
open ClassificationTarget MatrixOperator NormalProjection

private theorem ofLp_unit {n : ℕ} (r : CVec n) :
    ofLp (unitVector (embed r)) = direction r := by
  funext i
  change ((‖embed r‖⁻¹ : ℝ) : ℂ) * r i = (length r)⁻¹ • r i
  rw [norm_embed]
  rfl

theorem matrixOneStep : HermitianCompletionContract.MatrixOneStep := by
  intro n A b x hA hu hm
  dsimp only
  let r := fun k => residual A b (x k)
  by_cases hz : ∃ k, r k = 0
  · exact Or.inl hz
  obtain ⟨p,hp⟩ := MatrixOperator.run A b x hm (not_exists.mp hz)
  have hn (k : ℕ) : embed (r k) ≠ 0 :=
    fun h => hz ⟨k, congrArg ofLp h⟩
  rcases OnePhysical.one (op A) (selfAdjoint hA) (invertible hu)
      (fun k => embed (r k)) p hp hn with ⟨K,hK⟩ | h
  · refine Or.inr (Or.inl ⟨K,fun k hk => ?_⟩)
    have he : r k = r K := congrArg ofLp (hK k hk)
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hu)
    exact sub_right_inj.mp he
  · obtain ⟨ρ,a,d,e,o,hρ,hρ1,hlim,hbound,had,he,ho,hes,hos,ha,hd,hmix⟩ := h
    refine Or.inr (Or.inr ⟨ρ,a,d,ofLp e,ofLp o,hρ,hρ1,?_,?_,had,?_,?_,hes,hos,ha,hd,hmix⟩)
    · simpa only [norm_embed] using hlim
    · simpa only [norm_embed] using hbound
    · simpa only [Function.comp_def,ofLp_unit] using
        (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).continuousAt.tendsto.comp he
    · simpa only [Function.comp_def,ofLp_unit] using
        (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).continuousAt.tendsto.comp ho

#print axioms matrixOneStep
end ForsytheKrylov.HermitianCompletion
