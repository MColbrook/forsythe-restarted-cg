module

public import RestartedCG.ProjectionRankStabilityStatement

@[expose] public section


namespace ForsytheCG

theorem projectionRankStability : ProjectionRankStability := by
  intro E _ _ _ P Q hP hQ hd
  have hle (P Q : E →L[ℂ] E) (hP : ∀ x, P (P x) = P x) (hd : ‖P-Q‖ < 1) :
      Module.finrank ℂ P.toLinearMap.range ≤ Module.finrank ℂ Q.toLinearMap.range := by
    let U := P.toLinearMap.range
    let W := Q.toLinearMap.range
    let L : U →ₗ[ℂ] W := (Q.toLinearMap.comp U.subtype).codRestrict W (fun u ↦ ⟨u, rfl⟩)
    have hfix (u : E) (hu : u ∈ U) : P u = u := by
      obtain ⟨v, rfl⟩ := hu
      exact hP v
    have hker (u : E) (hu : u ∈ U) (hqu : Q u = 0) : u = 0 := by
      by_contra hzero
      have he : (P-Q) u = u := by rw [ContinuousLinearMap.sub_apply, hfix u hu, hqu, sub_zero]
      have hCap := (P-Q).le_opNorm u
      rw [he] at hCap
      have hlt := hCap.trans_lt (mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr hzero))
      rw [one_mul] at hlt
      exact (lt_irrefl _ hlt)
    apply LinearMap.finrank_le_finrank_of_injective (f := L)
    intro u v huv
    have he : Q (u : E) = Q (v : E) := congrArg Subtype.val huv
    have hz : Q ((u : E) - (v : E)) = 0 := by rw [map_sub, he, sub_self]
    apply Subtype.ext
    exact sub_eq_zero.mp (hker _ (U.sub_mem u.property v.property) hz)
  exact le_antisymm (hle P Q hP hd) (hle Q P hQ (by simpa only [norm_sub_rev] using hd))

end ForsytheCG
