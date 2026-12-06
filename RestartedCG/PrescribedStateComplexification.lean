module

public import RestartedCG.PrescribedStateComplexificationStatement

@[expose] public section


namespace ForsytheCG

open scoped BigOperators

theorem prescribedStateComplexification : PrescribedStateComplexification := by
  intro C A e E Ac
  let M := LinearMap.toMatrix' A.toLinearMap
  have hA (u : Fin 7 → ℝ) : M.mulVec u = A u := LinearMap.toMatrix'_mulVec _ _
  refine ⟨?_,?_,?_⟩
  · intro v
    apply WithLp.ofLp_injective
    change (Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℂ) (M.map Complex.ofRealHom) (E v)).ofLp = _
    rw [Matrix.ofLp_toEuclideanCLM]
    rfl
  · intro v
    apply WithLp.ofLp_injective
    funext i
    rw [C.ofReal_apply,show (Ac (C.ofReal v)).ofLp = (M.map Complex.ofRealHom).mulVec (C.ofReal v).ofLp
      from Matrix.ofLp_toEuclideanCLM _ _]
    change ((A v.ofLp i : ℝ) : ℂ) = _
    rw [← hA]
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,C.ofReal_apply,Complex.ofReal_mul,Complex.ofReal_sum]
    rfl
  · intro v
    apply WithLp.ofLp_injective
    funext i
    rw [C.conj_apply,show (Ac v).ofLp = (M.map Complex.ofRealHom).mulVec v.ofLp
      from Matrix.ofLp_toEuclideanCLM _ _,
      show (Ac (C.conj v)).ofLp = (M.map Complex.ofRealHom).mulVec (C.conj v).ofLp
      from Matrix.ofLp_toEuclideanCLM _ _]
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,C.conj_apply]
    change (starRingEnd ℂ) (∑ j, ((M i j : ℝ) : ℂ)*v.ofLp j) =
      ∑ j, ((M i j : ℝ) : ℂ)*(starRingEnd ℂ) (v.ofLp j)
    simp only [map_sum,map_mul,Complex.conj_ofReal]

end ForsytheCG
