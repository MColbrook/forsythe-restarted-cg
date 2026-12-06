module

public import RestartedCG.ProjectionSumRanksStatement

@[expose] public section


namespace ForsytheCG

theorem projectionSumRanks : ProjectionSumRanks := by
  classical
  intro K E ι _ _ _ _ _ P hP hOrth
  let U := fun i ↦ (P i).range
  let V := (∑ i, P i).range
  let S : E →ₗ[K] E := ∑ i, P i
  have hOwn (i : ι) (x : U i) : P i (x : E) = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact congrArg (fun P : E →ₗ[K] E ↦ P y) (hP i)
  have hCross (i j : ι) (hij : i ≠ j) (x : U j) : P i (x : E) = 0 := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact congrArg (fun P : E →ₗ[K] E ↦ P y) (hOrth i j hij)
  have hIdem : S * S = S := by
    ext x
    change (∑ i, P i) ((∑ j, P j) x) = (∑ i, P i) x
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum, Finset.sum_eq_single i]
    · exact congrArg (fun Q : E →ₗ[K] E ↦ Q x) (hP i)
    · intro j _ hj
      exact congrArg (fun Q : E →ₗ[K] E ↦ Q x) (hOrth i j (Ne.symm hj))
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  let L₀ : (∀ i, U i) →ₗ[K] E := ∑ i, (U i).subtype.comp (LinearMap.proj i)
  have hL₀ (v : ∀ i, U i) : L₀ v = ∑ i, (v i : E) := by
    simp [L₀, LinearMap.sum_apply]
  have hL₁ (v : ∀ i, U i) : L₀ v ∈ V := by
    refine ⟨L₀ v, ?_⟩
    change S (L₀ v) = L₀ v
    rw [hL₀, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, P j) (v i : E) = (v i : E)
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · exact hOwn i (v i)
    · exact fun j _ hj ↦ hCross j i hj (v i)
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  let L := L₀.codRestrict V hL₁
  let R : V →ₗ[K] (∀ i, U i) := LinearMap.pi (fun i ↦
    ((P i).comp V.subtype).codRestrict (U i) (fun x ↦ ⟨x, rfl⟩))
  have hRL (v : ∀ i, U i) : R (L v) = v := by
    funext i
    apply Subtype.ext
    change P i (L₀ v) = v i
    rw [hL₀, map_sum, Finset.sum_eq_single i]
    · exact hOwn i (v i)
    · exact fun j _ hj ↦ hCross i j (Ne.symm hj) (v j)
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  have hLR (x : V) : L (R x) = x := by
    apply Subtype.ext
    change L₀ (R x) = x
    rw [hL₀]
    change (∑ i, P i (x : E)) = (x : E)
    rw [← LinearMap.sum_apply]
    change S (x : E) = x
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact congrArg (fun Q : E →ₗ[K] E ↦ Q y) hIdem
  let e : (∀ i, U i) ≃ₗ[K] V := { L with invFun := R, left_inv := hRL, right_inv := hLR }
  exact e.finrank_eq.symm.trans (Module.finrank_pi_fintype K)

end ForsytheCG
