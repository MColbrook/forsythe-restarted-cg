module

public import RestartedCG.PrescribedMaxProjectorsStatement
public import RestartedCG.PrescribedStateComplexification
public import RestartedCG.FiniteMaxComplexification
public import RestartedCG.QuarticExampleProjector
public import RestartedCG.PrescribedComplexVectorCoordinates

@[expose] public section


namespace ForsytheCG

private theorem algEquiv_list_prod {A B : Type*} [Ring A] [Ring B]
    [Algebra ℂ A] [Algebra ℂ B] (U : A ≃ₐ[ℂ] B) (l : List A) :
    U l.prod = (l.map U).prod := by
  induction l with
  | nil => simp
  | cons A l ih => simp only [List.prod_cons,List.map_cons,map_mul,ih]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem prescribedMaxProjectors : PrescribedMaxProjectors := by
  classical
  intro d hd J Jc b ell Z Jm P Q hJ hNorm hCoord hAction hSum hLR
  let T := prescribedComplexStateEquiv
  let U := T.conjContinuousAlgEquiv.toAlgEquiv
  have hApp (A : Z →L[ℂ] Z) (x : Z) : U A (T x) = T (A x) := by
    change T (A (T.symm (T x))) = _
    rw [T.symm_apply_apply]
  have hUJ : U Jm = Jc := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := T.surjective x
    rw [hApp,hJ]
    exact ((prescribedStateComplexification (prescribedComplexVectorCoordinates 7) J).1 y).symm
  have hUQ (i : Fin 7) : U (Q i) = P i := by
    have hId : U (ContinuousLinearMap.id ℂ (Fin 7 → ℂ)) =
        ContinuousLinearMap.id ℂ (PeriodicComplexVector 7) := map_one U
    unfold Q P prescribedPolynomialProjector
    rw [algEquiv_list_prod U,List.map_ofFn]
    simp only [Function.comp_def,map_smul,map_sub,hId,hUJ]
  have hQApp (i : Fin 7) (x : Z) : Q i x = ell i (T x) • T.symm (b i) := by
    apply T.injective
    rw [← hApp,hUQ,hAction,map_smul,T.apply_symm_apply]
  have hQN : ‖Jm‖ ≤ supplementDyadic 3000010 := by
    obtain ⟨C,hC,hIso,_,_⟩ := finiteMaxComplexification 7
    have he : ‖C J‖ = ‖J‖ := by
      simpa only [map_zero,dist_eq_norm,sub_zero] using hIso.dist_eq J 0
    change ‖complexifyMaxMatrix 7 J‖ ≤ _
    rw [← hC,he]
    exact hNorm.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine ⟨?_,?_,?_,?_,fun i ↦ (prescribedFourierProjectorNorm d hd Z Jm hQN i).le⟩
  · apply U.injective
    simpa only [map_sum,hUQ,map_one] using hSum
  · intro i
    constructor <;> apply U.injective
    · simpa only [map_mul,map_smul,hUJ,hUQ] using (hLR i).1
    · simpa only [map_mul,map_smul,hUJ,hUQ] using (hLR i).2
  · intro i j
    apply ContinuousLinearMap.ext
    intro x
    change Q i (Q j x) = _
    rw [hQApp,hQApp j,map_smul,T.apply_symm_apply,map_smul,hCoord]
    by_cases hij : i = j
    · subst j
      simp [hQApp]
    · simp [hij]
  · intro i
    have heq : (Q i).toLinearMap.range = Submodule.span ℂ {T.symm (b i)} := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        change Q i x ∈ _
        rw [hQApp]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · apply Submodule.span_le.mpr
        intro x hx
        have hx' : x = T.symm (b i) := hx
        subst x
        refine ⟨T.symm (b i),?_⟩
        change Q i (T.symm (b i)) = _
        simp [hQApp,hCoord]
    rw [heq]
    exact finrank_span_singleton (fun h ↦ b.ne_zero i (T.symm.injective (by simpa only [map_zero] using h)))

end ForsytheCG

#print axioms ForsytheCG.prescribedMaxProjectors
