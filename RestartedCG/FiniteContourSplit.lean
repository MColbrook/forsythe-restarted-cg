module

public import RestartedCG.FiniteContourSplitStatement
public import RestartedCG.ContourProjector
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section


open Set Metric

namespace ForsytheCG

set_option maxHeartbeats 800000 in
theorem finiteContourSplit : FiniteContourSplit := by
  classical
  intro E _ _ _ _ ι _ A R c r P hr hDisj hR hOutside
  let AL : E →ₗ[ℂ] E := A
  have hComplete : (⨆ eig : ℂ, Module.End.maxGenEigenspace AL eig) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top AL
  have hGen (eig : ℂ) (x : E) (hx : x ∈ Module.End.maxGenEigenspace AL eig) :
      ∃ m : ℕ, ((A - eig • (1 : E →L[ℂ] E))^m) x = 0 := by
    obtain ⟨m, hm⟩ := (Module.End.mem_genEigenspace_top.mp hx)
    refine ⟨m, ?_⟩
    have hcoe : (((A - eig • (1 : E →L[ℂ] E))^m : E →L[ℂ] E) : E →ₗ[ℂ] E) =
        (AL - eig • 1)^m := by
      rw [ContinuousLinearMap.coe_pow, ContinuousLinearMap.coe_sub, ContinuousLinearMap.coe_smul,
        ContinuousLinearMap.coe_one]
    change ((A - eig • (1 : E →L[ℂ] E))^m) x = 0
    rw [← hcoe] at hm
    exact hm
  have hEq (F G : E →L[ℂ] E)
      (h : ∀ eig, ∀ x ∈ Module.End.maxGenEigenspace AL eig, F x = G x) : F = G := by
    have hker : (⨆ eig : ℂ, Module.End.maxGenEigenspace AL eig) ≤ (F-G).toLinearMap.ker := by
      apply iSup_le
      intro eig x hx
      change F x - G x = 0
      exact sub_eq_zero.mpr (h eig x hx)
    rw [hComplete] at hker
    ext x
    have he := hker (show x ∈ (⊤ : Submodule ℂ E) from trivial)
    change F x - G x = 0 at he
    exact sub_eq_zero.mp he
  have hCircOutside (i : ι) (z : ℂ) (hz : z ∈ sphere (c i) (r i)) : ∀ j, z ∉ ball (c j) (r j) := by
    intro j hj
    by_cases hij : i = j
    · subst j
      exact (lt_irrefl _ ) ((mem_sphere.mp hz).symm ▸ mem_ball.mp hj)
    · exact Set.disjoint_left.mp (hDisj i j hij) (sphere_subset_closedBall hz) (ball_subset_closedBall hj)
  have hOutsideZero (eig : ℂ) (x : E) (hx : x ∈ Module.End.maxGenEigenspace AL eig)
      (hb : ∀ i, eig ∉ ball (c i) (r i)) : x = 0 := by
    obtain ⟨m, hm⟩ := hGen eig x hx
    let N := A - eig • (1 : E →L[ℂ] E)
    have hN (v : E) (hv : N v = 0) : v = 0 := by
      have he := hOutside eig hb v
      have he' : (eig • (1 : E →L[ℂ] E) - A) v = -N v := by simp [N, neg_sub]
      rw [he', hv, neg_zero, map_zero] at he
      exact he.symm
    induction m with
    | zero => simpa using hm
    | succ m ih =>
      have hApp : (N^(m+1)) x = N ((N^m) x) := by rw [pow_succ']; rfl
      exact ih (hN _ (hApp ▸ hm))
  have hAction (eig : ℂ) (x : E) (hx : x ∈ Module.End.maxGenEigenspace AL eig) (i : ι) :
      P i x = if eig ∈ ball (c i) (r i) then x else 0 := by
    by_cases hp : ∀ j, eig ∉ ball (c j) (r j)
    · rw [hOutsideZero eig x hx hp]; simp
    · push Not at hp
      obtain ⟨j, hj⟩ := hp
      have hEig : eig ∉ sphere (c i) (r i) := fun hz ↦ hCircOutside i eig hz j hj
      obtain ⟨m, hm⟩ := hGen eig x hx
      exact contourProjector E A R (c i) eig (r i) x m (hr i) hEig hm (hR i)
        (fun z hz ↦ hOutside z (hCircOutside i z hz))
  have hEither (eig : ℂ) (x : E) (hx : x ∈ Module.End.maxGenEigenspace AL eig) :
      x = 0 ∨ ∃ i, eig ∈ ball (c i) (r i) ∧ ∀ j, j ≠ i → eig ∉ ball (c j) (r j) := by
    by_cases hp : ∀ i, eig ∉ ball (c i) (r i)
    · exact Or.inl (hOutsideZero eig x hx hp)
    · push Not at hp
      obtain ⟨i, hi⟩ := hp
      exact Or.inr ⟨i, hi, fun j hj hn ↦ Set.disjoint_left.mp (hDisj j i hj)
        (ball_subset_closedBall hn) (ball_subset_closedBall hi)⟩
  have hAgen (eig : ℂ) (x : E) (hx : x ∈ Module.End.maxGenEigenspace AL eig) :
      A x ∈ Module.End.maxGenEigenspace AL eig := by
    obtain ⟨m, hm⟩ := hGen eig x hx
    apply Module.End.mem_genEigenspace_top.mpr
    let N := A - eig • (1 : E →L[ℂ] E)
    have hComm : Commute A N := (Commute.refl A).sub_right ((Commute.one_right A).smul_right eig)
    have he : (N^m) (A x) = A ((N^m) x) := congrArg (fun f : E →L[ℂ] E ↦ f x) (hComm.pow_right m).symm.eq
    refine ⟨m, ?_⟩
    have hcoe : ((N^m : E →L[ℂ] E) : E →ₗ[ℂ] E) = (AL - eig • 1)^m := by
      rw [ContinuousLinearMap.coe_pow]
      rfl
    rw [← hcoe]
    change (N^m) (A x) = 0
    rw [he, hm, map_zero]
  refine ⟨hEq _ _ ?_, fun i ↦ ⟨hEq _ _ ?_, hEq _ _ ?_⟩, fun i j hij ↦ hEq _ _ ?_⟩
  · intro eig x hx
    rcases hEither eig x hx with rfl | ⟨i, hi, hrest⟩
    · simp
    · rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply, Finset.sum_eq_single i,
        hAction eig x hx i, if_pos hi]
      · intro j _ hj
        rw [hAction eig x hx j, if_neg (hrest j hj)]
      · exact fun hi' ↦ (hi' (Finset.mem_univ i)).elim
  · intro eig x hx
    change P i (P i x) = P i x
    by_cases he : eig ∈ ball (c i) (r i)
    · simp only [hAction eig x hx i, if_pos he]
    · simp only [hAction eig x hx i, if_neg he, map_zero]
  · intro eig x hx
    change A (P i x) = P i (A x)
    by_cases he : eig ∈ ball (c i) (r i)
    · rw [hAction eig x hx i, hAction eig (A x) (hAgen eig x hx) i, if_pos he, if_pos he]
    · rw [hAction eig x hx i, hAction eig (A x) (hAgen eig x hx) i, if_neg he, if_neg he, map_zero]
  · intro eig x hx
    change P i (P j x) = 0
    by_cases he : eig ∈ ball (c j) (r j)
    · have hni : eig ∉ ball (c i) (r i) := fun h ↦
        Set.disjoint_left.mp (hDisj i j hij) (ball_subset_closedBall h) (ball_subset_closedBall he)
      rw [hAction eig x hx j, if_pos he, hAction eig x hx i, if_neg hni]
    · rw [hAction eig x hx j, if_neg he, map_zero]

end ForsytheCG
