module

public import RestartedCG.FiniteContourCalculusStatement
public import RestartedCG.ContourCalculusStep
public import RestartedCG.FiniteContourSplit

@[expose] public section


open Set Metric

namespace ForsytheCG

private theorem contourDslopeProduct (a : ℂ) (f g : ℂ → ℂ)
    (h : DifferentiableAt ℂ f a ∧ DifferentiableAt ℂ g a) :
    dslope (f*g) a = g a • dslope f a + f * dslope g a := by
  funext z
  by_cases hz : z = a
  · subst z
    simp only [dslope_same, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [(h.1.hasDerivAt.mul h.2.hasDerivAt).deriv]
    ring
  · simp only [dslope_of_ne _ hz, slope, vsub_eq_sub, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem contourDslopeId (a : ℂ) : dslope (id : ℂ → ℂ) a = 1 := by
  funext z
  by_cases hz : z = a
  · subst z
    simp
  · simp [dslope_of_ne _ hz, slope, sub_ne_zero.mpr hz]

private theorem contourFunction_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) (hr : 0 ≤ r) (f g : ℂ → ℂ)
    (hR : ContinuousOn R (sphere c r)) (hf : ContinuousOn f (sphere c r))
    (hg : ContinuousOn g (sphere c r)) :
    contourFunction R c r (f+g) = contourFunction R c r f + contourFunction R c r g := by
  simp only [contourFunction, Pi.add_apply, add_smul]
  exact normalizedContourIntegral_add _ _ c r hr (hf.smul hR) (hg.smul hR)

private theorem contourFunction_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (b : ℂ) :
    contourFunction R c r (b • f) = b • contourFunction R c r f := by
  simp only [contourFunction, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact normalizedContourIntegral_smul _ c r b

set_option maxHeartbeats 1500000 in
theorem finiteContourCalculus : FiniteContourCalculus := by
  classical
  intro E _ _ _ _ ι _ A R c r P Fᵢ F H hr hDisj hR hOutside
  let AL : E →ₗ[ℂ] E := A
  let N := fun a : ℂ ↦ A-a • (1 : E →L[ℂ] E)
  have hComplete : (⨆ a : ℂ, Module.End.maxGenEigenspace AL a) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top AL
  have hGen (a : ℂ) (x : E) (hx : x ∈ Module.End.maxGenEigenspace AL a) :
      ∃ m : ℕ, ((N a)^m) x = 0 := by
    obtain ⟨m, hm⟩ := Module.End.mem_genEigenspace_top.mp hx
    refine ⟨m, ?_⟩
    have hcoe : (((N a)^m : E →L[ℂ] E) : E →ₗ[ℂ] E) = (AL-a • 1)^m := by
      rw [ContinuousLinearMap.coe_pow, show ((N a : E →L[ℂ] E) : E →ₗ[ℂ] E) = AL-a • 1 from rfl]
    change ((N a)^m) x = 0
    rwa [← hcoe] at hm
  have hEq (U V : E →L[ℂ] E)
      (h : ∀ a x, x ∈ Module.End.maxGenEigenspace AL a → U x = V x) : U = V := by
    have hker : (⨆ a : ℂ, Module.End.maxGenEigenspace AL a) ≤ (U-V).toLinearMap.ker := by
      apply iSup_le
      intro a x hx
      change U x - V x = 0
      exact sub_eq_zero.mpr (h a x hx)
    rw [hComplete] at hker
    ext x
    have h := hker (show x ∈ (⊤ : Submodule ℂ E) from trivial)
    change U x - V x = 0 at h
    exact sub_eq_zero.mp h
  have hCirc (i : ι) (z : ℂ) (hz : z ∈ sphere (c i) (r i)) : ∀ j, z ∉ ball (c j) (r j) := by
    intro j hj
    by_cases hij : i = j
    · subst j
      exact (not_lt_of_ge (mem_sphere.mp hz).ge) (mem_ball.mp hj)
    · exact Set.disjoint_left.mp (hDisj i j hij) (sphere_subset_closedBall hz) (ball_subset_closedBall hj)
  have hZero (a : ℂ) (hna : ∀ i, a ∉ ball (c i) (r i))
      (m : ℕ) (x : E) (hx : ((N a)^m) x = 0) : x = 0 := by
    have hInj (v : E) (h : N a v = 0) : v = 0 := by
      have he := hOutside a hna v
      have he' : (a • (1 : E →L[ℂ] E)-A) v = -N a v := by simp [N, neg_sub]
      rw [he', h, neg_zero, map_zero] at he
      exact he.symm
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      apply ih
      apply hInj
      rwa [pow_succ'] at hx
  have hProjection := finiteContourSplit E ι A R c r hr hDisj hR hOutside
  have hOneᵢ (i : ι) : Fᵢ i 1 = P i := by simp [Fᵢ, P, contourFunction]
  have hOne : F 1 = 1 := by simp only [F, hOneᵢ]; exact hProjection.1
  have hAdd (f g : ℂ → ℂ) (hf : H f) (hg : H g) : F (f+g) = F f+F g := by
    change (∑ i, Fᵢ i (f+g)) = (∑ i, Fᵢ i f)+(∑ i, Fᵢ i g)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact contourFunction_add R (c i) (r i) (hr i).le f g (hR i)
      ((hf i).continuousOn.mono sphere_subset_closedBall)
      ((hg i).continuousOn.mono sphere_subset_closedBall)
  have hSM (f : ℂ → ℂ) (b : ℂ) : F (b • f) = b • F f := by
    change (∑ i, Fᵢ i (b • f)) = b • (∑ i, Fᵢ i f)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ contourFunction_smul R (c i) (r i) f b)
  have hStepᵢ (a : ℂ) (x : E) (f : ℂ → ℂ) (hf : H f) (i : ι) :
      Fᵢ i f x = f a • P i x+Fᵢ i (dslope f a) (N a x) :=
    contourCalculusStep E A R (c i) a (r i) f x (hr i).le (hf i) (hR i)
      (fun z hz ↦ hOutside z (hCirc i z hz))
  have hStep (a : ℂ) (x : E) (f : ℂ → ℂ) (hf : H f) :
      F f x = f a • x + F (dslope f a) (N a x) := by
    change (∑ i, Fᵢ i f) x = f a • x + (∑ i, Fᵢ i (dslope f a)) (N a x)
    simp only [ContinuousLinearMap.sum_apply]
    simp_rw [hStepᵢ a x f hf]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← ContinuousLinearMap.sum_apply, hProjection.1]
    rfl
  have hId : F id = A := by
    ext x
    rw [hStep 0 x id (fun _ ↦ analyticOnNhd_id), contourDslopeId, hOne]
    simp [N]
  refine ⟨hOne,hId,hAdd,hSM,?_,?_⟩
  · intro f g hf hg
    apply hEq
    intro a x hx
    obtain ⟨m,hm⟩ := hGen a x hx
    by_cases he : ∀ i, a ∉ ball (c i) (r i)
    · rw [hZero a he m x hm]
      simp
    · push Not at he
      obtain ⟨i, hi⟩ := he
      have hDer (f : ℂ → ℂ) (hf : H f) : DifferentiableAt ℂ f a :=
        (hf i a (ball_subset_closedBall hi)).differentiableAt
      clear hx
      revert f g hf hg x
      induction m with
      | zero =>
        intro f g hf hg x hm
        have hx : x = 0 := by simpa using hm
        simp [hx]
      | succ m ih =>
        intro f g hf hg x hm
        have hNx : ((N a)^m) (N a x) = 0 := by rwa [pow_succ] at hm
        have hf' : H (dslope f a) := fun j ↦ contourDslopeAnalytic a (hf j)
        have hg' : H (dslope g a) := fun j ↦ contourDslopeAnalytic a (hg j)
        have hsgf : H (g a • dslope f a) := by
          intro j z hz
          exact (show AnalyticAt ℂ (fun _ : ℂ ↦ g a) z from analyticAt_const).smul ((hf' j) z hz)
        have hfg' : H (f * dslope g a) := fun j ↦ (hf j).mul (hg' j)
        have hx₁ := ih f (dslope g a) hf hg' (N a x) hNx
        change F (f*g) x = F f (F g x)
        rw [hStep a x (f*g) (fun j ↦ (hf j).mul (hg j)),
          contourDslopeProduct a f g ⟨hDer f hf,hDer g hg⟩, hAdd _ _ hsgf hfg', hSM,
          hStep a x g hg, map_add, map_smul, hStep a x f hf]
        change (f a*g a) • x+(g a • F (dslope f a)+ F (f * dslope g a)) (N a x) = _
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
        rw [hx₁, smul_add, smul_smul, mul_comm (g a) (f a)]
        abel
  · intro i f hf
    have hPoint (a : ℂ) (x : E) (hx : x ∈ Module.End.maxGenEigenspace AL a) :
        F f (P i x) = Fᵢ i f x ∧ P i (F f x) = Fᵢ i f x := by
      obtain ⟨m,hm⟩ := hGen a x hx
      by_cases he : ∀ j, a ∉ ball (c j) (r j)
      · rw [hZero a he m x hm]
        simp
      push Not at he
      obtain ⟨j, hj⟩ := he
      have hPn (m : ℕ) (x : E) (hx : ((N a)^m) x = 0) (l : ι) :
          P l x = if a ∈ ball (c l) (r l) then x else 0 :=
        contourProjector E A R (c l) a (r l) x m (hr l)
          (fun hz ↦ hCirc l a hz j hj) hx (hR l) (fun z hz ↦ hOutside z (hCirc l z hz))
      have hVan (l : ι) (hl : a ∉ ball (c l) (r l)) (m : ℕ) :
          ∀ x : E, ((N a)^m) x = 0 → ∀ f, H f → Fᵢ l f x = 0 := by
        induction m with
        | zero =>
          intro x hx f _
          have he : x = 0 := by simpa using hx
          simp [he]
        | succ m ih =>
          intro x hx f hf
          have hNx : ((N a)^m) (N a x) = 0 := by rwa [pow_succ] at hx
          rw [hStepᵢ a x f hf l, hPn (m+1) x hx l, if_neg hl,
            ih (N a x) hNx (dslope f a) (fun j ↦ contourDslopeAnalytic a (hf j)), smul_zero, add_zero]
      have hImageNil (m : ℕ) : ∀ x : E, ((N a)^m) x = 0 → ∀ f, H f → ((N a)^m) (F f x) = 0 := by
        induction m with
        | zero =>
          intro x hx f _
          have he : x = 0 := by simpa using hx
          simp [he]
        | succ m ih =>
          intro x hx f hf
          have hNx : ((N a)^m) (N a x) = 0 := by rwa [pow_succ] at hx
          rw [hStep a x f hf, map_add, map_smul, hx, pow_succ', mul_apply_eq_comp,
            ih (N a x) hNx (dslope f a) (fun j ↦ contourDslopeAnalytic a (hf j)),
            map_zero, smul_zero, add_zero]
      rw [hPn m x hm i, hPn m (F f x) (hImageNil m x hm f hf) i]
      split_ifs with hi
      · have he : F f x = Fᵢ i f x := by
          change (∑ l, Fᵢ l f) x = _
          rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
          · intro l _ hl
            exact hVan l (fun hn ↦ Set.disjoint_left.mp (hDisj l i hl)
              (ball_subset_closedBall hn) (ball_subset_closedBall hi)) m x hm f hf
          · exact fun h ↦ (h (Finset.mem_univ i)).elim
        exact ⟨he, he⟩
      · rw [map_zero, hVan i hi m x hm f hf]
        exact ⟨rfl,rfl⟩
    exact ⟨hEq _ _ (fun a x hx ↦ (hPoint a x hx).1), hEq _ _ (fun a x hx ↦ (hPoint a x hx).2)⟩

end ForsytheCG
