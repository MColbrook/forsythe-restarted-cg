module

public import RestartedCG.PrescribedFloquetRealityStatement
public import RestartedCG.ContourConjugation
public import RestartedCG.ContourCalculusStep
public import RestartedCG.FloquetDisks

@[expose] public section


open Set Metric

namespace ForsytheCG

set_option maxHeartbeats 900000 in
theorem prescribedFloquetReality : PrescribedFloquetReality := by
  intro E _ _ _ J M R T c r X P B hT hT' hJ hJM hR hInv
  have hr (i : Fin 4) : 0 ≤ r i := by
    fin_cases i <;> first | exact (show (0 : ℝ) ≤ 1/64 by norm_num) |
      exact (show (0 : ℝ) ≤ 1/16 by norm_num)
  have hDisj := (prescribedFloquetDisks T hT hT').1
  have hPos := (prescribedFloquetDisks T hT hT').2.1
  have hSphere (i : Fin 4) : sphere (c i) (r i) ⊆ X := by
    intro z hz j hj
    by_cases he : i = j
    · subst j
      exact (not_lt_of_ge (mem_sphere.mp hz).ge) (mem_ball.mp hj)
    · exact Set.disjoint_left.mp (hDisj i j he) (sphere_subset_closedBall hz) (ball_subset_closedBall hj)
  let conj : ℂ → ℂ := starRingEnd ℂ
  have hC (i : Fin 4) : conj (c i) = c i := Complex.conj_ofReal _
  have hCSphere (i : Fin 4) (z : ℂ) (hz : z ∈ sphere (c i) (r i)) :
      conj z ∈ sphere (c i) (r i) := by
    rw [mem_sphere, ← hC i, Complex.dist_conj_conj]
    exact mem_sphere.mp hz
  have hTransform (i : Fin 4) (z : ℂ) (hz : z ∈ sphere (c i) (r i)) (x : E) :
      J (R (conj z) x) = R z (J x) := by
    let A := E →L[ℂ] E
    have h₁ : (conj z • (1 : A)-M) (R (conj z) x) = x := congrArg (fun L : A ↦ L x)
      (hInv (conj z) (hSphere i (hCSphere i z hz))).1
    have h₂ (y : E) : R z ((z • (1 : A)-M) y) = y := congrArg (fun L : A ↦ L y)
      (hInv z (hSphere i hz)).2
    have he := congrArg J h₁
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      map_sub, hJ, hJM, Complex.conj_conj, conj] at he
    exact (h₂ _).symm.trans (congrArg (R z) he)
  have hFin (i : Fin 4) (f : ℂ → ℂ) (hf : ContinuousOn f (sphere (c i) (r i)))
      (hSym : ∀ z ∈ sphere (c i) (r i), conj (f (conj z)) = f z) (x : E) :
      J (contourFunction R (c i) (r i) f x) = contourFunction R (c i) (r i) f (J x) := by
    have hRC := hR.mono (hSphere i)
    let u : ℂ → E := fun z ↦ f z • R z x
    have hu : ContinuousOn u (sphere (c i) (r i)) := hf.smul (hRC.clm_apply continuousOn_const)
    simp only [contourFunction]
    rw [normalizedContourIntegral_apply (fun z ↦ f z • R z) _ _ (hr i) (hf.smul hRC) x,
      normalizedContourIntegral_apply (fun z ↦ f z • R z) _ _ (hr i) (hf.smul hRC) (J x)]
    simp only [ContinuousLinearMap.smul_apply]
    change J (normalizedContourIntegral u (c i) (r i)) = _
    rw [contourConjugation E J u (floquetDiskCentre T i) (r i) hJ (hr i) hu]
    refine normalizedContourIntegral_congr _ _ _ _ (hr i) (fun z hz ↦ ?_)
    change J (f (conj z) • R (conj z) x) = f z • R z (J x)
    rw [hJ, hTransform i z hz x]
    change conj (f (conj z)) • R z (J x) = _
    rw [hSym z hz]
  have hLog (i : Fin 4) : ContinuousOn Complex.log (sphere (c i) (r i)) := by
    intro z hz
    have h := analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl
      (hPos i z (sphere_subset_closedBall hz))))
    exact h.continuousAt.continuousWithinAt
  have hConjLog (i : Fin 4) (z : ℂ) (hz : z ∈ sphere (c i) (r i)) :
      conj (Complex.log (conj z)) = Complex.log z := by
    have hn := (Complex.arg_lt_pi_iff.mpr
      (Or.inl (hPos i z (sphere_subset_closedBall hz)).le)).ne
    change (starRingEnd ℂ) (Complex.log ((starRingEnd ℂ) z)) = _
    rw [Complex.log_conj z hn, Complex.conj_conj]
  constructor
  · intro x
    change J ((↑T⁻¹ : ℂ) • (∑ i : Fin 4, contourFunction R (c i) (r i) Complex.log) x) =
      (↑T⁻¹ : ℂ) • (∑ i : Fin 4, contourFunction R (c i) (r i) Complex.log) (J x)
    simp only [ContinuousLinearMap.sum_apply, hJ, map_sum, Complex.conj_ofReal]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ hFin i Complex.log (hLog i) (fun z hz ↦ hConjLog i z hz) x)
  · intro i x
    simpa only [contourFunction, one_smul] using
      hFin i (fun _ ↦ 1) continuousOn_const (fun _ _ ↦ map_one _) x

end ForsytheCG
