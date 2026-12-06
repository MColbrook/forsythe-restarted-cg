module

public import RestartedCG.PrescribedFloquetSpectralSplitStatement
public import RestartedCG.PrescribedFloquetResolvent
public import RestartedCG.FiniteContourSplit
public import RestartedCG.ContourCalculusStep
public import RestartedCG.ProjectionRankStability
public import RestartedCG.ProjectionSumRanks
public import RestartedCG.ProjectorExponential

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

set_option maxHeartbeats 1400000 in
theorem prescribedFloquetSpectralSplit : PrescribedFloquetSpectralSplit := by
  classical
  intro E _ _ _ _ _ T ω J M Q M₀ c r X hT hT' hd hSum hJ hQQ hRank hQ hNear
  let A := E →L[ℂ] E
  obtain ⟨R₀,R,hR₀,hR,hRes⟩ := prescribedFloquetResolvent A T ω J M Q hT hT' hd hSum hJ hQQ hQ hNear
  let P := fun i ↦ normalizedContourIntegral R (c i) (r i)
  let P₀ := fun i ↦ normalizedContourIntegral R₀ (c i) (r i)
  let eig := fun j ↦ Complex.exp ((T : ℂ) * fourierSpectrumValue ω j)
  have hLocation := (prescribedFloquetSpectralLocations T ω hT hT' hd).1
  have hDisj := (prescribedFloquetDisks T hT hT').1
  have hr (i : Fin 4) : 0 < r i := by
    fin_cases i <;> first | exact (show (0 : ℝ) < 1/64 by norm_num) |
      exact (show (0 : ℝ) < 1/16 by norm_num)
  have hr' (i : Fin 4) : r i < 1 := by
    fin_cases i <;> first | exact (show (1/64 : ℝ) < 1 by norm_num) |
      exact (show (1/16 : ℝ) < 1 by norm_num)
  have hSphere (i : Fin 4) : sphere (c i) (r i) ⊆ X := by
    intro z hz j hj
    by_cases hi : i = j
    · subst j
      exact (not_lt_of_ge (mem_sphere.mp hz).ge) (mem_ball.mp hj)
    · exact Set.disjoint_left.mp (hDisj i j hi) (sphere_subset_closedBall hz) (ball_subset_closedBall hj)
  have hInv₀ (z : ℂ) (hz : z ∈ X) (x : E) : R₀ z ((z • (1 : A)-M₀) x) = x :=
    congrArg (fun L : A ↦ L x) (hRes z hz).2.1
  have hInv (z : ℂ) (hz : z ∈ X) (x : E) : R z ((z • (1 : A)-M) x) = x :=
    congrArg (fun L : A ↦ L x) (hRes z hz).2.2.2.1
  have hSplit := finiteContourSplit E (Fin 4) M R c r hr hDisj (fun i ↦ hR.mono (hSphere i)) hInv
  have hSplit₀ := finiteContourSplit E (Fin 4) M₀ R₀ c r hr hDisj (fun i ↦ hR₀.mono (hSphere i)) hInv₀
  have hSpec (j : Fin 7) : M₀ * Q j = eig j • Q j := by
    change exp ((T : ℂ) • J) * Q j = _
    rw [projectorExponential A (Fin 7) J Q (fourierSpectrumValue ω) hSum (fun j ↦ (hJ j).1)]
    simp [Finset.sum_mul, smul_mul_assoc, hQQ, Finset.sum_ite_eq', eig]
  have hP₀ (i : Fin 4) (j : Fin 7) (x : E) :
      P₀ i (Q j x) = if floquetComparisonDisk j = i then Q j x else 0 := by
    have hc : eig j ∉ sphere (c i) (r i) := fun hz ↦ hSphere i hz _ (hLocation j)
    have hEig : ((M₀-eig j • (1 : A))^1) (Q j x) = 0 := by
      have he := congrArg (fun L : A ↦ L x) (hSpec j)
      rw [pow_one]
      change M₀ (Q j x)-eig j • Q j x = 0
      exact sub_eq_zero.mpr he
    have hAct := contourProjector E M₀ R₀ (c i) (eig j) (r i) (Q j x) 1 (hr i) hc hEig
      (hR₀.mono (hSphere i)) (fun z hz ↦ hInv₀ z (hSphere i hz))
    change P₀ i (Q j x) = _ at hAct
    by_cases he : floquetComparisonDisk j = i
    · have hh : eig j ∈ ball (c i) (r i) := he ▸ hLocation j
      simpa only [if_pos he,if_pos hh] using hAct
    · have hh : eig j ∉ ball (c i) (r i) := fun hz ↦
        disjoint_left.mp (hDisj _ _ he) (ball_subset_closedBall (hLocation j)) (ball_subset_closedBall hz)
      simpa only [if_neg he, if_neg hh] using hAct
  have hClose (i : Fin 4) : ‖P i-P₀ i‖ < 1 := by
    have he : P i-P₀ i = normalizedContourIntegral (fun z ↦ R z-R₀ z) (c i) (r i) := by
      simp only [P, P₀, normalizedContourIntegral]
      rw [circleIntegral.integral_sub ((hR.mono (hSphere i)).circleIntegrable (hr i).le)
        ((hR₀.mono (hSphere i)).circleIntegrable (hr i).le), smul_sub]
    rw [he]
    have hBound (z : ℂ) (hz : z ∈ sphere (c i) (r i)) : ‖R z-R₀ z‖ ≤ 1 :=
      (hRes z (hSphere i hz)).2.2.2.2.2.2.2.le
    have hu := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (hr i).le hBound
    exact hu.trans_lt (by simpa only [mul_one] using hr' i)
  have hRank₀ (i : Fin 4) : Module.finrank ℂ (P₀ i).toLinearMap.range = ![1,2,3,1] i := by
    let S := (Finset.univ : Finset (Fin 7)).filter (fun j ↦ floquetComparisonDisk j = i)
    let V : S → E →ₗ[ℂ] E := fun j ↦ (Q j).toLinearMap
    have hIdem (j : S) : V j * V j = V j := by
      have he := hQQ (j : Fin 7) j
      simp only [if_pos rfl] at he
      exact congrArg (fun L : A ↦ L.toLinearMap) he
    have hOrth (j k : S) (hjk : j ≠ k) : V j * V k = 0 := by
      have hh : (j : Fin 7) ≠ (k : Fin 7) := fun h ↦ hjk (Subtype.ext h)
      have he := hQQ (j : Fin 7) k
      rw [if_neg hh] at he
      exact congrArg (fun L : A ↦ L.toLinearMap) he
    have hChart : (P₀ i).toLinearMap = ∑ j : S, V j := by
      ext x
      change P₀ i x = (∑ j : S, V j) x
      calc
        _ = P₀ i ((∑ j, Q j) x) := by rw [hSum, ContinuousLinearMap.one_apply]
        _ = ∑ j, if floquetComparisonDisk j = i then Q j x else 0 := by
          rw [ContinuousLinearMap.sum_apply, map_sum]
          simp_rw [hP₀ i _ x]
        _ = ∑ j ∈ S, Q j x := by rw [Finset.sum_filter]
        _ = _ := by
          rw [LinearMap.sum_apply, ← Finset.sum_attach S]
          rfl
    rw [hChart, projectionSumRanks ℂ E S V hIdem hOrth]
    simp only [V, hRank, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    fin_cases i <;> decide
  refine ⟨R,hR,fun z hz ↦ ⟨(hRes z hz).2.2.1,(hRes z hz).2.2.2.1,(hRes z hz).2.2.2.2.2.1⟩,
    hSplit.1,hSplit.2.1,hSplit.2.2,?_,?_⟩
  · intro i
    have hPapply (x : E) : P i (P i x) = P i x := congrArg (fun L : A ↦ L x) ((hSplit.2.1 i).1)
    have hP₀apply (x : E) : P₀ i (P₀ i x) = P₀ i x := congrArg (fun L : A ↦ L x) ((hSplit₀.2.1 i).1)
    exact (projectionRankStability E (P i) (P₀ i) hPapply hP₀apply (hClose i)).trans (hRank₀ i)
  · intro z hz
    by_contra h
    have hx : z ∈ X := fun i hi ↦ h (mem_iUnion.mpr ⟨i,hi⟩)
    have he : IsUnit (z • (1 : A)-M) := ⟨⟨_,R z,(hRes z hx).2.2.1,(hRes z hx).2.2.2.1⟩,rfl⟩
    apply hz
    change IsUnit (algebraMap ℂ A z-M)
    simpa only [Algebra.algebraMap_eq_smul_one] using he

end ForsytheCG
