module

public import RestartedCG.PrescribedCanonicalRealFloquetWitnessUniqueStatement
public import RestartedCG.ContourCalculusStep
public import RestartedCG.FloquetDisks

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

theorem prescribedCanonicalRealFloquetWitnessUnique : PrescribedCanonicalRealFloquetWitnessUnique := by
  intro E Z _ _ _ _ _ I Re M T B₁ S₁ B₂ S₂ hT hT' hW₁ hW₂
  obtain ⟨R₁,_,hR₁,_,hB₁,hS₁⟩ := hW₁
  obtain ⟨R₂,_,hR₂,_,hB₂,hS₂⟩ := hW₂
  let c (i : Fin 4) := (floquetDiskCentre T i : ℂ)
  let r := floquetDiskRadius
  let X := {z : ℂ | ∀ i, z ∉ ball (c i) (r i)}
  have hr (i : Fin 4) : 0 ≤ r i := by
    fin_cases i <;> first | exact (show (0 : ℝ) ≤ 1 / 64 by norm_num) |
      exact (show (0 : ℝ) ≤ 1 / 16 by norm_num)
  have hDisj := (prescribedFloquetDisks T hT hT').1
  have hSphere (i : Fin 4) : sphere (c i) (r i) ⊆ X := by
    intro z hz j hj
    by_cases he : i = j
    · subst j
      exact (not_lt_of_ge (mem_sphere.mp hz).ge) (mem_ball.mp hj)
    · exact Set.disjoint_left.mp (hDisj i j he) (sphere_subset_closedBall hz) (ball_subset_closedBall hj)
  have hR : EqOn R₁ R₂ X := by
    intro z hz
    calc
      R₁ z = R₁ z * ((z • (1 : Z →L[ℂ] Z) - M) * R₂ z) := by
        rw [(hR₂ z hz).1,mul_one]
      _ = R₂ z := by rw [← mul_assoc,(hR₁ z hz).2,one_mul]
  have hLog : prescribedFloquetGenerator T R₁ = prescribedFloquetGenerator T R₂ := by
    unfold prescribedFloquetGenerator
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold contourFunction
    apply normalizedContourIntegral_congr _ _ _ _ (hr i)
    intro z hz
    exact congrArg (fun A : Z →L[ℂ] Z ↦ Complex.log z • A) (hR (hSphere i hz))
  have hProjection :
      normalizedContourIntegral R₁ (c 0) (r 0) = normalizedContourIntegral R₂ (c 0) (r 0) :=
    normalizedContourIntegral_congr _ _ _ _ (hr 0) fun z hz ↦ hR (hSphere 0 hz)
  constructor
  · exact hB₁.trans (congrArg (restrictToRealForm I Re) hLog) |>.trans hB₂.symm
  · exact hS₁.trans (congrArg (restrictToRealForm I Re) hProjection) |>.trans hS₂.symm

end ForsytheCG
