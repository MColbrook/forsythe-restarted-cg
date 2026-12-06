module

public import RestartedCG.ContourConjugationStatement

@[expose] public section


open Set Metric Complex MeasureTheory

namespace ForsytheCG

private theorem normalizedContourIntegral_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (u : ℂ → E) (c : ℂ) (r : ℝ) :
    normalizedContourIntegral u c r = (2*(Real.pi : ℂ))⁻¹ •
      ∫ θ in (0 : ℝ)..(2*Real.pi), circleMap 0 r θ • u (circleMap c r θ) := by
  simp only [normalizedContourIntegral, circleIntegral]
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply congrArg (fun f : ℝ → E ↦ ∫ θ in (0 : ℝ)..(2*Real.pi), f θ)
  funext θ
  simp only [deriv_circleMap, smul_smul]
  congr 1
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

set_option maxHeartbeats 800000 in
theorem contourConjugation : ContourConjugation := by
  intro E _ _ _ J u c r hJ hr hu
  let y : ℝ → E := fun θ ↦ circleMap 0 r θ • u (circleMap (c : ℂ) r θ)
  let v : ℂ → E := fun z ↦ J (u (starRingEnd ℂ z))
  let w : ℝ → E := fun θ ↦ circleMap 0 r θ • v (circleMap (c : ℂ) r θ)
  have hy : Continuous y := (continuous_circleMap 0 r).smul
    (continuousOn_univ.mp
      (hu.comp (continuous_circleMap (c : ℂ) r).continuousOn
        (fun θ _ ↦ circleMap_mem_sphere _ hr θ)))
  have hyInt := hy.intervalIntegrable (μ := volume) (0 : ℝ) (2*Real.pi)
  have hArg (a : ℝ) (θ : ℝ) :
      starRingEnd ℂ (circleMap (a : ℂ) r θ) = circleMap (a : ℂ) r (2*Real.pi - θ) := by
    rw [conj_circleMap, Complex.conj_ofReal, sub_eq_add_neg, add_comm,
      periodic_circleMap]
  have hEval (θ : ℝ) : J (y θ) = w (2*Real.pi-θ) := by
    change J (circleMap 0 r θ • u (circleMap (c : ℂ) r θ)) =
      circleMap 0 r (2*Real.pi-θ) • J (u (starRingEnd ℂ (circleMap (c : ℂ) r (2*Real.pi-θ))))
    rw [hJ, show (starRingEnd ℂ) (circleMap 0 r θ) = _ from hArg 0 θ,
      ← hArg c θ]
    simp
  rw [normalizedContourIntegral_param, normalizedContourIntegral_param, hJ]
  simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  change (2*(Real.pi : ℂ))⁻¹ • J (∫ θ in (0 : ℝ)..(2*Real.pi), y θ) =
    (2*(Real.pi : ℂ))⁻¹ • ∫ θ in (0 : ℝ)..(2*Real.pi), w θ
  congr 1
  rw [← J.intervalIntegral_comp_comm hyInt]
  have he : (fun θ ↦ J (y θ)) = fun θ ↦ w (2*Real.pi-θ) := funext hEval
  rw [he, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

end ForsytheCG
