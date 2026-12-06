module

public import RestartedCG.PrescribedVectorFourierActionStatement
public import RestartedCG.PrescribedVectorFourier

@[expose] public section


open MeasureTheory Filter
open scoped ENNReal

namespace ForsytheCG

set_option maxHeartbeats 1900000 in
theorem prescribedVectorFourierAction : PrescribedVectorFourierAction := by
  intro n C F Z E Y
  let μ := @AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive
  have hAC : μ ≪ (volume : Measure PrescribedPeriodCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.absolutelyContinuous_smul (by positivity)
  have hInt (f : Y) : Integrable (C.ofReal ∘ f) μ :=
    (memLpHaar _ (C.ofReal.comp_memLp f)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hVector (f : Y) (k : ℤ) : F.coefficient f k = fourierCoeff (C.ofReal ∘ f) k := by
    apply WithLp.ofLp_injective
    funext i
    rw [F.coefficientFormula]
    let pr : E →L[ℂ] ℂ := EuclideanSpace.proj i
    have hp : pr (fourierCoeff (C.ofReal ∘ f) k) =
        fourierCoeff (fun t ↦ ((f t).ofLp i : ℂ)) k := by
      simp only [fourierCoeff]
      rw [← pr.integral_comp_comm ((hInt f).fourier_smul (-k))]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ by
        change pr (fourier (-k) t • C.ofReal (f t)) = fourier (-k) t • ((f t).ofLp i : ℂ)
        rw [map_smul]
        change _ • (C.ofReal (f t)).ofLp i = _
        rw [C.ofReal_apply]
    exact hp.symm
  refine ⟨hVector,?_,?_,?_⟩
  · intro f g k
    simp only [hVector]
    have h : C.ofReal ∘ ((f+g : Y) : PrescribedPeriodCircle → Z) =ᵐ[μ]
        (C.ofReal ∘ f) + (C.ofReal ∘ g) := by
      filter_upwards [hAC.ae_le (Lp.coeFn_add f g)] with t ht
      simp only [Function.comp_def,ht,Pi.add_apply,map_add]
    rw [congrFun (fourierCoeff_congr_ae h) k,congrFun (fourierCoeff.add (hInt f) (hInt g)) k]
    rfl
  · intro c f k
    simp only [hVector]
    have h : C.ofReal ∘ ((c • f : Y) : PrescribedPeriodCircle → Z) =ᵐ[μ]
        (c : ℂ) • (C.ofReal ∘ f) := by
      filter_upwards [hAC.ae_le (Lp.coeFn_smul c f)] with t ht
      change C.ofReal ((c • f : Y) t) = (c : ℂ) • C.ofReal (f t)
      rw [ht]
      change C.ofReal (c • f t) = _
      rw [map_smul]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) c (C.ofReal (f t))
    rw [congrFun (fourierCoeff_congr_ae h) k,fourierCoeff.const_smul]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  · intro L Lc hL f k
    simp only [hVector]
    have h : C.ofReal ∘ ((prescribedL2Operator L f : Y) : PrescribedPeriodCircle → Z) =ᵐ[μ]
        Lc ∘ C.ofReal ∘ f := by
      filter_upwards [hAC.ae_le (L.coeFn_compLp f)] with t ht
      simp only [Function.comp_def,show prescribedL2Operator L f = L.compLp f from rfl,ht,hL]
    rw [congrFun (fourierCoeff_congr_ae h) k]
    unfold fourierCoeff
    rw [← Lc.integral_comp_comm ((hInt f).fourier_smul (-k))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      simp only [Function.comp_def,map_smul])

end ForsytheCG
