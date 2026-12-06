module

public import RestartedCG.PrescribedHarmonicPairStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

private theorem harmonicCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (v : E) (j k : ℤ) :
    fourierCoeff (fun t : PrescribedPeriodCircle ↦ fourier j t • v) k =
      if k = j then v else 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ v
  let g := fun t : PrescribedPeriodCircle ↦ (fourier (-k) t : ℂ) * fourier j t
  have hc : Continuous g := (map_continuous (fourier (-k))).mul (map_continuous (fourier j))
  have hg : Integrable g (@AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive) :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  calc
    _ = ∫ t, L (g t) ∂(@AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive) := by
      unfold fourierCoeff
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ by simp [L,g,mul_smul]
    _ = L (fourierCoeff (fourier j) k) := L.integral_comp_comm hg
    _ = _ := by
      rw [congrFun (fourierCoeff_fourier j) k]
      by_cases h : k = j <;> simp [Pi.single_apply,h,eq_comm,L]

theorem prescribedHarmonicPair : PrescribedHarmonicPair := by
  intro n C v P
  have hForm (θ : PrescribedPeriodCircle) : P θ = fourier 1 θ • v + fourier (-1) θ • C.conj v := rfl
  refine ⟨?_,?_,?_⟩
  · intro θ
    rw [hForm,map_add,C.conj_smul,C.conj_smul,C.conj_invol]
    change (starRingEnd ℂ) (fourier 1 θ) • C.conj v +
      (starRingEnd ℂ) (fourier (-1) θ) • v = _
    rw [← fourier_neg,← fourier_neg,neg_neg,add_comm]
  · intro θ
    rw [hForm]
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_smul,C.conj_isometry,fourier_apply,Circle.norm_coe,one_mul,two_mul]
  · intro k
    let f := fun t : PrescribedPeriodCircle ↦ fourier 1 t • v
    let g := fun t : PrescribedPeriodCircle ↦ fourier (-1) t • C.conj v
    have hf₀ : Continuous f := (map_continuous (fourier 1)).smul continuous_const
    have hg₀ : Continuous g := (map_continuous (fourier (-1))).smul continuous_const
    have hf : Integrable f (@AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive) :=
      integrableOn_univ.mp (hf₀.continuousOn.integrableOn_compact isCompact_univ)
    have hg : Integrable g (@AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive) :=
      integrableOn_univ.mp (hg₀.continuousOn.integrableOn_compact isCompact_univ)
    change fourierCoeff (f+g) k = _
    rw [congrFun (fourierCoeff.add hf hg) k]
    change fourierCoeff f k + fourierCoeff g k = _
    rw [harmonicCoeff v 1 k,harmonicCoeff (C.conj v) (-1) k]
    by_cases h : k = 1
    · subst k; simp
    · simp [h]

end ForsytheCG
