module

public import RestartedCG.QuarticExampleUniformCoefficientsStatement
public import RestartedCG.QuarticExampleSobolevBound

@[expose] public section


open MeasureTheory

namespace ForsytheCG

private theorem continuous_circle_integrable {E : Type}
    [NormedAddCommGroup E] (F : C(PrescribedPeriodCircle, E)) :
    Integrable F (@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive) :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private noncomputable def continuousFourierCoefficient
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (k : ℤ) :
    C(PrescribedPeriodCircle, E) →L[ℂ] E := by
  let Ck : C(PrescribedPeriodCircle, E) →ₗ[ℂ] E :=
    { toFun := fun F ↦ fourierCoeff F k
      map_add' := fun F G ↦ congrFun
        (fourierCoeff.add (continuous_circle_integrable F) (continuous_circle_integrable G)) k
      map_smul' := fun c F ↦ fourierCoeff.const_smul F c k }
  apply Ck.mkContinuous 1
  intro F
  change ‖fourierCoeff F k‖ ≤ 1 * ‖F‖
  unfold fourierCoeff
  have hb : ∀ᵐ θ ∂(@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive),
      ‖fourier (-k) θ • F θ‖ ≤ ‖F‖ :=
    Filter.Eventually.of_forall fun θ ↦ by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact F.norm_coe_le_norm θ
  simpa using norm_integral_le_of_norm_le_const hb

theorem prescribedFourierSeriesCoefficients : PrescribedFourierSeriesCoefficients := by
  classical
  intro E _ _ _ a F hF k
  have hc := (continuousFourierCoefficient E k).hasSum hF
  change HasSum (fun j ↦ fourierCoeff (fun θ : PrescribedPeriodCircle ↦ fourier j θ • a j) k)
    (fourierCoeff F k) at hc
  have hMode (j : ℤ) :
      fourierCoeff (fun θ : PrescribedPeriodCircle ↦ fourier j θ • a j) k =
        (Pi.single j (1 : ℂ) : ℤ → ℂ) k • a j := by
    rw [← fourierCoeff_fourier (T := 2 * Real.pi)]
    unfold fourierCoeff
    simp_rw [smul_smul]
    rw [integral_smul_const]
    rfl
  simp only [hMode] at hc
  rw [← hc.tsum_eq, tsum_eq_single k]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]

theorem prescribedUniformSobolevCoefficients : PrescribedUniformSobolevCoefficients := by
  intro E _ _ _ a ha
  obtain ⟨F, hF, hBound⟩ := prescribedSobolevUniformSeries E a ha
  exact ⟨F, prescribedFourierSeriesCoefficients E a F hF, hBound⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedFourierSeriesCoefficients
#print axioms ForsytheCG.prescribedUniformSobolevCoefficients
