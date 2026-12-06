module

public import RestartedCG.PrescribedAngularOrbitStatement
public import RestartedCG.QuarticExampleLiteralNewton
public import RestartedCG.QuarticExampleHopfRegularity
public import RestartedCG.QuarticExampleCosineAmplitude
public import RestartedCG.PrescribedEuclideanFieldStatement

@[expose] public section


open MeasureTheory Filter

namespace ForsytheCG

set_option maxHeartbeats 2100000 in
theorem prescribedAngularOrbit : PrescribedAngularOrbit := by
  unfold PrescribedAngularOrbit
  intro Z Y X _ _ C F G z q₀ Ω₀ profiles u ε Wlp Vlp q Ω T W V Γ γ
    hΩ hε hW hSmooth hEq hZero hWlp hVlp hD hFirst
  have hAC : (@AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive) ≪
      (volume : Measure PrescribedPeriodCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.absolutelyContinuous_smul (by positivity)
  have hCoeff (f : Y) (g : PrescribedPeriodCircle → Z) (hg : (f : PrescribedPeriodCircle → Z) =ᵐ[volume] g)
      (i : Fin 7) (k : ℤ) :
      fourierCoeff (fun θ ↦ ((g θ).ofLp i : ℂ)) k = (F.coefficient f k).ofLp i := by
    rw [F.coefficientFormula]
    apply congrFun (fourierCoeff_congr_ae _)
    filter_upwards [hAC.ae_le hg] with θ hθ
    rw [hθ]
  have hDerivative (i : Fin 7) (k : ℤ) :
      fourierCoeff (fun θ ↦ ((V θ).ofLp i : ℂ)) k =
        (k : ℂ)*Complex.I*fourierCoeff (fun θ ↦ ((W θ).ofLp i : ℂ)) k := by
    rw [hCoeff Vlp V hVlp,hCoeff Wlp W hWlp,hD]
    rfl
  have hEqTranslated : prescribedTranslatedField G z q₀ u.2.1 0 = 0 := by
    simpa only [prescribedTranslatedField, add_zero] using hEq
  have hWeak := prescribedHopfRayEquation X Z G z q₀ Ω₀ profiles u ε hEqTranslated hSmooth hZero
  have hG (θ : PrescribedPeriodCircle) : ContinuousAt (G q) (Γ θ) := by
    have h := (hSmooth θ 1 ⟨zero_le_one,le_rfl⟩).continuousAt
    have hEqFun : G q = (prescribedTranslatedField G z q₀ u.2.1) ∘ (fun v : Z ↦ v-z q) := by
      funext v
      change G q v = G q (z q + (v - z q))
      rw [add_comm (z q), sub_add_cancel]
    rw [hEqFun]
    have he : Γ θ - z q = (1 * ε) • W θ := by
      change z q + ε • W θ - z q = _
      rw [add_comm (z q), add_sub_cancel_right, one_mul]
    have hShift : ContinuousAt (fun v : Z ↦ v - z q) (Γ θ) :=
      (continuous_id.sub continuous_const).continuousAt
    apply ContinuousAt.comp (f := fun v : Z ↦ v - z q) (x := Γ θ) _ hShift
    change ContinuousAt (prescribedTranslatedField G z q₀ u.2.1) (Γ θ - z q)
    rwa [he]
  obtain ⟨hPer,hODE⟩ := prescribedFourierHopfRegularity Z 7 prescribedStateEquiv.symm
    G (z q) q Ω ε W V hΩ hε hW hG hDerivative hWeak
  have hΓ : Continuous Γ := continuous_const.add (hW.const_smul ε)
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hODE t).continuousAt
  let A := fun θ : PrescribedPeriodCircle ↦ (Γ θ).ofLp 0
  have hA : Continuous A := (EuclideanSpace.proj 0).continuous.comp hΓ
  have hA1 : fourierCoeff (fun θ ↦ (A θ : ℂ)) 1 = (ε : ℂ) := by
    let f := fun θ : PrescribedPeriodCircle ↦ ((W θ).ofLp 0 : ℂ)
    let K := fun _ : PrescribedPeriodCircle ↦ ((z q).ofLp 0 : ℂ)
    have hK : K = fun θ ↦ ((z q).ofLp 0 : ℂ)*fourier 0 θ := by
      funext θ
      simp [K]
    have hK0 : fourierCoeff K 1 = 0 := by
      rw [hK,fourierCoeff.const_mul,congrFun (fourierCoeff_fourier 0) 1]
      simp
    have hCf : Continuous f :=
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj 0).continuous.comp hW)
    have hInt1 : Integrable K (@AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive) :=
      integrable_const _
    have hInt2 : Integrable ((ε : ℂ) • f) (@AddCircle.haarAddCircle (2*Real.pi) prescribedPeriodPositive) :=
      integrableOn_univ.mp ((continuous_const.smul hCf).continuousOn.integrableOn_compact isCompact_univ)
    have he : (fun θ ↦ (A θ : ℂ)) = K+(ε : ℂ) • f := by
      funext θ
      let projection : Z →L[ℝ] ℝ := EuclideanSpace.proj 0
      change ((projection (z q + ε • W θ) : ℝ) : ℂ) =
        (projection (z q) : ℂ) + (ε : ℂ) * (projection (W θ) : ℂ)
      rw [map_add, map_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    rw [he,congrFun (fourierCoeff.add hInt1 hInt2) 1,Pi.add_apply,hK0,fourierCoeff.const_smul,zero_add]
    change (ε : ℂ)*fourierCoeff f 1 = _
    have h₁ : fourierCoeff f 1 = 1 := (hCoeff Wlp W hWlp 0 1).trans hFirst
    rw [h₁,mul_one]
  exact ⟨hγ,hPer,hODE,hA1,prescribedPhysicalCosineAmplitude A Ω ε hA hΩ hA1⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedAngularOrbit
