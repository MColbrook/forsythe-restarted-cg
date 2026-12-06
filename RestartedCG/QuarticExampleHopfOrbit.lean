module

public import RestartedCG.QuarticExampleHopfOrbitStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

theorem prescribedClassicalHopfOrbit : PrescribedClassicalHopfOrbit := by
  intro Z _ _ G z q Ω ε W V
  dsimp only
  intro hΩ hW hV hG hDerivative hWeak
  let γ := fun t : ℝ ↦ z + ε • W ((Ω * t : ℝ) : PrescribedPeriodCircle)
  have hRhs : Continuous (fun θ ↦ G q (z + ε • W θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hInner : Continuous (fun x ↦ z + ε • W x) :=
      continuous_const.add (continuous_const.smul hW)
    exact ContinuousAt.comp' (f := fun x ↦ z + ε • W x) (g := G q)
      (hG θ) hInner.continuousAt
  have hLhs : Continuous (fun θ ↦ Ω • (ε • V θ)) :=
    continuous_const.smul (continuous_const.smul hV)
  have hEvery := (hLhs.ae_eq_iff_eq volume hRhs).mp hWeak
  refine ⟨?_, ?_⟩
  · intro t
    change γ (t + 2 * Real.pi / Ω) = γ t
    have hshift : Ω * (t + 2 * Real.pi / Ω) = Ω * t + 2 * Real.pi := by
      rw [mul_add, mul_div_cancel₀ _ hΩ.ne']
    simp only [γ, hshift, AddCircle.coe_add_period]
  · intro t
    have ht : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul Ω
    have hh := (hDerivative (Ω * t)).scomp t ht
    have hvalue : ε • (Ω • V ((Ω * t : ℝ) : PrescribedPeriodCircle)) = G q (γ t) := by
      rw [smul_comm]
      exact congrFun hEvery _
    rw [← hvalue]
    exact (hh.const_smul ε).const_add z

theorem prescribedHopfVisibility : PrescribedHopfVisibility := by
  classical
  intro aStar ε Ω h hh hGauge hε hΩ
  dsimp only
  let m (k : ℤ) : PrescribedPeriodCircle → ℂ := fun θ ↦ fourier k θ
  have int (f : PrescribedPeriodCircle → ℂ) (hf : Continuous f) :
      Integrable f (@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let W : PrescribedPeriodCircle → ℂ := m 1 + m (-1) + h
  let A : PrescribedPeriodCircle → ℂ := fun θ ↦ aStar + (ε : ℂ) * W θ
  have hConst (c : ℂ) :
      fourierCoeff (fun _ : PrescribedPeriodCircle ↦ c) 1 = 0 := by
    simpa only [fourier_zero, mul_one, fourierCoeff_fourier, Pi.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0),
      mul_zero] using (fourierCoeff.const_mul (fourier (T := 2 * Real.pi) 0) c 1)
  have hPlus : Continuous (m 1 + m (-1)) :=
    (map_continuous (fourier 1)).add (map_continuous (fourier (-1)))
  have hW : Continuous W := hPlus.add hh
  have hMode : fourierCoeff W 1 = 1 := by
    unfold W
    rw [fourierCoeff.add (int _ hPlus) (int _ hh), Pi.add_apply, hGauge,
      fourierCoeff.add (int (m 1) (map_continuous (fourier 1)))
        (int (m (-1)) (map_continuous (fourier (-1))))]
    change fourierCoeff (fourier (T := 2 * Real.pi) 1) 1 +
      fourierCoeff (fourier (T := 2 * Real.pi) (-1)) 1 + 0 = 1
    rw [fourierCoeff_fourier, fourierCoeff_fourier]
    norm_num [Pi.single]
  have hCoeff : fourierCoeff A 1 = (ε : ℂ) := by
    change fourierCoeff ((fun _ : PrescribedPeriodCircle ↦ aStar) +
      fun θ : PrescribedPeriodCircle ↦ (ε : ℂ) * W θ) 1 = (ε : ℂ)
    have hM : Integrable (fun θ : PrescribedPeriodCircle ↦ (ε : ℂ) * W θ)
        (@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive) :=
      int _ (continuous_const.mul hW)
    rw [fourierCoeff.add (integrable_const aStar) hM,
      Pi.add_apply, hConst, fourierCoeff.const_mul, hMode, mul_one, zero_add]
  refine ⟨hCoeff, ?_⟩
  rintro ⟨b, hb⟩
  have hEq : A = fun _ ↦ b := by
    funext θ
    obtain ⟨t, rfl⟩ := Quotient.exists_rep θ
    have ht := hb (t / Ω)
    rwa [mul_div_cancel₀ _ hΩ] at ht
  rw [hEq, hConst] at hCoeff
  exact hε (Complex.ofReal_eq_zero.mp hCoeff.symm)

end ForsytheCG

#print axioms ForsytheCG.prescribedClassicalHopfOrbit
#print axioms ForsytheCG.prescribedHopfVisibility
