module

public import RestartedCG.QuarticExampleSobolevBoundStatement
public import RestartedCG.QuarticExampleSobolev

@[expose] public section


namespace ForsytheCG

private theorem absolute_fourier_bound
    (E : Type) [NormedAddCommGroup E] (a : ℤ → E)
    (ha : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2)) :
    Summable (fun k ↦ ‖a k‖) ∧
      (∑' k, ‖a k‖) ≤ Real.sqrt ((2 * Real.pi) * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2) := by
  let b (k : ℤ) : ℂ := ‖a k‖
  have hNorm (k : ℤ) : ‖b k‖ = ‖a k‖ := by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hb : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖b k‖ ^ 2) := by
    simpa only [hNorm] using ha
  obtain ⟨hs, hBound⟩ := prescribedFourierSobolevBound ℂ b hb (fun _ ↦ 1) (fun _ ↦ norm_one)
  simp only [one_smul, hNorm] at hs hBound
  have hRe (k : ℤ) : Complex.reCLM (b k) = ‖a k‖ := Complex.ofReal_re _
  have hAbs : Summable (fun k ↦ ‖a k‖) := by
    simpa only [hRe] using Complex.reCLM.summable hs
  refine ⟨hAbs, ?_⟩
  have ht := Complex.reCLM.map_tsum hs
  have hReSum : (∑' k, ‖a k‖) = Complex.reCLM (∑' k, b k) := by
    simpa only [hRe] using ht.symm
  rw [hReSum]
  exact (Complex.re_le_norm _).trans hBound

theorem prescribedSobolevUniformSeries : PrescribedSobolevUniformSeries := by
  intro E _ _ _ a ha
  let f (k : ℤ) : C(PrescribedPeriodCircle, E) :=
    ⟨fun t ↦ fourier k t • a k, (map_continuous (fourier k)).smul continuous_const⟩
  obtain ⟨hs, hBound⟩ := absolute_fourier_bound E a ha
  have hNorm (k : ℤ) : ‖f k‖ ≤ ‖a k‖ := by
    apply (ContinuousMap.norm_le (f k) (norm_nonneg _)).2
    intro t
    simp [f, norm_smul, Circle.norm_coe]
  have hf : Summable (fun k ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hNorm hs
  exact ⟨∑' k, f k, hf.of_norm.hasSum,
    (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hNorm hs).trans hBound)⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedSobolevUniformSeries
