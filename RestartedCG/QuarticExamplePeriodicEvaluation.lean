module

public import RestartedCG.QuarticExamplePeriodicEvaluationStatement
public import RestartedCG.QuarticExampleRealFourierSpace
public import RestartedCG.QuarticExampleSobolevBound

@[expose] public section


namespace ForsytheCG

theorem prescribedPeriodicContinuousSynthesis : PrescribedPeriodicContinuousSynthesis := by
  intro E _ _ _ _ _ _
  let X := PeriodicCoefficientSpace E
  let C₀ := 2 * Real.pi
  have hC : 0 < C₀ := by dsimp [C₀]; positivity
  have hWeight (k : ℤ) : 0 < periodicH1Weight k := by
    unfold periodicH1Weight
    positivity
  let U (f : X) := ∑' k, prescribedH1Harmonic f k
  have hRealize (f : X) : HasSum (prescribedH1Harmonic f) (U f) ∧ ‖U f‖ ≤ ‖f‖ := by
    let a := periodicDecodedCoefficient periodicH1Weight f
    have hP := periodicCoefficientParseval E periodicH1Weight hWeight f
    change HasSum (fun k : ℤ ↦ (C₀ * (1 + (k : ℝ) ^ 2)) * ‖a k‖ ^ 2) (‖f‖ ^ 2) at hP
    have hSum : HasSum (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖a k‖ ^ 2) (‖f‖ ^ 2 / C₀) := by
      have h := hP.mul_left C₀⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h
      simpa only [div_eq_mul_inv, mul_comm C₀⁻¹] using h
    obtain ⟨F, hF, hBound⟩ := prescribedSobolevUniformSeries E a hSum.summable
    change HasSum (prescribedH1Harmonic f) F at hF
    have hFU : F = U f := hF.tsum_eq.symm
    rw [← hFU]
    refine ⟨hF, hBound.trans_eq ?_⟩
    rw [hSum.tsum_eq]
    change Real.sqrt (C₀ * (‖f‖ ^ 2 / C₀)) = ‖f‖
    have hCancel : C₀ * (‖f‖ ^ 2 / C₀) = ‖f‖ ^ 2 := by field_simp [hC.ne']
    rw [hCancel, Real.sqrt_sq (norm_nonneg _)]
  let Uₗ : X →ₗ[ℝ] C(PrescribedPeriodCircle, E) :=
    { toFun := U
      map_add' := by
        intro f g
        have h (k : ℤ) :
            prescribedH1Harmonic (f + g) k = prescribedH1Harmonic f k + prescribedH1Harmonic g k := by
          ext θ
          simp [prescribedH1Harmonic, periodicDecodedCoefficient, smul_add]
        exact (hRealize (f + g)).1.unique (by
          rw [funext h]
          exact (hRealize f).1.add (hRealize g).1)
      map_smul' := by
        intro c f
        have h (k : ℤ) :
            prescribedH1Harmonic (c • f) k = c • prescribedH1Harmonic f k := by
          ext θ
          let s := (Real.sqrt (periodicH1Weight k))⁻¹
          change fourier k θ • (s • (c • f k)) = c • (fourier k θ • (s • f k))
          rw [smul_comm s c, ← smul_comm c (fourier k θ)]
        exact (hRealize (c • f)).1.unique (by
          rw [funext h]
          exact (hRealize f).1.const_smul c) }
  let U₀ := Uₗ.mkContinuous 1 fun f ↦ by
    change ‖U f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using (hRealize f).2
  refine ⟨U₀, ?_, fun f ↦ (hRealize f).1⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖U f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using (hRealize f).2

private theorem norm_comp_nested_subtype_le
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (K : Submodule ℝ E) (J : Submodule ℝ K)
    (hL : ‖L‖ ≤ 1) : ‖L.comp (K.subtypeL.comp J.subtypeL)‖ ≤ 1 := by
  have hI : ‖K.subtypeL.comp J.subtypeL‖ ≤ 1 := by
    calc
      _ ≤ ‖K.subtypeL‖ * ‖J.subtypeL‖ := K.subtypeL.opNorm_comp_le J.subtypeL
      _ ≤ 1 * 1 := mul_le_mul (Submodule.norm_subtypeL_le K)
        (Submodule.norm_subtypeL_le J) J.subtypeL.opNorm_nonneg zero_le_one
      _ = 1 := one_mul 1
  exact (L.opNorm_comp_le _).trans (by
    simpa only [one_mul] using mul_le_mul hL hI (K.subtypeL.comp J.subtypeL).opNorm_nonneg zero_le_one)

theorem prescribedRealPeriodicEvaluation : PrescribedRealPeriodicEvaluation := by
  intro E Z _ _ _ _ _ _ _ _ κ a re hre
  dsimp only
  let X := (realPeriodicFirstMode κ a).ker
  obtain ⟨S, hS, hSum⟩ := prescribedPeriodicContinuousSynthesis E
  let W (f : PeriodicCoefficientSpace E) : C(PrescribedPeriodCircle, Z) :=
    ⟨fun θ ↦ re (S f θ), re.continuous.comp (S f).continuous⟩
  have hW (f : PeriodicCoefficientSpace E) : ‖W f‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le (W f) (norm_nonneg _)).mpr
    intro θ
    calc
      ‖W f θ‖ ≤ ‖re‖ * ‖S f θ‖ := re.le_opNorm _
      _ ≤ ‖S f θ‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hre (norm_nonneg (S f θ))
      _ ≤ ‖S f‖ := (S f).norm_coe_le_norm θ
      _ ≤ ‖f‖ := by simpa only [one_mul] using S.le_of_opNorm_le hS f
  let Wₗ : PeriodicCoefficientSpace E →ₗ[ℝ] C(PrescribedPeriodCircle, Z) :=
    { toFun := W
      map_add' := fun f g ↦ by ext θ; simp [W, map_add]
      map_smul' := fun c f ↦ by ext θ; simp [W, map_smul] }
  have hWₗ (f : PeriodicCoefficientSpace E) : ‖Wₗ f‖ ≤ 1 * ‖f‖ := by
    change ‖W f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using hW f
  let W₀ := Wₗ.mkContinuous 1 hWₗ
  have hW₀ : ‖W₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le Wₗ zero_le_one hWₗ
  let i : X →L[ℝ] PeriodicCoefficientSpace E :=
    (realPeriodicCoefficientSpace κ).subtypeL.comp X.subtypeL
  refine ⟨W₀.comp i, S.comp i, ?_, ?_, fun f ↦ hSum (i f), fun f θ ↦ rfl⟩
  · exact norm_comp_nested_subtype_le W₀ (realPeriodicCoefficientSpace κ)
      (realPeriodicFirstMode κ a).ker hW₀
  · exact norm_comp_nested_subtype_le S (realPeriodicCoefficientSpace κ)
      (realPeriodicFirstMode κ a).ker hS

end ForsytheCG

#print axioms ForsytheCG.prescribedPeriodicContinuousSynthesis
#print axioms ForsytheCG.prescribedRealPeriodicEvaluation
