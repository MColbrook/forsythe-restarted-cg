module

public import RestartedCG.QuarticExampleFourierStatement

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

open ProofProject

private theorem spectrumCoordinateSeparation (i j : Fin 7) (hij : i ≠ j) :
    1 ≤ |fourierSpectrumReal i - fourierSpectrumReal j| ∨
      1 ≤ |fourierSpectrumImaginary i - fourierSpectrumImaginary j| := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | norm_num [fourierSpectrumReal, fourierSpectrumImaginary]

theorem prescribedFourierSpectrumBounds : PrescribedFourierSpectrumBounds := by
  intro d hd
  let ω := d.omegaStar
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlo, hhi, _⟩ := hd
  have hω : 3 < ω := by dsimp only [ω]; linarith only [hlo]
  have hω₀ : 0 < ω := (by norm_num : (0 : ℝ) < 3).trans hω
  have hωd₀ : 0 < d.omegaStar := hω₀
  have hω₄ : ω < 4 := by dsimp only [ω]; linarith only [hhi]
  have hIm (i : Fin 7) : |fourierSpectrumImaginary i| ≤ 1 := by
    fin_cases i <;> norm_num [fourierSpectrumImaginary]
  have hUnit (i : Fin 7) : 1 ≤ ‖fourierSpectrumValue ω i‖ := by
    have hRe := Complex.abs_re_le_norm (fourierSpectrumValue ω i)
    have hIm' := Complex.abs_im_le_norm (fourierSpectrumValue ω i)
    fin_cases i <;>
      norm_num [fourierSpectrumValue, fourierSpectrumReal, fourierSpectrumImaginary,
        abs_of_pos hω₀] at hRe hIm' ⊢ <;> linarith only [hRe, hIm', hω]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    fin_cases i <;> norm_num [fourierSpectrumValue, fourierSpectrumReal,
      fourierSpectrumImaginary, abs_of_pos hωd₀] <;> linarith only [hω₄]
  · intro i j hij
    rcases spectrumCoordinateSeparation i j hij with hreal | himag
    · exact hreal.trans (Complex.abs_re_le_norm (fourierSpectrumValue ω i - fourierSpectrumValue ω j))
    · apply _root_.le_trans _ (Complex.abs_im_le_norm _)
      change 1 ≤ |fourierSpectrumImaginary i * ω - fourierSpectrumImaginary j * ω|
      rw [← sub_mul, abs_mul, abs_of_pos hω₀]
      simpa using mul_le_mul himag (show 1 ≤ ω by linarith only [hω]) zero_le_one (abs_nonneg _)
  · intro k hk i
    rcases hk with rfl | hk
    · have hmode : fourierModeValue ω 0 = 0 := by
        exact Complex.ext (by rfl) (by simp [fourierModeValue])
      change 1 + |((0 : ℤ) : ℝ)| ≤ ‖fourierModeValue ω 0 - fourierSpectrumValue ω i‖
      simpa [hmode] using hUnit i
    · let c := fourierSpectrumImaginary i
      have htri : |(k : ℝ)| ≤ |(k : ℝ) - c| + |c| := by
        calc
          _ = |(k : ℝ) - c + c| := by rw [sub_add_cancel]
          _ ≤ _ := abs_add_le _ _
      have hk₀ : 0 ≤ |(k : ℝ)| - 1 := by linarith only [hk]
      have hk₁ : |(k : ℝ)| - 1 ≤ |(k : ℝ) - c| := by linarith only [htri, hIm i]
      calc
        _ ≤ 3 * (|(k : ℝ)| - 1) := by linarith only [hk]
        _ ≤ ω * (|(k : ℝ)| - 1) := mul_le_mul_of_nonneg_right hω.le hk₀
        _ ≤ ω * |(k : ℝ) - c| := mul_le_mul_of_nonneg_left hk₁ hω₀.le
        _ = |(fourierModeValue ω k - fourierSpectrumValue ω i).im| := by
          change ω * |(k : ℝ) - c| = |(k : ℝ) * ω - c * ω|
          rw [← sub_mul, abs_mul, abs_of_pos hω₀, mul_comm]
        _ ≤ _ := Complex.abs_im_le_norm _

theorem prescribedFourierResolvent : PrescribedFourierResolvent := by
  intro d hd E _ _ J P
  dsimp only
  intro hsum hJP hPJ hP
  let ω := d.omegaStar
  let P₀ := supplementDyadic 18100000
  let C := 7 * P₀
  let Z (k : ℤ) := fourierModeValue ω k • ContinuousLinearMap.id ℂ E - J
  let R := fourierResolvent ω P
  have hP₀ : 0 < P₀ := zpow_pos (by norm_num) _
  have hC : 0 ≤ C := (mul_pos (by norm_num) hP₀).le
  have hsum' (y : E) : (∑ i, P i y) = y := by
    simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun f : E →L[ℂ] E ↦ f y) hsum
  have hD (k : ℤ) (hk : fourierNonresonant k) (i : Fin 7) :
      1 + |(k : ℝ)| ≤ ‖fourierModeValue ω k - fourierSpectrumValue ω i‖ :=
    (prescribedFourierSpectrumBounds d hd).2.2 k hk i
  have hRnorm (k : ℤ) (hk : fourierNonresonant k) : ‖R k‖ ≤ C / (1 + |(k : ℝ)|) := by
    have hk₀ : 0 < 1 + |(k : ℝ)| := by positivity
    have hnorm (i : Fin 7) :
        ‖(fourierModeValue ω k - fourierSpectrumValue ω i)⁻¹‖ ≤ (1 + |(k : ℝ)|)⁻¹ := by
      rw [norm_inv]
      exact (inv_le_inv₀ (hk₀.trans_le (hD k hk i)) hk₀).mpr (hD k hk i)
    dsimp only [R, fourierResolvent]
    rw [if_pos hk]
    calc
      _ ≤ ∑ i, ‖(fourierModeValue ω k - fourierSpectrumValue ω i)⁻¹ • P i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 7, (1 + |(k : ℝ)|)⁻¹ * P₀ :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul]
          exact mul_le_mul (hnorm i) (hP i) (norm_nonneg _) (inv_nonneg.mpr hk₀.le)
      _ = _ := by
        simp [C, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hZL (k : ℤ) (i : Fin 7) (y : E) :
      Z k (P i y) = (fourierModeValue ω k - fourierSpectrumValue ω i) • P i y := by
    have hl := congrArg (fun f : E →L[ℂ] E ↦ f y) (hJP i)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply] at hl
    simp [Z, ω, hl, sub_smul]
  have hZR (k : ℤ) (i : Fin 7) (y : E) :
      P i (Z k y) = (fourierModeValue ω k - fourierSpectrumValue ω i) • P i y := by
    have hr := congrArg (fun f : E →L[ℂ] E ↦ f y) (hPJ i)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply] at hr
    simp [Z, ω, hr, sub_smul]
  constructor
  · intro k hk
    refine ⟨hRnorm k hk, ?_⟩
    have hne (i : Fin 7) : fourierModeValue ω k - fourierSpectrumValue ω i ≠ 0 :=
      norm_pos_iff.mp ((by positivity : 0 < 1 + |(k : ℝ)|).trans_le (hD k hk i))
    intro y
    have hRapp (x : E) : R k x =
        ∑ i, (fourierModeValue ω k - fourierSpectrumValue ω i)⁻¹ • P i x := by
      simp [R, fourierResolvent, hk]
    change Z k (R k y) = y ∧ R k (Z k y) = y
    constructor
    · calc
        Z k (R k y) = ∑ i, P i y := by
          rw [hRapp, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, hZL, smul_smul, inv_mul_cancel₀ (hne i), one_smul]
        _ = y := hsum' y
    · calc
        R k (Z k y) = ∑ i, P i y := by
          rw [hRapp]
          apply Finset.sum_congr rfl
          intro i _
          rw [hZR, smul_smul, inv_mul_cancel₀ (hne i), one_smul]
        _ = y := hsum' y
  · intro y hy
    have hmode (k : ℤ) : (1 + (k : ℝ) ^ 2) * ‖R k (y k)‖ ^ 2 ≤ C ^ 2 * ‖y k‖ ^ 2 := by
      by_cases hk : fourierNonresonant k
      · have hb : 0 < 1 + |(k : ℝ)| := by positivity
        have hpoint := ((R k).le_opNorm (y k)).trans
          (mul_le_mul_of_nonneg_right (hRnorm k hk) (norm_nonneg _))
        have hsquare : 1 + (k : ℝ) ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by
          nlinarith only [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
        calc
          _ ≤ (1 + |(k : ℝ)|) ^ 2 * (C / (1 + |(k : ℝ)|) * ‖y k‖) ^ 2 :=
            mul_le_mul hsquare (pow_le_pow_left₀ (norm_nonneg _) hpoint 2)
              (sq_nonneg _) (sq_nonneg _)
          _ = _ := by field_simp [hb.ne'] <;> ring
      · simp only [R, fourierResolvent, if_neg hk, ContinuousLinearMap.zero_apply, norm_zero,
          zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hyC := hy.mul_left (C ^ 2)
    have hZsum : Summable (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) * ‖R k (y k)‖ ^ 2) :=
      hyC.of_nonneg_of_le (fun k ↦ by positivity) hmode
    refine ⟨hZsum, ?_⟩
    have hseries := hZsum.tsum_le_tsum hmode hyC
    rw [tsum_mul_left] at hseries
    calc
      _ ≤ (2 * Real.pi) * (C ^ 2 * ∑' k : ℤ, ‖y k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hseries (by positivity)
      _ = _ := by dsimp only [C, P₀]; ring

theorem prescribedFirstHarmonicParameters : PrescribedFirstHarmonicParameters := by
  intro d hd η y
  dsimp only
  let b := prescribedFourierCrossingSpeed d
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩ := hd
  have hb' : 1 < |b| := (by norm_num : (1 : ℝ) < 97 / 50).trans hb
  have hB : b ≠ 0 := by
    intro h
    rw [h, abs_zero] at hb'
    norm_num at hb'
  let μ := -y.re / b
  let ν := y.im + η * μ
  have hμ : |μ| ≤ ‖y‖ := by
    dsimp only [μ]
    rw [abs_div, abs_neg]
    exact (div_le_self (abs_nonneg _) hb'.le).trans (Complex.abs_re_le_norm _)
  have hν : |ν| ≤ (1 + |η|) * ‖y‖ := by
    calc
      _ ≤ |y.im| + |η * μ| := abs_add_le _ _
      _ ≤ ‖y‖ + |η| * ‖y‖ := by
        rw [abs_mul]
        exact add_le_add (Complex.abs_im_le_norm _) (mul_le_mul_of_nonneg_left hμ (abs_nonneg _))
      _ = _ := by ring
  have heq₁ : -b * μ = y.re := by dsimp only [μ]; field_simp [hB] <;> ring
  have heq₂ : -η * μ + ν = y.im := by dsimp only [ν]; ring
  refine ⟨(μ, ν), ⟨heq₁, heq₂, hμ, hν⟩, ?_⟩
  intro u hu
  have hum : u.1 = μ := mul_left_cancel₀ (neg_ne_zero.mpr hB) (hu.1.trans heq₁.symm)
  have hun : u.2 = ν := by linarith only [hu.2.1, heq₂, congrArg (fun t : ℝ ↦ -η * t) hum]
  exact Prod.ext hum hun

end ForsytheCG