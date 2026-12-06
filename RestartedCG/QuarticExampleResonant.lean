module

public import RestartedCG.QuarticExampleResonantStatement
public import RestartedCG.QuarticExampleFourier

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

theorem prescribedReducedResolvent : PrescribedReducedResolvent := by
  intro d hd E _ _ J P
  dsimp only
  intro hsum hJP hPJ hP
  let ω := d.omegaStar
  let P₀ := supplementDyadic 18100000
  let lam := fourierSpectrumValue ω 2
  let Z := lam • ContinuousLinearMap.id ℂ E - J
  let R₁ := fourierReducedResolvent ω P
  let S := Finset.univ.erase (2 : Fin 7)
  let gap (i : Fin 7) := lam - fourierSpectrumValue ω i
  have hD (i : Fin 7) (hi : i ∈ S) : 1 ≤ ‖gap i‖ :=
    (prescribedFourierSpectrumBounds d hd).2.1 2 i (Finset.ne_of_mem_erase hi).symm
  have hne (i : Fin 7) (hi : i ∈ S) : gap i ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hD i hi))
  have hRapp (y : E) : R₁ y = ∑ i ∈ S, (gap i)⁻¹ • P i y := by
    simp [R₁, fourierReducedResolvent, S, gap, lam]
  have hS (y : E) : ∑ i ∈ S, P i y = y - P 2 y := by
    apply eq_sub_of_add_eq
    have hy : (∑ i, P i y) = y := by
      simpa using congrArg (fun f : E →L[ℂ] E ↦ f y) hsum
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ (2 : Fin 7))).trans hy
  have hZL (i : Fin 7) (y : E) : Z (P i y) = gap i • P i y := by
    have hl := congrArg (fun f : E →L[ℂ] E ↦ f y) (hJP i)
    simp at hl
    simp [Z, hl, gap, ω, sub_smul]
  have hZR (i : Fin 7) (y : E) : P i (Z y) = gap i • P i y := by
    have hr := congrArg (fun f : E →L[ℂ] E ↦ f y) (hPJ i)
    simp at hr
    simp [Z, hr, gap, ω, sub_smul]
  refine ⟨?_, ?_, ?_⟩
  · change ‖∑ i ∈ S, (gap i)⁻¹ • P i‖ ≤ 6 * P₀
    calc
      _ ≤ ∑ i ∈ S, ‖(gap i)⁻¹ • P i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, P₀ := Finset.sum_le_sum fun i hi ↦ by
        have hinv : ‖(gap i)⁻¹‖ ≤ 1 := by
          rw [norm_inv, ← inv_one]
          exact (inv_le_inv₀ (zero_lt_one.trans_le (hD i hi)) zero_lt_one).mpr (hD i hi)
        rw [norm_smul]
        simpa only [one_mul] using mul_le_mul hinv (hP i) (norm_nonneg _) zero_le_one
      _ = _ := by simp [S]
  · intro y
    change Z (R₁ y) = _ ∧ R₁ (Z y) = _
    constructor
    · calc
        Z (R₁ y) = ∑ i ∈ S, P i y := by
          rw [hRapp, map_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul, hZL, smul_smul, inv_mul_cancel₀ (hne i hi), one_smul]
        _ = _ := hS y
    · calc
        R₁ (Z y) = ∑ i ∈ S, P i y := by
          rw [hRapp]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hZR, smul_smul, inv_mul_cancel₀ (hne i hi), one_smul]
        _ = _ := hS y
  · intro v hv
    have hZv : Z v = 0 := by simp [Z, hv, lam, ω]
    rw [hRapp]
    apply Finset.sum_eq_zero
    intro i hi
    have hz := hZR i v
    rw [hZv, map_zero] at hz
    have hPi : P i v = 0 := (smul_eq_zero.mp hz.symm).resolve_left (hne i hi)
    simp [hPi]

theorem prescribedFirstHarmonicBounds : PrescribedFirstHarmonicBounds := by
  intro d hd E _ _ P J' v ℓ eₐ
  dsimp only
  intro hPform heₐv heₐ hP hR y
  let P₀ := supplementDyadic 18100000
  let R₁ := fourierReducedResolvent d.omegaStar P
  let av := ‖v‖
  let b := prescribedFourierCrossingSpeed d
  let μ := -(ℓ y).re / b
  let in₁ := y + (μ : ℂ) • J' v
  let g := R₁ in₁
  let h₁ := g - eₐ g • v
  have hav : 0 < av := norm_pos_iff.mpr (fun hv ↦ by simpa [hv] using heₐv)
  have hP₀ : 0 ≤ P₀ := (zpow_pos (by norm_num) _).le
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩ := hd
  have hb' : 1 < |b| := (by norm_num : (1 : ℝ) < 97 / 50).trans hb
  have hμℓ : |μ| ≤ ‖ℓ y‖ := by
    dsimp only [μ]
    rw [abs_div, abs_neg]
    exact (div_le_self (abs_nonneg _) hb'.le).trans (Complex.abs_re_le_norm _)
  have hℓ (x : E) : ‖ℓ x‖ * av ≤ P₀ * ‖x‖ := by
    rw [← norm_smul, ← hPform x]
    exact ((P 2).le_opNorm x).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have hμv : |μ| * av ≤ P₀ * ‖y‖ :=
    (mul_le_mul_of_nonneg_right hμℓ hav.le).trans (hℓ y)
  have hin : ‖in₁‖ ≤ (1 + P₀ * ‖J'‖) * ‖y‖ := by
    calc
      _ ≤ ‖y‖ + ‖(μ : ℂ) • J' v‖ := norm_add_le _ _
      _ = ‖y‖ + |μ| * ‖J' v‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖y‖ + |μ| * (‖J'‖ * av) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (J'.le_opNorm v) (abs_nonneg _))
      _ = ‖y‖ + (|μ| * av) * ‖J'‖ := by ring
      _ ≤ ‖y‖ + (P₀ * ‖y‖) * ‖J'‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hμv (norm_nonneg _))
      _ = _ := by ring
  have hg : ‖g‖ ≤ 6 * P₀ * ((1 + P₀ * ‖J'‖) * ‖y‖) := by
    apply (R₁.le_opNorm in₁).trans
    exact mul_le_mul hR hin (norm_nonneg _) (mul_nonneg (by norm_num) hP₀)
  have hea : ‖eₐ g‖ ≤ ‖g‖ := by
    simpa only [one_mul] using (eₐ.le_opNorm g).trans
      (mul_le_mul_of_nonneg_right heₐ (norm_nonneg _))
  change |μ| ≤ P₀ * ‖y‖ / av ∧ eₐ h₁ = 0 ∧ _
  refine ⟨(le_div_iff₀ hav).mpr hμv, ?_, ?_⟩
  · simp [h₁, heₐv]
  · calc
      ‖h₁‖ ≤ ‖g‖ + ‖eₐ g • v‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖g‖ * av := by
        rw [norm_smul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hea hav.le)
      _ = (1 + av) * ‖g‖ := by ring
      _ ≤ (1 + av) * (6 * P₀ * ((1 + P₀ * ‖J'‖) * ‖y‖)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring

end ForsytheCG