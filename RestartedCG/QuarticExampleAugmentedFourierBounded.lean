module

public import RestartedCG.QuarticExampleAugmentedFourierBoundedStatement
public import RestartedCG.QuarticExampleAugmentedFourier
public import RestartedCG.QuarticExampleFourierNormAssembly

@[expose] public section


namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 1200000 in
theorem prescribedBoundedAugmentedFourierInverse : PrescribedBoundedAugmentedFourierInverse := by
  intro E _ _ c y
  dsimp only
  intro hy hySum
  let P₀ := supplementDyadic 18100000
  let Z := augmentedFourierZ c
  let R := fourierResolvent c.d.omegaStar c.P
  let R₁ := fourierReducedResolvent c.d.omegaStar c.P
  let b := prescribedFourierCrossingSpeed c.d
  let slope := c.ell (c.Jprime c.v)
  obtain ⟨⟨h, μ, ν⟩, ⟨hSym, hGauge, hEq⟩, hUnique⟩ := prescribedAugmentedFourierInverse E c y hy
  dsimp only at hSym hGauge hEq
  obtain ⟨hR, _⟩ := prescribedFourierResolvent c.d c.certificate E c.J c.P
    c.projector_sum c.J_projector c.projector_J c.projector_norm
  obtain ⟨hR₁Norm, hR₁, hR₁v⟩ := prescribedReducedResolvent c.d c.certificate E c.J c.P
    c.projector_sum c.J_projector c.projector_J c.projector_norm
  have hMode : fourierModeValue c.d.omegaStar 1 = fourierSpectrumValue c.d.omegaStar 2 := by
    have hRe : fourierSpectrumReal (2 : Fin 7) = 0 := rfl
    have hIm : fourierSpectrumImaginary (2 : Fin 7) = 1 := rfl
    apply Complex.ext <;> norm_num [fourierModeValue, fourierSpectrumValue, hRe, hIm]
  have hR₁' (x : E) : R₁ (Z 1 x) = x - c.P 2 x := by
    simpa only [Z, augmentedFourierZ, hMode, R₁] using (hR₁ x).2
  have h1 : Z 1 (h 1) - ((μ : ℂ) • c.Jprime c.v - (Complex.I * (ν : ℂ)) • c.v) = y 1 := by
    simpa [augmentedFourierApply, Z] using hEq 1
  have hEllZ (x : E) : c.ell (Z 1 x) = 0 := by
    simp only [Z, augmentedFourierZ, hMode, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_sub, map_smul, smul_eq_mul, c.ell_J, sub_self]
  have hParams := congrArg c.ell h1
  simp only [map_sub, hEllZ, map_smul, smul_eq_mul, c.ell_v, mul_one, zero_sub] at hParams
  change -((μ : ℂ) * slope - Complex.I * (ν : ℂ)) = c.ell (y 1) at hParams
  have hReal := congrArg Complex.re hParams
  have hImag := congrArg Complex.im hParams
  simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, sub_zero] at hReal
  simp only [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, add_zero, one_mul, zero_add] at hImag
  have hbne : b ≠ 0 := by
    obtain ⟨r, hr, _⟩ := prescribedFirstHarmonicParameters c.d c.certificate 0 1
    have hr' : -b * r.1 = 1 := hr.1
    intro hb
    simp [hb] at hr'
  have hμForm : μ = -(c.ell (y 1)).re / b := by
    have hb : slope.re = b := c.crossing
    rw [hb] at hReal
    apply (eq_div_iff hbne).mpr
    linarith only [hReal]
  have hνForm : ν = (c.ell (y 1)).im + μ * slope.im := by linarith only [hImag]
  let g := R₁ (y 1 + (μ : ℂ) • c.Jprime c.v)
  have hg : h 1 - c.P 2 (h 1) = g := by
    rw [← hR₁']
    have hh : Z 1 (h 1) = y 1 + (μ : ℂ) • c.Jprime c.v - (Complex.I * (ν : ℂ)) • c.v := by
      exact (sub_eq_iff_eq_add.mp h1).trans (by abel)
    rw [hh, map_sub, map_smul, hR₁v c.v c.J_v, smul_zero, sub_zero]
  have hForm : h 1 = g - c.a g • c.v := by
    rw [c.projector_centre] at hg
    have hh := congrArg c.a hg
    simp only [map_sub, hGauge, map_smul, smul_eq_mul, c.a_v, mul_one, zero_sub] at hh
    rw [← hh, neg_smul, sub_neg_eq_add, ← hg, sub_add_cancel]
  have hAv : 1 ≤ ‖c.v‖ := by
    calc
      1 = ‖c.a c.v‖ := by simp [c.a_v]
      _ ≤ ‖c.a‖ * ‖c.v‖ := c.a.le_opNorm _
      _ ≤ 1 * ‖c.v‖ := mul_le_mul_of_nonneg_right c.a_norm (norm_nonneg _)
      _ = _ := one_mul _
  have hAvPos : 0 < ‖c.v‖ := zero_lt_one.trans_le hAv
  have hP : 1 ≤ P₀ := by
    dsimp only [P₀, supplementDyadic]
    exact one_le_zpow₀ (by norm_num) (by norm_num)
  have hP₀ : 0 ≤ P₀ := zero_le_one.trans hP
  have hEll (x : E) : ‖c.ell x‖ ≤ P₀ * ‖x‖ / ‖c.v‖ := by
    apply (le_div_iff₀ hAvPos).mpr
    rw [← norm_smul, ← c.projector_centre]
    exact ((c.P 2).le_opNorm x).trans (mul_le_mul_of_nonneg_right (c.projector_norm 2) (norm_nonneg _))
  have hSlope : |slope.im| ≤ P₀ * ‖c.Jprime‖ := by
    apply (le_of_mul_le_mul_right _ hAvPos)
    calc
      _ ≤ ‖slope‖ * ‖c.v‖ := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) hAvPos.le
      _ ≤ P₀ * ‖c.Jprime c.v‖ := (le_div_iff₀ hAvPos).mp (hEll _)
      _ ≤ P₀ * (‖c.Jprime‖ * ‖c.v‖) := mul_le_mul_of_nonneg_left (c.Jprime.le_opNorm _) hP₀
      _ = _ := by ring
  have hνBound : |ν| ≤ (1 + P₀ * ‖c.Jprime‖) * (P₀ * ‖y 1‖ / ‖c.v‖) := by
    rw [hνForm]
    have hμBound := (prescribedFirstHarmonicBounds c.d c.certificate E c.P c.Jprime c.v c.ell c.a
      c.projector_centre c.a_v c.a_norm (c.projector_norm 2) hR₁Norm (y 1)).1
    change |-(c.ell (y 1)).re / b| ≤ P₀ * ‖y 1‖ / ‖c.v‖ at hμBound
    rw [← hμForm] at hμBound
    calc
      _ ≤ |(c.ell (y 1)).im| + |μ * slope.im| := abs_add_le _ _
      _ = _ + |μ| * |slope.im| := by rw [abs_mul]
      _ ≤ (P₀ * ‖y 1‖ / ‖c.v‖) + (P₀ * ‖y 1‖ / ‖c.v‖) * (P₀ * ‖c.Jprime‖) :=
        add_le_add ((Complex.abs_im_le_norm _).trans (hEll _))
          (mul_le_mul hμBound hSlope (abs_nonneg _) (div_nonneg (mul_nonneg hP₀ (norm_nonneg _)) hAvPos.le))
      _ = _ := by ring
  have hnon (k : ℤ) (hk : fourierNonresonant k) : ‖h k‖ ≤ (7 * P₀ / (1 + |(k : ℝ)|)) * ‖y k‖ := by
    have hne : k ≠ 1 ∧ k ≠ -1 := by
      rcases hk with rfl | hk
      · norm_num
      · constructor <;> intro h <;> simp [h] at hk
    have hh := hEq k
    simp only [augmentedFourierApply, hne.1, hne.2, if_false, sub_zero] at hh
    have heq : h k = R k (y k) := by
      rw [← hh]
      exact (((hR k hk).2 (h k)).2).symm
    rw [heq]
    exact ((R k).le_opNorm (y k)).trans (mul_le_mul_of_nonneg_right (hR k hk).1 (norm_nonneg _))
  have hfirst := prescribedFirstHarmonicBounds c.d c.certificate E c.P c.Jprime c.v c.ell c.a
    c.projector_centre c.a_v c.a_norm (c.projector_norm 2) hR₁Norm (y 1)
  have hμBound : |μ| ≤ P₀ * ‖y 1‖ / ‖c.v‖ := by rw [hμForm]; exact hfirst.1
  have h1Bound : ‖h 1‖ ≤ (1 + ‖c.v‖) * (6 * P₀) * (1 + P₀ * ‖c.Jprime‖) * ‖y 1‖ := by
    rw [hForm]
    change ‖g - c.a g • c.v‖ ≤ _
    have hgForm : g = R₁ (y 1 + ((-(c.ell (y 1)).re / b : ℝ) : ℂ) • c.Jprime c.v) := by
      dsimp only [g]
      rw [hμForm]
    rw [hgForm]
    exact hfirst.2.2
  obtain ⟨hSum, hNorm⟩ := prescribedFourierNormAssembly E h y μ ν P₀ ‖c.v‖ ‖c.Jprime‖
    hP hAv (norm_nonneg _) hySum hnon h1Bound (by rw [hSym 1, c.conjugate_norm])
    (by rw [hy 1, c.conjugate_norm]) hμBound hνBound
  exact ⟨(h, μ, ν), ⟨hSym, hGauge, hEq, hSum, hNorm⟩,
    fun candidate hc ↦ hUnique candidate ⟨hc.1, hc.2.1, hc.2.2.1⟩⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedBoundedAugmentedFourierInverse
