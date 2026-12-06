module

public import RestartedCG.QuarticExampleAugmentedStatement
public import RestartedCG.QuarticExampleResonant

@[expose] public section


namespace ForsytheCG

theorem prescribedAugmentedFirstHarmonic : PrescribedAugmentedFirstHarmonic := by
  intro d hd E _ _ J J' P v ℓ eₐ
  dsimp only
  intro hsum hJP hPJ hP hPform hJv hℓv hea hb y
  let b := prescribedFourierCrossingSpeed d
  let c := ℓ (J' v)
  let lam := fourierSpectrumValue d.omegaStar 2
  let Z := lam • ContinuousLinearMap.id ℂ E - J
  let R₁ := fourierReducedResolvent d.omegaStar P
  have hc : c.re = b := hb
  have hv : v ≠ 0 := fun hv ↦ by simpa [hv] using hea
  have hb₀ : b ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hb₀, _⟩ := hd
    change (97 / 50 : ℝ) < |b| at hb₀
    exact abs_pos.mp ((by norm_num : (0 : ℝ) < 97 / 50).trans hb₀)
  have hres := (prescribedReducedResolvent d hd E J P hsum hJP hPJ hP).2.1
  have hZv : Z v = 0 := by simp [Z, lam, hJv]
  have hℓZ (x : E) : ℓ (Z x) = 0 := by
    have hp := congrArg (fun f : E →L[ℂ] E ↦ f x) (hPJ 2)
    simp at hp
    have hzero : P 2 (Z x) = 0 := by simp [Z, lam, hp]
    rw [hPform] at hzero
    exact (smul_eq_zero.mp hzero).resolve_right hv
  obtain ⟨⟨μ, ν⟩, ⟨hμ, hν, _, _⟩, _⟩ :=
    prescribedFirstHarmonicParameters d hd c.im (ℓ y)
  change -b * μ = (ℓ y).re at hμ
  change -c.im * μ + ν = (ℓ y).im at hν
  let x : E := y + (μ : ℂ) • J' v
  let g := R₁ x
  let h := g - eₐ g • v
  have hℓx : ℓ x = (ν : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [x, smul_eq_mul, Complex.mul_re, ← show c = ℓ (J' v) from rfl, hc]
      linarith only [hμ]
    · simp [x, smul_eq_mul, Complex.mul_im, ← show c = ℓ (J' v) from rfl]
      linarith only [hν]
  have hZh : Z h = x - ((ν : ℂ) * Complex.I) • v := by
    have hx := (hres x).1
    change Z (R₁ x) = x - P 2 x at hx
    rw [hPform, hℓx] at hx
    simpa [h, hZv, g] using hx
  have heah : eₐ h = 0 := by simp [h, hea]
  have hy : Z h - (μ : ℂ) • J' v + ((ν : ℂ) * Complex.I) • v = y := by
    rw [hZh]
    dsimp only [x]
    abel
  refine ⟨(h, μ, ν), ⟨heah, hy⟩, ?_⟩
  rintro ⟨u, m, n⟩ ⟨huea, hu⟩
  change eₐ u = 0 at huea
  change Z u - (m : ℂ) • J' v + ((n : ℂ) * Complex.I) • v = y at hu
  have hℓu : -(m : ℂ) * c + (n : ℂ) * Complex.I = ℓ y := by
    simpa [hℓZ, hℓv, smul_eq_mul, c] using congrArg ℓ hu
  have hm : m = μ := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hb₀)
    have hm' := congrArg Complex.re hℓu
    simp [Complex.mul_re, hc] at hm'
    linarith only [hμ, hm']
  have hn : n = ν := by
    have hn' := congrArg Complex.im hℓu
    simp [Complex.mul_im, hm] at hn'
    linarith only [hν, hn']
  subst m
  subst n
  have hZu : Z u = Z h := by
    have heq := congrArg (fun a : E ↦ a + (μ : ℂ) • J' v) (add_right_cancel (hu.trans hy.symm))
    simpa using heq
  have hZuh : Z (u - h) = 0 := by rw [map_sub, hZu, sub_self]
  have huv := (hres (u - h)).2
  change R₁ (Z (u - h)) = (u - h) - P 2 (u - h) at huv
  rw [hZuh, map_zero, hPform] at huv
  have hdiff : u - h = ℓ (u - h) • v := sub_eq_zero.mp huv.symm
  have hℓdiff : ℓ (u - h) = 0 := by
    have he := congrArg eₐ hdiff
    simpa [map_sub, huea, heah, hea, smul_eq_mul] using he.symm
  rw [hℓdiff, zero_smul] at hdiff
  exact Prod.ext (sub_eq_zero.mp hdiff) rfl

end ForsytheCG