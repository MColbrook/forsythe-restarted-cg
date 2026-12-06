module

public import RestartedCG.QuarticExampleAugmentedFourierStatement
public import RestartedCG.QuarticExampleFourier
public import RestartedCG.QuarticExampleResonant

@[expose] public section


namespace ForsytheCG

open ProofProject

private theorem nonresonant_of_ne (k : ℤ) (hp : k ≠ 1) (hm : k ≠ -1) : fourierNonresonant k := by
  by_cases h0 : k = 0
  · exact Or.inl h0
  · right
    by_cases hpos : 0 ≤ k
    · have h : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      rwa [abs_of_nonneg (by exact_mod_cast hpos)]
    · have h : (2 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast (show 2 ≤ -k by omega)
      rwa [abs_of_nonpos (by exact_mod_cast (show k ≤ 0 by omega))]

private theorem mode_one (ω : ℝ) : fourierModeValue ω 1 = fourierSpectrumValue ω 2 := by
  have hRe : fourierSpectrumReal (2 : Fin 7) = 0 := rfl
  have hIm : fourierSpectrumImaginary (2 : Fin 7) = 1 := rfl
  apply Complex.ext <;> norm_num [fourierModeValue, fourierSpectrumValue, hRe, hIm]

private theorem mode_conj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : PrescribedAugmentedFourierData E) (k : ℤ) (x : E) :
    c.conjugate (augmentedFourierZ c k x) = augmentedFourierZ c (-k) (c.conjugate x) := by
  have hmode : star (fourierModeValue c.d.omegaStar k) = fourierModeValue c.d.omegaStar (-k) := by
    apply Complex.ext <;> simp [fourierModeValue, neg_mul]
  simp only [augmentedFourierZ, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, c.conjugate_sub, c.conjugate_smul, c.conjugate_J, hmode]

set_option maxHeartbeats 1000000 in
theorem prescribedAugmentedFourierInverse : PrescribedAugmentedFourierInverse := by
  intro E _ _ c y hy
  let Z := augmentedFourierZ c
  let R := fourierResolvent c.d.omegaStar c.P
  let R₁ := fourierReducedResolvent c.d.omegaStar c.P
  obtain ⟨hR, _⟩ := prescribedFourierResolvent c.d c.certificate E c.J c.P
    c.projector_sum c.J_projector c.projector_J c.projector_norm
  obtain ⟨_, hR₁, _⟩ := prescribedReducedResolvent c.d c.certificate E c.J c.P
    c.projector_sum c.J_projector c.projector_J c.projector_norm
  change ∀ k, fourierNonresonant k → _ ∧ ∀ x, Z k (R k x) = x ∧ R k (Z k x) = x at hR
  have hR₁' (x : E) : Z 1 (R₁ x) = x - c.P 2 x ∧ R₁ (Z 1 x) = x - c.P 2 x := by
    simpa only [Z, augmentedFourierZ, mode_one, R₁] using hR₁ x
  let b := prescribedFourierCrossingSpeed c.d
  let w := c.ell (c.Jprime c.v)
  obtain ⟨u, hu, _⟩ := prescribedFirstHarmonicParameters c.d c.certificate w.im (c.ell (y 1))
  let μ := u.1
  let ν := u.2
  have hμ : -b * μ = (c.ell (y 1)).re := hu.1
  have hν : -w.im * μ + ν = (c.ell (y 1)).im := hu.2.1
  let f := y 1 + (μ : ℂ) • c.Jprime c.v
  let h₁ := R₁ f - c.a (R₁ f) • c.v
  let h (k : ℤ) := if k = 1 then h₁ else if k = -1 then c.conjugate h₁ else R k (y k)
  have h1 : h 1 = h₁ := if_pos rfl
  have hm1 : h (-1) = c.conjugate h₁ := by simp [h]
  have hZV : Z 1 c.v = 0 := by
    simp only [Z, augmentedFourierZ, mode_one, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, c.J_v, sub_self]
  have hA : c.a h₁ = 0 := by simp [h₁, map_smul, c.a_v]
  have hEll : c.ell f = Complex.I * (ν : ℂ) := by
    change c.ell (y 1 + (μ : ℂ) • c.Jprime c.v) = Complex.I * (ν : ℂ)
    rw [map_add, map_smul, smul_eq_mul]
    change c.ell (y 1) + (μ : ℂ) * w = _
    have hb : w.re = b := c.crossing
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, sub_zero]
      rw [hb]
      linarith only [hμ]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, add_zero, one_mul, zero_add]
      linarith only [hν]
  let first := (μ : ℂ) • c.Jprime c.v - (Complex.I * (ν : ℂ)) • c.v
  have hEq1 : Z 1 h₁ - first = y 1 := by
    change Z 1 (R₁ f - c.a (R₁ f) • c.v) - first = _
    rw [map_sub, map_smul, hZV, smul_zero, sub_zero, (hR₁' f).1, c.projector_centre, hEll]
    dsimp only [first, f]
    abel
  have hSymm : ∀ k, h (-k) = c.conjugate (h k) := by
    intro k
    by_cases hk : k = 1
    · subst k
      rw [h1, hm1]
    by_cases hk' : k = -1
    · subst k
      rw [neg_neg, h1, hm1, c.conjugate_invol]
    have hmk : -k ≠ 1 := by omega
    have hmk' : -k ≠ -1 := by omega
    simp only [h, hk, hk', hmk, hmk', if_false]
    have hEq := mode_conj c k (R k (y k))
    change c.conjugate (Z k (R k (y k))) = Z (-k) (c.conjugate (R k (y k))) at hEq
    rw [((hR k (nonresonant_of_ne k hk hk')).2 (y k)).1, ← hy k] at hEq
    rw [hEq, ((hR (-k) (nonresonant_of_ne (-k) hmk hmk')).2 _).2]
  have hAll : ∀ k, augmentedFourierApply c h μ ν k = y k := by
    intro k
    by_cases hk : k = 1
    · subst k
      simpa [augmentedFourierApply, h1, first, Z] using hEq1
    by_cases hk' : k = -1
    · subst k
      have hh := congrArg c.conjugate hEq1
      rw [c.conjugate_sub, ← hy, show c.conjugate (Z 1 h₁) = Z (-1) (c.conjugate h₁) from mode_conj c 1 h₁] at hh
      have hneq : (-1 : ℤ) ≠ 1 := by decide
      simpa [augmentedFourierApply, hneq, hm1, first, Z] using hh
    simp only [augmentedFourierApply, hk, hk', if_false, sub_zero, h, ← show Z = augmentedFourierZ c from rfl]
    exact ((hR k (nonresonant_of_ne k hk hk')).2 (y k)).1
  refine ⟨(h, μ, ν), ⟨hSymm, by simpa only [h1] using hA, hAll⟩, ?_⟩
  intro candidate hc
  rcases candidate with ⟨uH, uμ, uν⟩
  obtain ⟨hcSymm, hcA, hcEq⟩ := hc
  dsimp only at hcSymm hcA hcEq
  have hEllZ (x : E) : c.ell (Z 1 x) = 0 := by
    simp only [Z, augmentedFourierZ, mode_one, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub,
      map_smul, smul_eq_mul, c.ell_J, sub_self]
  have hCandidate1 : Z 1 (uH 1) - ((uμ : ℂ) • c.Jprime c.v - (Complex.I * (uν : ℂ)) • c.v) = y 1 := by
    simpa [augmentedFourierApply, Z] using hcEq 1
  have hCandidateParam := congrArg c.ell hCandidate1
  simp only [map_sub, hEllZ, map_smul, smul_eq_mul, c.ell_v, mul_one, zero_sub] at hCandidateParam
  change -((uμ : ℂ) * w - Complex.I * (uν : ℂ)) = c.ell (y 1) at hCandidateParam
  have hCandidateRe := congrArg Complex.re hCandidateParam
  have hCandidateIm := congrArg Complex.im hCandidateParam
  simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero] at hCandidateRe
  simp only [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, add_zero,
    one_mul, zero_add] at hCandidateIm
  have hbne : b ≠ 0 := by
    obtain ⟨p, hp, _⟩ := prescribedFirstHarmonicParameters c.d c.certificate 0 1
    have hp' : -b * p.1 = 1 := hp.1
    intro hb
    simp [hb] at hp'
  have hμeq : uμ = μ := by
    have hb : w.re = b := c.crossing
    rw [hb] at hCandidateRe
    have heq : b * uμ = b * μ := by linarith only [hCandidateRe, hμ]
    exact mul_left_cancel₀ hbne heq
  have hνeq : uν = ν := by
    rw [hμeq] at hCandidateIm
    linarith only [hCandidateIm, hν]
  have hu1 : uH 1 = h₁ := by
    rw [hμeq, hνeq] at hCandidate1
    change Z 1 (uH 1) - first = y 1 at hCandidate1
    have hZeq : Z 1 (uH 1) = Z 1 h₁ := by
      simpa only [sub_add_cancel] using congrArg (fun u : E ↦ u + first) (hCandidate1.trans hEq1.symm)
    have hz : Z 1 (uH 1 - h₁) = 0 := by rw [map_sub, hZeq, sub_self]
    have heq := (hR₁' (uH 1 - h₁)).2
    rw [hz, map_zero, c.projector_centre] at heq
    have hDiff := (sub_eq_zero.mp heq.symm)
    have hAEq := congrArg c.a hDiff
    simp only [map_sub, hcA, hA, sub_self, map_smul, smul_eq_mul, c.a_v, mul_one] at hAEq
    have hEllSub : c.ell (uH 1 - h₁) = 0 := by rw [map_sub]; exact hAEq.symm
    rw [hEllSub, zero_smul] at hDiff
    exact sub_eq_zero.mp hDiff
  have hU : uH = h := by
    funext k
    by_cases hk : k = 1
    · subst k
      rw [hu1, h1]
    by_cases hk' : k = -1
    · subst k
      rw [hcSymm 1, hu1, hm1]
    have hh := hcEq k
    simp only [augmentedFourierApply, hk, hk', if_false, sub_zero, ← show Z = augmentedFourierZ c from rfl] at hh
    simp only [h, hk, hk', if_false]
    rw [← hh, ((hR k (nonresonant_of_ne k hk hk')).2 _).2]
  rw [hU, hμeq, hνeq]

end ForsytheCG

#print axioms ForsytheCG.prescribedAugmentedFourierInverse
