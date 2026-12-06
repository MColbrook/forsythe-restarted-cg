module

public import ProofProject.SixNodePositiveQuadraticGcdAllocationActual
public import ProofProject.SixNodeQuadraticGcdTwoFaceReturnCompletionProvider

@[expose] public section


/-!
# Split roots at a positive quadratic-gcd collision

The boundary version of the quadratic-gcd split-root constructor obtains
positivity of the fixed-sheet energy from its two-face support. At an
all-positive point the same construction applies with the simpler positive
weight energy theorem. This module gives that variant and removes all
explicit root choices from its public input.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 6000000

/-- Explicit roots of a positive proper quadratic-gcd factorization determine
the tied analytic split used by the same and mixed allocations. -/
theorem
    exists_sixNodeQuadraticGcdSplitRootData_of_explicitPositiveQuadraticGcdRoots
    {lam base : Fin 6 → ℝ}
    {G A B : Polynomial ℝ} {r₀ r₁ a b : ℝ}
    (hlam : Function.Injective lam)
    (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (hGform : G = (X - C r₀) * (X - C r₁))
    (hAform : A = X - C a) (hBform : B = X - C b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    ∃ split : SixNodeQuadraticGcdSplitRootData
        (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
          r₀ r₁ a b,
      sixNodeQuadraticGcdSameLeft (split.root 0) =
          sixNodeCanonicalCubic lam base ∧
        sixNodeQuadraticGcdSameRight (split.root 0) =
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  let D := sixNodeNodalPolynomial lam
  let C₀ := threeStepWeightEnergy lam base
  have hC₀pos : 0 < C₀ := by
    simpa only [C₀] using
      sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase
  have hbaseFactor : D + C C₀ =
      ((X - C r₀) * (X - C r₁)) ^ 2 *
        ((X - C a) * (X - C b)) := by
    calc
      D + C C₀ = sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
        simpa only [D, C₀] using hfixed.symm
      _ = ((X - C r₀) * (X - C r₁)) ^ 2 *
          ((X - C a) * (X - C b)) := by
        rw [hPA, hQB, hGform, hAform, hBform]
        ring
  have hD₀ : D.eval r₀ = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₀) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    linarith
  have hD₁ : D.eval r₁ = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₁) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    linarith
  have hDa : D.eval a = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval a) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, mul_zero] at he
    linarith
  have hDb : D.eval b = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval b) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, mul_zero] at he
    linarith
  have hGr₀ : G.eval r₀ = 0 := by rw [hGform]; simp
  have hGr₁ : G.eval r₁ = 0 := by rw [hGform]; simp
  obtain ⟨H₀, s₀, hH₀factor, _hH₀pos, hs₀A, hs₀zero,
      hs₀strict, hs₀slope, hs₀sq⟩ :=
    exists_sixNode_quadraticCommonFactorRoot_positiveMorseCoordinate
      hfixed hC₀pos hPA hQB hGr₀
  obtain ⟨H₁, s₁, hH₁factor, _hH₁pos, hs₁A, hs₁zero,
      hs₁strict, hs₁slope, hs₁sq⟩ :=
    exists_sixNode_quadraticCommonFactorRoot_positiveMorseCoordinate
      hfixed hC₀pos hPA hQB hGr₁
  have hH₀eq : H₀ = (X - C r₁) ^ 2 *
      ((X - C a) * (X - C b)) := by
    apply mul_left_cancel₀
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r₀))
    calc
      (X - C r₀) ^ 2 * H₀ =
          D - C (D.eval r₀) := hH₀factor.symm
      _ = D + C C₀ := by rw [hD₀]; simp
      _ = ((X - C r₀) * (X - C r₁)) ^ 2 *
          ((X - C a) * (X - C b)) := hbaseFactor
      _ = (X - C r₀) ^ 2 *
          ((X - C r₁) ^ 2 * ((X - C a) * (X - C b))) := by ring
  have hH₁eq : H₁ = (X - C r₀) ^ 2 *
      ((X - C a) * (X - C b)) := by
    apply mul_left_cancel₀
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r₁))
    calc
      (X - C r₁) ^ 2 * H₁ =
          D - C (D.eval r₁) := hH₁factor.symm
      _ = D + C C₀ := by rw [hD₁]; simp
      _ = ((X - C r₀) * (X - C r₁)) ^ 2 *
          ((X - C a) * (X - C b)) := hbaseFactor
      _ = (X - C r₁) ^ 2 *
          ((X - C r₀) ^ 2 * ((X - C a) * (X - C b))) := by ring
  have hr₀b : r₀ ≠ b := by
    intro hr
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₀) hH₀eq
    rw [← hr] at he
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      mul_zero] at he
    linarith
  have hr₁b : r₁ ≠ b := by
    intro hr
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₁) hH₁eq
    rw [← hr] at he
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      mul_zero] at he
    linarith
  have hab : a ≠ b := by
    intro habEq
    rcases hcoprime with ⟨U, V, hbezout⟩
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval a) hbezout
    rw [hAform, hBform, ← habEq] at he
    simpa using he
  have hDdera : D.derivative.eval a ≠ 0 := by
    have hDpoly : D = (X - C a) *
        (((X - C r₀) * (X - C r₁)) ^ 2 * (X - C b)) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C a) *
            (((X - C r₀) * (X - C r₁)) ^ 2 * (X - C b)) -
              C C₀ := by rw [hbaseFactor]; ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (pow_ne_zero 2 (mul_ne_zero
        (sub_ne_zero.mpr hr₀a.symm) (sub_ne_zero.mpr hr₁a.symm)))
      (sub_ne_zero.mpr hab)
  have hDderb : D.derivative.eval b ≠ 0 := by
    have hDpoly : D = (X - C b) *
        (((X - C r₀) * (X - C r₁)) ^ 2 * (X - C a)) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C b) *
            (((X - C r₀) * (X - C r₁)) ^ 2 * (X - C a)) -
              C C₀ := by rw [hbaseFactor]; ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (pow_ne_zero 2 (mul_ne_zero
        (sub_ne_zero.mpr hr₀b.symm) (sub_ne_zero.mpr hr₁b.symm)))
      (sub_ne_zero.mpr hab.symm)
  have hs₀deriv : deriv s₀ r₀ ≠ 0 := by
    rw [hs₀strict.hasDerivAt.deriv]
    exact hs₀slope
  have hs₁deriv : deriv s₁ r₁ ≠ 0 := by
    rw [hs₁strict.hasDerivAt.deriv]
    exact hs₁slope
  obtain ⟨split⟩ := exists_sixNodeQuadraticGcdSplitRootData
    (sixNodeNodalPolynomial_isMonicOfDegree lam) hbaseFactor hD₀ hD₁
      hDa hDb hr₀r₁ hr₀a hr₀b hr₁a hr₁b hab hs₀A hs₀zero
        hs₀deriv hs₀sq hs₁A hs₁zero hs₁deriv hs₁sq hDdera hDderb
  have hPzero : sixNodeQuadraticGcdSameLeft (split.root 0) =
      sixNodeCanonicalCubic lam base := by
    rw [split.sameLeft_zero, ← hAform, ← hGform, ← hPA]
  have hQzero : sixNodeQuadraticGcdSameRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [split.sameRight_zero, ← hBform, ← hGform, ← hQB]
  exact ⟨split, hPzero, hQzero⟩

/-- A positive fixed-sheet factorization with a monic quadratic common
factor and coprime monic linear quotients supplies its split-root data. -/
theorem exists_sixNodeQuadraticGcdSplitRootData_of_positiveQuadraticGcd
    {lam base : Fin 6 → ℝ} {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    ∃ r₀ r₁ a b : ℝ,
      ∃ split : SixNodeQuadraticGcdSplitRootData
          (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
            r₀ r₁ a b,
        sixNodeQuadraticGcdSameLeft (split.root 0) =
            sixNodeCanonicalCubic lam base ∧
          sixNodeQuadraticGcdSameRight (split.root 0) =
            sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  obtain ⟨hPsign, _hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hbase hfixed
  obtain ⟨x, hx, y, hy, z, hz, hPfactor, hGcase⟩ :=
    monicQuadraticFactor_of_fixedSheetCubic hord
      (sixNodeCanonicalCubic_isMonicOfDegree lam base) hPsign hG hA hPA
  have hxy : x < y := hx.2.trans (hord.2.1.trans hy.1)
  have hyz : y < z := hy.2.trans (hord.2.2.2.1.trans hz.1)
  have hxz : x < z := hxy.trans hyz
  obtain ⟨k, hBk⟩ := Polynomial.isMonicOfDegree_one_iff.mp hB
  let b := -k
  have hBform : B = X - C b := by
    rw [hBk]
    simp only [b, map_neg, sub_neg_eq_add]
  rcases hGcase with hGxy | hGxz | hGyz
  · have hAform : A = X - C z := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C z) := by rw [hGxy]
    obtain ⟨split, hPzero, hQzero⟩ :=
      exists_sixNodeQuadraticGcdSplitRootData_of_explicitPositiveQuadraticGcdRoots
        hord.injective hbase hfixed hPA hQB hcoprime hGxy hAform hBform
          (ne_of_lt hxy) (ne_of_lt hxz) (ne_of_lt hyz)
    exact ⟨x, y, z, b, split, hPzero, hQzero⟩
  · have hAform : A = X - C y := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C y) := by rw [hGxz]; ring
    obtain ⟨split, hPzero, hQzero⟩ :=
      exists_sixNodeQuadraticGcdSplitRootData_of_explicitPositiveQuadraticGcdRoots
        hord.injective hbase hfixed hPA hQB hcoprime hGxz hAform hBform
          (ne_of_lt hxz) (ne_of_lt hxy) (ne_of_gt hyz)
    exact ⟨x, z, y, b, split, hPzero, hQzero⟩
  · have hAform : A = X - C x := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C x) := by rw [hGyz]; ring
    obtain ⟨split, hPzero, hQzero⟩ :=
      exists_sixNodeQuadraticGcdSplitRootData_of_explicitPositiveQuadraticGcdRoots
        hord.injective hbase hfixed hPA hQB hcoprime hGyz hAform hBform
          (ne_of_lt hyz) (ne_of_gt hxy) (ne_of_gt hxz)
    exact ⟨y, z, x, b, split, hPzero, hQzero⟩

end

end ProofProject
