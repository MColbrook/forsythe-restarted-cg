module

public import ProofProject.SixNodeQuadraticGcdNormalCrossingCharts
public import ProofProject.SixNodeQuadraticGcdTransverseProducts

@[expose] public section


namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option maxHeartbeats 6000000

/-! Reusable resolved split roots, the assumption-free quadratic-gcd constructor, and canonical endpoint labels for completion two-face clusters. -/

theorem exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    {G A B : Polynomial ℝ} {r₀ r₁ a b : ℝ}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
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
    exact sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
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
  obtain ⟨H₀, s₀, hH₀factor, hH₀pos, hs₀A, hs₀zero,
      hs₀strict, hs₀slope, hs₀sq⟩ :=
    exists_sixNode_quadraticCommonFactorRoot_positiveMorseCoordinate
      hfixed hC₀pos hPA hQB hGr₀
  obtain ⟨H₁, s₁, hH₁factor, hH₁pos, hs₁A, hs₁zero,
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

/-- The two concrete normal-crossing charts together with the raw amplitude
slots retained by their straightened coordinates. -/
structure SixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) where
  lowerChart : HorizontalNormalCrossingChartData (P := ℝ)
    (sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot)
    (sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot)
    (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦ p.2) 0
  upperChart : HorizontalNormalCrossingChartData (P := ℝ)
    (sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot)
    (sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot)
    (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦ p.2) 0
  lower_amplitude_slots :
    ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta in nhds 0,
      (lowerChart.chart x).1.1.1.1 = x.1.2 ∧
        (lowerChart.chart x).1.1.1.2 = x.2
  upper_amplitude_slots :
    ∀ᶠ x : SixNodeQuadraticGcdRawSource gamma beta in nhds 0,
      (upperChart.chart x).1.1.1.1 = x.1.2 ∧
        (upperChart.chart x).1.1.1.2 = x.2

/-- Explicit factor roots produce both concrete normal-crossing charts and
their two raw amplitude-slot identities. -/
theorem
    nonempty_sixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots_of_explicitRoots
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ} {r₀ r₁ a b : ℝ}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (hGform : G = (X - C r₀) * (X - C r₁))
    (hAform : A = X - C a) (hBform : B = X - C b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    Nonempty (SixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots
      lam base gamma beta pivot) := by
  obtain ⟨split, hPzero, hQzero⟩ :=
    exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
      hbaseGamma hbaseBeta hbaseRetained henergy hfixed hPA hQB hcoprime
        hGform hAform hBform hr₀r₁ hr₀a hr₁a
  obtain ⟨lowerChart, upperChart, hlowerSlots, hupperSlots⟩ :=
    split.nonempty_quadraticGcd_horizontalNormalCrossingCharts
      hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed
          hG hA hB hPA hQB hcoprime hPzero hQzero
  exact ⟨{
    lowerChart := lowerChart
    upperChart := upperChart
    lower_amplitude_slots := hlowerSlots
    upper_amplitude_slots := hupperSlots }⟩

/-- Explicit factor roots produce the full quadratic-gcd core. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_explicitQuadraticGcdRoots
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ} {r₀ r₁ a b : ℝ}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (hGform : G = (X - C r₀) * (X - C r₁))
    (hAform : A = X - C a) (hBform : B = X - C b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  obtain ⟨split, hPzero, hQzero⟩ :=
    exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
      hbaseGamma hbaseBeta hbaseRetained henergy hfixed hPA hQB hcoprime
        hGform hAform hBform hr₀r₁ hr₀a hr₁a
  exact
    split.nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_quadraticGcd_splitRootData
      hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hsum hdet henergy hdetNext henergyNext
          hfixed hG hA hB hPA hQB hcoprime hPzero hQzero

/-- Every proper quadratic-gcd factorization supplies the two concrete
normal-crossing charts with both raw amplitude slots exposed. -/
theorem
    nonempty_sixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots_of_quadraticGcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Nonempty (SixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots
      lam base gamma beta pivot) := by
  have hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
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
    exact
      nonempty_sixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots_of_explicitRoots
        hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hG hA
            hB hPA hQB hcoprime hGxy hAform hBform (ne_of_lt hxy)
              (ne_of_lt hxz) (ne_of_lt hyz)
  · have hAform : A = X - C y := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C y) := by rw [hGxz]; ring
    exact
      nonempty_sixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots_of_explicitRoots
        hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hG hA
            hB hPA hQB hcoprime hGxz hAform hBform (ne_of_lt hxz)
              (ne_of_lt hxy) (ne_of_gt hyz)
  · have hAform : A = X - C x := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C x) := by rw [hGyz]; ring
    exact
      nonempty_sixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots_of_explicitRoots
        hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hG hA
            hB hPA hQB hcoprime hGyz hAform hBform (ne_of_lt hyz)
              (ne_of_gt hxy) (ne_of_gt hxz)

/-- Every proper quadratic-gcd factorization supplies the paired core, with all split roots and Morse charts constructed internally. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_quadraticGcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  have hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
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
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_explicitQuadraticGcdRoots
        hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hG hA
            hB hPA hQB hcoprime hGxy hAform hBform (ne_of_lt hxy)
              (ne_of_lt hxz) (ne_of_lt hyz)
  · have hAform : A = X - C y := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C y) := by rw [hGxz]; ring
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_explicitQuadraticGcdRoots
        hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hG hA
            hB hPA hQB hcoprime hGxz hAform hBform (ne_of_lt hxz)
              (ne_of_lt hxy) (ne_of_gt hyz)
  · have hAform : A = X - C x := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C x) := by rw [hGyz]; ring
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_explicitQuadraticGcdRoots
        hord.injective hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hG hA
            hB hPA hQB hcoprime hGyz hAform hBform (ne_of_lt hyz)
              (ne_of_gt hxy) (ne_of_gt hxz)

/-! ## Canonical endpoint labels at a two-face completion cluster -/

structure SixNodeCompletionTwoFaceEndpointData
    (mu base : Fin 6 → ℝ) where
  gamma : Fin 6
  beta : Fin 6
  pivot : Fin 6
  gamma_lower : gamma = 1 ∨ gamma = 2
  beta_upper : beta = 3 ∨ beta = 4
  gamma_ne_beta : gamma ≠ beta
  gamma_ne_pivot : gamma ≠ pivot
  beta_ne_pivot : beta ≠ pivot
  order : mu gamma < mu beta
  base_gamma : base gamma = 0
  base_beta : base beta = 0
  base_retained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i

theorem SixNodeCompletionClusterFixedPairData.nonempty_twoFaceEndpointData
    {mu base : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H : ℝ}
    (hord : SixNodeStrictOrder mu)
    (d : SixNodeCompletionClusterFixedPairData mu base P Q H)
    (htwo : ∃ gamma beta : Fin 6,
      gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0) :
    Nonempty (SixNodeCompletionTwoFaceEndpointData mu base) := by
  obtain ⟨i, j, hij, hi, hj⟩ := htwo
  rcases (d.zero_iff i).1 hi with hiLower | hiUpper
  · rcases (d.zero_iff j).1 hj with hjLower | hjUpper
    · exact (hij (hord.injective (hiLower.trans hjLower.symm))).elim
    · have hgamma : i = 1 ∨ i = 2 := by
        rcases hord with ⟨h01, h12, h23, h34, h45⟩
        fin_cases i <;> simp_all <;> linarith [d.lowerRoot_mem.1,
          d.lowerRoot_mem.2]
      have hbeta : j = 3 ∨ j = 4 := by
        rcases hord with ⟨h01, h12, h23, h34, h45⟩
        fin_cases j <;> simp_all <;> linarith [d.upperRoot_mem.1,
          d.upperRoot_mem.2]
      have horder : mu i < mu j := by
        calc
          mu i = d.lowerRoot := hiLower
          _ ≤ mu 2 := d.lowerRoot_mem.2
          _ < mu 3 := hord.2.2.1
          _ ≤ d.upperRoot := d.upperRoot_mem.1
          _ = mu j := hjUpper.symm
      have hretained : ∀ k, k ≠ i → k ≠ j → 0 < base k := by
        intro k hkg hkb
        apply lt_of_le_of_ne (d.weight_nonneg k)
        intro hk
        have hkzero : base k = 0 := hk.symm
        rcases (d.zero_iff k).1 hkzero with hkLower | hkUpper
        · exact hkg (hord.injective (hkLower.trans hiLower.symm))
        · exact hkb (hord.injective (hkUpper.trans hjUpper.symm))
      refine ⟨{
        gamma := i
        beta := j
        pivot := 0
        gamma_lower := hgamma
        beta_upper := hbeta
        gamma_ne_beta := hij
        gamma_ne_pivot := ?_
        beta_ne_pivot := ?_
        order := horder
        base_gamma := hi
        base_beta := hj
        base_retained := hretained }⟩
      · rcases hgamma with rfl | rfl <;> decide
      · rcases hbeta with rfl | rfl <;> decide
  · rcases (d.zero_iff j).1 hj with hjLower | hjUpper
    · have hgamma : j = 1 ∨ j = 2 := by
        rcases hord with ⟨h01, h12, h23, h34, h45⟩
        fin_cases j <;> simp_all <;> linarith [d.lowerRoot_mem.1,
          d.lowerRoot_mem.2]
      have hbeta : i = 3 ∨ i = 4 := by
        rcases hord with ⟨h01, h12, h23, h34, h45⟩
        fin_cases i <;> simp_all <;> linarith [d.upperRoot_mem.1,
          d.upperRoot_mem.2]
      have horder : mu j < mu i := by
        calc
          mu j = d.lowerRoot := hjLower
          _ ≤ mu 2 := d.lowerRoot_mem.2
          _ < mu 3 := hord.2.2.1
          _ ≤ d.upperRoot := d.upperRoot_mem.1
          _ = mu i := hiUpper.symm
      have hretained : ∀ k, k ≠ j → k ≠ i → 0 < base k := by
        intro k hkg hkb
        apply lt_of_le_of_ne (d.weight_nonneg k)
        intro hk
        have hkzero : base k = 0 := hk.symm
        rcases (d.zero_iff k).1 hkzero with hkLower | hkUpper
        · exact hkg (hord.injective (hkLower.trans hjLower.symm))
        · exact hkb (hord.injective (hkUpper.trans hiUpper.symm))
      refine ⟨{
        gamma := j
        beta := i
        pivot := 0
        gamma_lower := hgamma
        beta_upper := hbeta
        gamma_ne_beta := hij.symm
        gamma_ne_pivot := ?_
        beta_ne_pivot := ?_
        order := horder
        base_gamma := hj
        base_beta := hi
        base_retained := hretained }⟩
      · rcases hgamma with rfl | rfl <;> decide
      · rcases hbeta with rfl | rfl <;> decide
    · exact (hij (hord.injective (hiUpper.trans hjUpper.symm))).elim

end

end ProofProject
