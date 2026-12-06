module

public import ProofProject.SixNodePositiveLinearGcdCurvatureTransport
public import ProofProject.SixNodeLinearGcdTransverseProducts
public import ProofProject.SixNodePositiveTangentFixedForwardSampling

@[expose] public section


/-!
# Fixed-forward sampling at a positive linear-gcd collision

For a positive fixed-sheet point whose two canonical cubics have one common
linear factor and coprime quadratic quotients, the algebraic split allocation
constructs a punctured coprime continuation.  Curvature transport makes the
two collision pair-square residuals positive, so the regular-square fixed
multiplier germs can be sampled along every convergent pseudo-orbit
subsequence.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-! ## Constructing the split witness -/

/-- Explicit roots of a positive proper linear-gcd factorization determine a
split allocation whose zero fiber is the prescribed pair of canonical
cubics. -/
theorem
    exists_sixNodeLinearGcdSplitRootData_of_explicitLinearGcdRoots
    {lam base : Fin 6 → ℝ}
    {G A B : Polynomial ℝ} {r a₀ a₁ b₀ b₁ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hGform : G = X - C r)
    (hAform : A = (X - C a₀) * (X - C a₁))
    (hBform : B = (X - C b₀) * (X - C b₁))
    (hra₀ : r ≠ a₀) (hra₁ : r ≠ a₁)
    (hrb₀ : r ≠ b₀) (hrb₁ : r ≠ b₁)
    (ha₀a₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀)
    (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀)
    (ha₁b₁ : a₁ ≠ b₁) (hb₀b₁ : b₀ ≠ b₁) :
    ∃ split : SixNodeLinearGcdSplitRootData
        (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
          r a₀ a₁ b₀ b₁,
      sixNodeLinearGcdLeft (split.root 0) =
          sixNodeCanonicalCubic lam base ∧
        sixNodeLinearGcdRight (split.root 0) =
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  let D := sixNodeNodalPolynomial lam
  let C₀ := threeStepWeightEnergy lam base
  have hC₀pos : 0 < C₀ := by
    simpa only [C₀] using henergy
  have hbaseFactor : D + C C₀ =
      (X - C r) ^ 2 * ((X - C a₀) * (X - C a₁)) *
        ((X - C b₀) * (X - C b₁)) := by
    calc
      D + C C₀ = sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
        simpa only [D, C₀] using hfixed.symm
      _ = (X - C r) ^ 2 * ((X - C a₀) * (X - C a₁)) *
          ((X - C b₀) * (X - C b₁)) := by
        rw [hPA, hQB, hGform, hAform, hBform]
        ring
  have hrootEval (x : ℝ)
      (hx : x = r ∨ x = a₀ ∨ x = a₁ ∨ x = b₀ ∨ x = b₁) :
      D.eval x = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hbaseFactor
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
        sub_self, zero_mul, mul_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] at he <;> linarith
  have hDr : D.eval r = -C₀ := hrootEval r (Or.inl rfl)
  have hDa₀ : D.eval a₀ = -C₀ := hrootEval a₀ (Or.inr (Or.inl rfl))
  have hDa₁ : D.eval a₁ = -C₀ :=
    hrootEval a₁ (Or.inr (Or.inr (Or.inl rfl)))
  have hDb₀ : D.eval b₀ = -C₀ :=
    hrootEval b₀ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hDb₁ : D.eval b₁ = -C₀ :=
    hrootEval b₁ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hGr : G.eval r = 0 := by rw [hGform]; simp
  obtain ⟨H, s, hHfactor, hHpos, hsA, hszero,
      hsstrict, hsslope, hssq⟩ :=
    exists_sixNode_quadraticCommonFactorRoot_positiveMorseCoordinate
      hfixed hC₀pos hPA hQB hGr
  have hsderiv : deriv s r ≠ 0 := by
    rw [hsstrict.hasDerivAt.deriv]
    exact hsslope
  have hDdera₀ : D.derivative.eval a₀ ≠ 0 := by
    have hDpoly : D = (X - C a₀) *
        (((X - C r) ^ 2 * (X - C a₁)) *
          ((X - C b₀) * (X - C b₁))) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C a₀) *
            (((X - C r) ^ 2 * (X - C a₁)) *
              ((X - C b₀) * (X - C b₁))) - C C₀ := by
          rw [hbaseFactor]
          ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hra₀.symm))
        (sub_ne_zero.mpr ha₀a₁))
      (mul_ne_zero (sub_ne_zero.mpr ha₀b₀)
        (sub_ne_zero.mpr ha₀b₁))
  have hDdera₁ : D.derivative.eval a₁ ≠ 0 := by
    have hDpoly : D = (X - C a₁) *
        (((X - C r) ^ 2 * (X - C a₀)) *
          ((X - C b₀) * (X - C b₁))) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C a₁) *
            (((X - C r) ^ 2 * (X - C a₀)) *
              ((X - C b₀) * (X - C b₁))) - C C₀ := by
          rw [hbaseFactor]
          ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hra₁.symm))
        (sub_ne_zero.mpr ha₀a₁.symm))
      (mul_ne_zero (sub_ne_zero.mpr ha₁b₀)
        (sub_ne_zero.mpr ha₁b₁))
  have hDderb₀ : D.derivative.eval b₀ ≠ 0 := by
    have hDpoly : D = (X - C b₀) *
        (((X - C r) ^ 2 * ((X - C a₀) * (X - C a₁))) *
          (X - C b₁)) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C b₀) *
            (((X - C r) ^ 2 * ((X - C a₀) * (X - C a₁))) *
              (X - C b₁)) - C C₀ := by
          rw [hbaseFactor]
          ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hrb₀.symm))
        (mul_ne_zero (sub_ne_zero.mpr ha₀b₀.symm)
          (sub_ne_zero.mpr ha₁b₀.symm)))
      (sub_ne_zero.mpr hb₀b₁)
  have hDderb₁ : D.derivative.eval b₁ ≠ 0 := by
    have hDpoly : D = (X - C b₁) *
        (((X - C r) ^ 2 * ((X - C a₀) * (X - C a₁))) *
          (X - C b₀)) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C b₁) *
            (((X - C r) ^ 2 * ((X - C a₀) * (X - C a₁))) *
              (X - C b₀)) - C C₀ := by
          rw [hbaseFactor]
          ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hrb₁.symm))
        (mul_ne_zero (sub_ne_zero.mpr ha₀b₁.symm)
          (sub_ne_zero.mpr ha₁b₁.symm)))
      (sub_ne_zero.mpr hb₀b₁.symm)
  obtain ⟨split⟩ := exists_sixNodeLinearGcdSplitRootData
    (sixNodeNodalPolynomial_isMonicOfDegree lam) hbaseFactor hDr
      hDa₀ hDa₁ hDb₀ hDb₁ hra₀ hra₁ hrb₀ hrb₁ ha₀a₁
        ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀b₁ hsA hszero hsderiv
          hssq hDdera₀ hDdera₁ hDderb₀ hDderb₁
  refine ⟨split, ?_, ?_⟩
  · rw [split.left_zero]
    calc
      (X - C r) * (X - C a₀) * (X - C a₁) = G * A := by
        rw [hGform, hAform]
        ring
      _ = sixNodeCanonicalCubic lam base := hPA.symm
  · rw [split.right_zero]
    calc
      (X - C r) * (X - C b₀) * (X - C b₁) = G * B := by
        rw [hGform, hBform]
        ring
      _ = sixNodeCanonicalCubic lam
          (threeStepWeightMap lam base) := hQB.symm

/-- Positive-support wrapper for the general explicit-root construction. -/
theorem
    exists_sixNodeLinearGcdSplitRootData_of_explicitPositiveLinearGcdRoots
    {lam base : Fin 6 → ℝ}
    {G A B : Polynomial ℝ} {r a₀ a₁ b₀ b₁ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hGform : G = X - C r)
    (hAform : A = (X - C a₀) * (X - C a₁))
    (hBform : B = (X - C b₀) * (X - C b₁))
    (hra₀ : r ≠ a₀) (hra₁ : r ≠ a₁)
    (hrb₀ : r ≠ b₀) (hrb₁ : r ≠ b₁)
    (ha₀a₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀)
    (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀)
    (ha₁b₁ : a₁ ≠ b₁) (hb₀b₁ : b₀ ≠ b₁) :
    ∃ split : SixNodeLinearGcdSplitRootData
        (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
          r a₀ a₁ b₀ b₁,
      sixNodeLinearGcdLeft (split.root 0) =
          sixNodeCanonicalCubic lam base ∧
        sixNodeLinearGcdRight (split.root 0) =
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  exact exists_sixNodeLinearGcdSplitRootData_of_explicitLinearGcdRoots
    hord (sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hbase)
      hfixed hPA hQB hGform hAform hBform hra₀ hra₁ hrb₀ hrb₁
        ha₀a₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀b₁

/-- A positive fixed-sheet factorization with a monic common linear factor
and coprime monic quadratic quotients has an analytic split allocation whose
zero fiber is the original factor pair. -/
theorem exists_sixNodeLinearGcdSplitRootData_of_fixedSheetLinearGcd
    {lam base : Fin 6 → ℝ} {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    ∃ r a₀ a₁ b₀ b₁ : ℝ,
      ∃ split : SixNodeLinearGcdSplitRootData
          (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
            r a₀ a₁ b₀ b₁,
        sixNodeLinearGcdLeft (split.root 0) =
            sixNodeCanonicalCubic lam base ∧
          sixNodeLinearGcdRight (split.root 0) =
            sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  obtain ⟨r, a₀, a₁, hGform, hAform, hra₀, hra₁, ha₀a₁⟩ :=
    exists_linearFactor_root_and_quadraticRoots_of_fixedSheetCubic
      hord (sixNodeCanonicalCubic_isMonicOfDegree lam base)
        hPsign hG hA hPA
  obtain ⟨r', b₀, b₁, hGform', hBform, hr'b₀, hr'b₁, hb₀b₁⟩ :=
    exists_linearFactor_root_and_quadraticRoots_of_fixedSheetCubic
      hord (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam base)) hQsign hG hB hQB
  have hGr : G.eval r = 0 := by rw [hGform]; simp
  have hrr' : r = r' := by
    rw [hGform'] at hGr
    exact sub_eq_zero.mp (by simpa using hGr)
  subst r'
  have hAroot₀ : A.eval a₀ = 0 := by rw [hAform]; simp
  have hAroot₁ : A.eval a₁ = 0 := by rw [hAform]; simp
  have hBroot₀ : B.eval b₀ = 0 := by rw [hBform]; simp
  have hBroot₁ : B.eval b₁ = 0 := by rw [hBform]; simp
  have hcross {x y : ℝ} (hx : A.eval x = 0) (hy : B.eval y = 0) :
      x ≠ y := by
    intro hxy
    subst y
    rcases hcoprime with ⟨U, V, hbezout⟩
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hbezout
    simp only [eval_add, eval_mul, hx, hy, mul_zero, add_zero,
      eval_one] at he
    norm_num at he
  have ha₀b₀ : a₀ ≠ b₀ := hcross hAroot₀ hBroot₀
  have ha₀b₁ : a₀ ≠ b₁ := hcross hAroot₀ hBroot₁
  have ha₁b₀ : a₁ ≠ b₀ := hcross hAroot₁ hBroot₀
  have ha₁b₁ : a₁ ≠ b₁ := hcross hAroot₁ hBroot₁
  obtain ⟨split, hPzero, hQzero⟩ :=
    exists_sixNodeLinearGcdSplitRootData_of_explicitLinearGcdRoots
      hord henergy hfixed hPA hQB hGform hAform hBform hra₀ hra₁
        hr'b₀ hr'b₁ ha₀a₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀b₁
  exact ⟨r, a₀, a₁, b₀, b₁, split, hPzero, hQzero⟩

/-- Positive fixed-sheet specialization of the sign split theorem. -/
theorem exists_sixNodeLinearGcdSplitRootData_of_positiveLinearGcd
    {lam base : Fin 6 → ℝ} {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    ∃ r a₀ a₁ b₀ b₁ : ℝ,
      ∃ split : SixNodeLinearGcdSplitRootData
          (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
            r a₀ a₁ b₀ b₁,
        sixNodeLinearGcdLeft (split.root 0) =
            sixNodeCanonicalCubic lam base ∧
          sixNodeLinearGcdRight (split.root 0) =
            sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hbase hfixed
  exact exists_sixNodeLinearGcdSplitRootData_of_fixedSheetLinearGcd
    hord (sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hbase)
      hPsign hQsign hfixed hG hA hB hPA hQB hcoprime

/-! ## Curvature transport and fixed-forward sampling -/

namespace SixNodeClusterSubsequenceFixedForwardData

/-- At a positive proper linear-gcd collision, every multiplier below one is
eventually forward for both moving-root normals along every convergent
pseudo-orbit subsequence. -/
theorem nonempty_of_positiveLinearGcd
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rhoSeq sigmaSeq rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rhoSeq sigmaSeq rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    {G A B : Polynomial ℝ}
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  obtain ⟨r, a₀, a₁, b₀, b₁, split, hPzero, hQzero⟩ :=
    exists_sixNodeLinearGcdSplitRootData_of_positiveLinearGcd
      hord hbase hfixed hG hA hB hPA hQB hcoprime
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  obtain ⟨d⟩ :=
    nonempty_sixNodePositiveTangentReturnedNormalPairSquareData_of_linearGcd
      hord.injective hbase hsum hfixed hK hrs hG hA hB hPA hQB hcoprime
  obtain ⟨hlowerResidual, hupperResidual⟩ :=
    split.pairSquare_residuals_pos_of_positiveFixedFactorAllocation
      d hord hbase hsum hfixed hK hrho hsigma hPzero hQzero
  obtain ⟨hlower, hupper⟩ :=
    d.eventually_fixedMultiplier hord.injective hbase hfixed hK hrs
      hlowerResidual hupperResidual hm
  exact nonempty_of_positiveTangentFixedForwardGerms
    hord data hwSum hsum hlower hupper

end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
