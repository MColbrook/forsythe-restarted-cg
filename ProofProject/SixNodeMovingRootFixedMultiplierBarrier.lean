module

public import ProofProject.SixNodeMovingSheetNormalForm

@[expose] public section


/-!
# Fixed-multiplier clean-sheet moving-root barriers

The clean positive fixed sheet needs the quantitative version of the local
moving-root barrier: for every fixed `m < 1`, the returned normal dominates
`m` times the incoming normal.  The proof keeps the positive transverse
quadratic term from the checked curvature calculation and spends only the
linear margin `1 - m` against the cubic Taylor remainder.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- Quantitative version of `ContDiffAt.exists_twoVariable_nonneg_barrier`.
The derivative in the primary direction is `a`; subtracting `m*x` leaves the
strictly positive linear margin `a-m`. -/
theorem ContDiffAt.exists_twoVariable_fixedMultiplier_barrier
    {f : (Fin 2 → ℝ) → ℝ} {a b c d m : ℝ}
    (hf : ContDiffAt ℝ 3 f 0)
    (hf0 : f 0 = 0)
    (hm : m < a) (hd : 0 < d)
    (hlinear : ∀ x y : ℝ,
      fderiv ℝ f 0 ![x, y] = a * x)
    (hquadratic : ∀ x y : ℝ,
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0 (fun _ ↦ ![x, y]) =
        b * x ^ 2 + c * x * y + d * y ^ 2) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      0 ≤ x → |x| < delta → |y| < delta → m * x ≤ f ![x, y] := by
  obtain ⟨C₀, r, hC₀, hr, hrem⟩ :=
    ProofProject.ContDiffAt.exists_cubic_remainder_bound hf
  let C := max C₀ (max |b| |c|)
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hbC : |b| ≤ C :=
    (le_max_left _ _).trans (le_max_right C₀ _)
  have hcC : |c| ≤ C :=
    (le_max_right _ _).trans (le_max_right C₀ _)
  have hmargin : 0 < a - m := sub_pos.mpr hm
  let delta :=
    min (1 / 2) (min (r / 2) (min ((a - m) / (12 * C)) (d / (8 * C))))
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hrhalf : 0 < r / 2 := div_pos hr (by norm_num)
  have haSmall : 0 < (a - m) / (12 * C) :=
    div_pos hmargin (mul_pos (by norm_num) hC)
  have hdSmall : 0 < d / (8 * C) :=
    div_pos hd (mul_pos (by norm_num) hC)
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact lt_min hhalf (lt_min hrhalf (lt_min haSmall hdSmall))
  refine ⟨delta, hdelta, ?_⟩
  intro x y hx0 hx hy
  have hxle : x ≤ delta := by
    rw [abs_of_nonneg hx0] at hx
    exact hx.le
  have hyle : |y| ≤ delta := hy.le
  have hdeltaOne : delta ≤ 1 := by
    exact (min_le_left _ _).trans (by norm_num)
  have hdeltar : delta < r := by
    have hle : delta ≤ r / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  let z : Fin 2 → ℝ := ![x, y]
  have hzNorm : ‖z‖ < r := by
    rw [pi_norm_lt_iff hr]
    intro i
    fin_cases i
    · simpa [z, Real.norm_eq_abs] using hx.trans hdeltar
    · simpa [z, Real.norm_eq_abs] using hy.trans hdeltar
  let remainder : ℝ :=
    f z - f 0 - fderiv ℝ f 0 z -
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0 (fun _ ↦ z)
  have hrem0 : |remainder| ≤ C₀ * ‖z‖ ^ 3 := by
    have h := hrem z
    have hzsub : z - (0 : Fin 2 → ℝ) = z := sub_zero z
    specialize h (by simpa [hzsub] using hzNorm)
    simpa [remainder, hzsub, Real.norm_eq_abs] using h
  have hzNormSum : ‖z‖ ≤ x + |y| := by
    rw [pi_norm_le_iff_of_nonneg (add_nonneg hx0 (abs_nonneg y))]
    intro i
    fin_cases i
    · simp [z, Real.norm_eq_abs, abs_of_nonneg hx0]
    · simp only [z, Matrix.cons_val_one, Matrix.head_cons,
        Real.norm_eq_abs]
      exact le_add_of_nonneg_left hx0
  have hpow : ‖z‖ ^ 3 ≤ (x + |y|) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg z) hzNormSum 3
  have hremBound : |remainder| ≤ C * (x + |y|) ^ 3 := by
    calc
      |remainder| ≤ C₀ * ‖z‖ ^ 3 := hrem0
      _ ≤ C * ‖z‖ ^ 3 :=
        mul_le_mul_of_nonneg_right hC₀C (pow_nonneg (norm_nonneg z) 3)
      _ ≤ C * (x + |y|) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow hC.le
  have hsmallX : 6 * C * delta ≤ a - m := by
    have hle : delta ≤ (a - m) / (12 * C) :=
      (min_le_right _ _).trans <|
        (min_le_right _ _).trans (min_le_left _ _)
    have hCne : C ≠ 0 := hC.ne'
    calc
      6 * C * delta ≤ 6 * C * ((a - m) / (12 * C)) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) hC.le)
      _ = (a - m) / 2 := by field_simp [hCne] <;> ring
      _ ≤ a - m := by linarith
  have hsmallY : 4 * C * delta ≤ d := by
    have hle : delta ≤ d / (8 * C) :=
      (min_le_right _ _).trans <|
        (min_le_right _ _).trans (min_le_right _ _)
    have hCne : C ≠ 0 := hC.ne'
    calc
      4 * C * delta ≤ 4 * C * (d / (8 * C)) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) hC.le)
      _ = d / 2 := by field_simp [hCne] <;> ring
      _ ≤ d := by linarith
  have hnonneg : 0 ≤ f ![x, y] - m * x := by
    apply twoVariable_cubicTaylor_barrier
        hx0 hxle hyle hdeltaOne hC.le
        (le_rfl : a - m ≤ a - m) (le_rfl : d ≤ d) hbC hcC
        hremBound hsmallX hsmallY
    dsimp [remainder, z]
    have hquadxy :
        (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 f 0 (fun _ ↦ ![x, y]) =
          b * x ^ 2 + c * x * y + d * y ^ 2 := by
      simpa [smul_eq_mul] using hquadratic x y
    rw [hf0, hlinear, hquadxy]
    ring
  linarith

/-- Quantitative clean-sheet lower moving-root barrier. -/
theorem exists_sixNodeActualMovingLowerRootNormalReturn_fixedMultiplier_barrier
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![0, 1] : Fin 2 → ℝ))) 0 0)
    (hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      P Q D C rho sigma)
    (hGamma : 0 < sixNodeFirstRootCurvature P Q D C rho sigma)
    {m : ℝ} (hm : m < 1) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      0 ≤ x → |x| < delta → |y| < delta →
        m * x ≤ sixNodeActualMovingLowerRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma ![x, y] := by
  let f := sixNodeActualMovingLowerRootNormalReturn
    hlam hw hsum hfixed hcoprime rho sigma
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let H := fderiv ℝ (fderiv ℝ f) 0
  let b := (2 : ℝ)⁻¹ • H e0 e0
  let c := (2 : ℝ)⁻¹ • H e0 e1 +
    (2 : ℝ)⁻¹ • H e1 e0
  let B := sixNodeActualRootCurvatureB
    hlam hw hsum hfixed hcoprime
  let U1 := sixNodeAffineFromRootValues rho sigma ![0, 1]
  let d := (B U1 U1).eval rho
  apply ContDiffAt.exists_twoVariable_fixedMultiplier_barrier
    (f := f) (a := (1 : ℝ)) (b := b) (c := c) (d := d)
  · exact (contDiffAt_sixNodeActualMovingLowerRootNormalReturn
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num)
  · exact sixNodeActualMovingLowerRootNormalReturn_zero
      hlam hw hsum hfixed hcoprime rho sigma
  · exact hm
  · dsimp [d, B, U1]
    rw [sixNodeActualRootCurvatureB_secondBasis_eval_rho
      hlam hw hsum hfixed hcoprime hrs.ne hcurv]
    exact mul_pos
      (sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hrs.ne.symm))) hGamma
  · intro x y
    rw [sixNodeActualMovingLowerRootNormalReturn_fderiv_eq_projection
      hlam hw hsum hfixed hcoprime hK hrs hfirst]
    simp [f]
  · intro x y
    have hexp := half_iteratedFDeriv_two_fin2_diagonal_expansion f x y
    have hdactual : (2 : ℝ)⁻¹ • H e1 e1 = d := by
      rw [show (2 : ℝ)⁻¹ • H e1 e1 =
          (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0
            (fun _ ↦ e1) by
        simp [H, iteratedFDeriv_two_apply]]
      simpa [f, e1, d, B, U1] using
        (sixNodeActualMovingLowerRootNormalReturn_pureTransverse_halfSecond_eq_curvature
          hlam hw hsum hfixed hcoprime hK hrs hroot)
    rw [hdactual] at hexp
    simpa [H, e0, e1, b, c] using hexp

/-- Quantitative clean-sheet upper moving-root barrier, in the original
`(lower, upper)` coordinate order. -/
theorem exists_sixNodeActualMovingUpperRootNormalReturn_fixedMultiplier_barrier
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {P Q D : Polynomial ℝ} {C rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hfirst : fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0)
    (hroot : HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma
          (s • (![1, 0] : Fin 2 → ℝ))) 0 0)
    (hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      P Q D C rho sigma)
    (hGamma : 0 < sixNodeSecondRootCurvature P Q D C rho sigma)
    {m : ℝ} (hm : m < 1) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      0 ≤ x → |x| < delta → |y| < delta →
        m * x ≤ sixNodeActualMovingUpperRootNormalReturn
          hlam hw hsum hfixed hcoprime rho sigma ![y, x] := by
  let f := sixNodeActualMovingUpperRootNormalReturnSwapped
    hlam hw hsum hfixed hcoprime rho sigma
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let H := fderiv ℝ (fderiv ℝ f) 0
  let b := (2 : ℝ)⁻¹ • H e0 e0
  let c := (2 : ℝ)⁻¹ • H e0 e1 +
    (2 : ℝ)⁻¹ • H e1 e0
  let B := sixNodeActualRootCurvatureB
    hlam hw hsum hfixed hcoprime
  let U0 := sixNodeAffineFromRootValues rho sigma ![1, 0]
  let d := (B U0 U0).eval sigma
  have hbarrier := ContDiffAt.exists_twoVariable_fixedMultiplier_barrier
    (f := f) (a := (1 : ℝ)) (b := b) (c := c) (d := d) (m := m)
    ((contDiffAt_sixNodeActualMovingUpperRootNormalReturnSwapped
      hlam hw hsum hfixed hcoprime hK hrs).of_le (by norm_num))
    (sixNodeActualMovingUpperRootNormalReturnSwapped_zero
      hlam hw hsum hfixed hcoprime rho sigma)
    hm
    (by
      dsimp [d, B, U0]
      rw [sixNodeActualRootCurvatureB_firstBasis_eval_sigma
        hlam hw hsum hfixed hcoprime hrs.ne hcurv]
      exact mul_pos
        (sq_pos_iff.mpr (inv_ne_zero (sub_ne_zero.mpr hrs.ne))) hGamma)
    (by
      intro x y
      rw [sixNodeActualMovingUpperRootNormalReturnSwapped_fderiv_eq_projection
        hlam hw hsum hfixed hcoprime hK hrs hfirst]
      simp)
    (by
      intro x y
      have hexp := half_iteratedFDeriv_two_fin2_diagonal_expansion f x y
      have hdactual : (2 : ℝ)⁻¹ • H e1 e1 = d := by
        rw [show (2 : ℝ)⁻¹ • H e1 e1 =
            (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 f 0
              (fun _ ↦ e1) by
          simp [H, iteratedFDeriv_two_apply]]
        simpa [f, e1, d, B, U0] using
          (sixNodeActualMovingUpperRootNormalReturnSwapped_pureTransverse_halfSecond_eq_curvature
            hlam hw hsum hfixed hcoprime hK hrs hroot)
      rw [hdactual] at hexp
      simpa [H, e0, e1, b, c] using hexp)
  simpa [f, sixNodeActualMovingUpperRootNormalReturnSwapped_apply] using hbarrier

/-- Simultaneous quantitative clean-sheet forward expansion, with all root
jets and curvature signs discharged by the canonical geometry. -/
theorem exists_sixNodeActualMovingRootNormalReturn_joint_fixedMultiplier_barrier
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    {m : ℝ} (hm : m < 1) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x y : ℝ,
      |x| < delta → |y| < delta →
        (0 ≤ x → m * x ≤ sixNodeActualMovingLowerRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma ![x, y]) ∧
        (0 ≤ y → m * y ≤ sixNodeActualMovingUpperRootNormalReturn
          hord.injective hw hsum hfixed hcoprime rho sigma ![x, y]) := by
  have hrs : rho < sigma :=
    lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1)
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hw hfixed
  have hC : 0 < C :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  obtain ⟨hPrho, hQrho, hPsigma, hQsigma⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord hC hfixed hPsign hQsign hrho hsigma
  have hDrho : D.eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hrho).ne'
  have hDsigma : D.eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hsigma).ne'
  have hcurv : HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB
        hord.injective hw hsum hfixed hcoprime)
      P Q D C rho sigma :=
    hasSixNodeActualRootCurvatureEvaluations_actual
      hord.injective hw hsum hfixed hcoprime hK
        hPrho.ne' hQrho.ne' hPsigma.ne hQsigma.ne hDrho hDsigma
  obtain ⟨hGammaLower, hGammaUpper⟩ :=
    sixNodeCanonicalFixedSheet_rootCurvatures_pos
      hord hw hfixed hrho hsigma
  have hfirst := sixNodeActualFactorNormalIncrement_fderiv_eq_zero
    hord.injective hw hsum hfixed hcoprime
  obtain ⟨deltaLower, hdeltaLower, hlower⟩ :=
    exists_sixNodeActualMovingLowerRootNormalReturn_fixedMultiplier_barrier
      hord.injective hw hsum hfixed hcoprime hK hrs hfirst
        (hasDerivAt_sixNodeActualReturnedLowerRoot_pureUpper
          hord.injective hw hsum hfixed hcoprime hK hrs)
        hcurv hGammaLower hm
  obtain ⟨deltaUpper, hdeltaUpper, hupper⟩ :=
    exists_sixNodeActualMovingUpperRootNormalReturn_fixedMultiplier_barrier
      hord.injective hw hsum hfixed hcoprime hK hrs hfirst
        (hasDerivAt_sixNodeActualReturnedUpperRoot_pureLower
          hord.injective hw hsum hfixed hcoprime hK hrs)
        hcurv hGammaUpper hm
  refine ⟨min deltaLower deltaUpper, lt_min hdeltaLower hdeltaUpper, ?_⟩
  intro x y hx hy
  have hxLower : |x| < deltaLower := hx.trans_le (min_le_left _ _)
  have hyLower : |y| < deltaLower := hy.trans_le (min_le_left _ _)
  have hxUpper : |x| < deltaUpper := hx.trans_le (min_le_right _ _)
  have hyUpper : |y| < deltaUpper := hy.trans_le (min_le_right _ _)
  exact ⟨fun hx0 ↦ hlower x y hx0 hxLower hyLower,
    fun hy0 ↦ hupper y x hy0 hyUpper hxUpper⟩

/-- Transfer the quantitative clean-sheet estimate to an actual nearby
weight represented in a recentered factor chart. This is the fixed-`m`
analogue of the nonnegative recentering theorem. -/
theorem
    exists_sixNodeActualWeightMovingRootNormalReturn_joint_fixedMultiplier_barrier_of_recenter_source
    {lam baseWeight v : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight)))
    (hvSum : ∑ i : Fin 6, v i = 1)
    (x : SixNodeFactorCoordinateSpace)
    (hvCoordinates : sixNodeExplicitFactorCoordinates lam v = x)
    (hbaseCoordinates :
      sixNodeExplicitFactorCoordinates lam baseWeight =
        sixNodeFactorCoordinateFixedBase x)
    {rho sigma : ℝ}
    (hK : sixNodeFactorCoordinateQuadratic x =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hoverlap : sixNodeProbabilityTangentBetween
        v baseWeight hvSum hbaseSum ∈
      (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
        hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime).source)
    {m : ℝ} (hm : m < 1) :
    let U := sixNodeFactorCoordinateNormal x
    ∃ delta : ℝ, 0 < delta ∧
      (|U.eval rho| < delta → |U.eval sigma| < delta →
        (0 ≤ U.eval rho →
            m * U.eval rho ≤
              sixNodeActualWeightMovingLowerRootNormalReturn lam v) ∧
          (0 ≤ U.eval sigma →
            m * U.eval sigma ≤
              sixNodeActualWeightMovingUpperRootNormalReturn lam v)) := by
  dsimp only
  let U := sixNodeFactorCoordinateNormal x
  let z : Fin 2 → ℝ := ![U.eval rho, U.eval sigma]
  have hrs : rho < sigma :=
    lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1)
  have hrecenter :=
    sixNodeActualCoordinateWeight_rootValue_recenter_eq_of_source
      hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
        hvSum x hvCoordinates hbaseCoordinates hrs hK hoverlap
  have hbaseK : sixNodeExplicitRecoveredQuadratic lam baseWeight =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma) :=
    hrecenter.1
  have hreconstruct : sixNodeActualCoordinateWeight
      hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
        (sixNodeRootValueNormalFibre
          lam baseWeight rho sigma z) = v := by
    simpa [U, z] using hrecenter.2
  obtain ⟨delta, hdelta, hbarrier⟩ :=
    exists_sixNodeActualMovingRootNormalReturn_joint_fixedMultiplier_barrier
      hord hbasePos hbaseSum hbaseFixed hbaseCoprime
        hbaseK hrho hsigma hm
  have hlower := sixNodeActualMovingLowerRootNormalReturn_eq_weight
    hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
      rho sigma z hreconstruct
  have hupper := sixNodeActualMovingUpperRootNormalReturn_eq_weight
    hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
      rho sigma z hreconstruct
  refine ⟨delta, hdelta, ?_⟩
  intro hrhoSmall hsigmaSmall
  have hbar := hbarrier (U.eval rho) (U.eval sigma)
    hrhoSmall hsigmaSmall
  constructor
  · intro hrhoNonneg
    rw [← hlower]
    simpa [z] using hbar.1 hrhoNonneg
  · intro hsigmaNonneg
    rw [← hupper]
    simpa [z] using hbar.2 hsigmaNonneg

end

end ProofProject
