module

public import ProofProject.SixNodeOneFaceQuadraticGcdPrimaryStraightenedCharts
public import ProofProject.SixNodePositiveQuadraticGcdDiagonalCrossing

@[expose] public section


/-!
# One-face quadratic-gcd diagonal crossing

On the diagonal of the signed chart the missing amplitude is zero.  The
recovered quadratic therefore retains the deleted spectral node, while its
free linear coefficient is fixed.  Hence it is exactly the base recovered
quadratic, and the same divided-difference calculation as in the positive
chart gives the nonzero quadratic crossing of the opposite normal.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 8000000

private theorem explicitRecovered_eval_oneFace_deleted_eq_zero
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam) (hwAlpha : w alpha = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    (sixNodeExplicitRecoveredQuadratic lam w).eval (lam alpha) = 0 := by
  have hi := sixNode_explicit_recovery_identity_of_regular
    hlam hdet henergy alpha
  rw [hwAlpha, zero_mul] at hi
  have hc : threeStepWeightEnergy lam w *
      sixNodeNodalWeight lam alpha ≠ 0 :=
    mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam alpha)
  exact (mul_eq_zero.mp
    (by simpa [mul_assoc] using hi.symm)).resolve_left hc

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- Reading a signed crossed state with zero free quadratic coefficient and
zero amplitude gives the crossed incoming cubic and the base
recovered quadratic. -/
theorem actual_PK_eq_crossed_of_oneFace_state
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot)
    (hdetBase : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergyBase : threeStepWeightEnergy lam base ≠ 0)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    {x : SixNodeOneFaceWeightChartSpace alpha}
    {q : HorizontalNormalCrossingCoord ℝ}
    (hstate : sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot x =
      d.oneFaceCrossedKStateMap
        (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q))
    (hqKx : q.1.1.1 = ((0 : ℝ), (0 : ℝ)))
    (hKactual : (sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot x)).IsMonicOfDegree 2)
    (hKbase : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (hdetActual :
      (finiteMomentGram 3 lam
        (sixNodeOneFaceWeight base alpha pivot x)).det ≠ 0)
    (henergyActual : threeStepWeightEnergy lam
        (sixNodeOneFaceWeight base alpha pivot x) ≠ 0) :
    sixNodeCanonicalCubic lam
          (sixNodeOneFaceWeight base alpha pivot x) =
        d.crossedIncomingCubic
          (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q).1.1 ∧
      sixNodeExplicitRecoveredQuadratic lam
          (sixNodeOneFaceWeight base alpha pivot x) =
        sixNodeExplicitRecoveredQuadratic lam base := by
  let s := sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q
  have hsk : s.1.2 = 0 := by
    dsimp only [s, sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv_symm_apply]
    exact congrArg Prod.fst hqKx
  have hsx : s.2 = 0 := by
    dsimp only [s, sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv_symm_apply]
    exact congrArg Prod.snd hqKx
  have hxamp : x.2 = 0 := by
    have hx := congrArg Prod.snd hstate
    dsimp only [sixNodeOneFacePKSignedCoordinateMap,
      oneFaceCrossedKStateMap] at hx
    rw [hsx] at hx
    exact hx
  have hwAlpha : sixNodeOneFaceWeight base alpha pivot x alpha = 0 := by
    rw [sixNodeOneFaceWeight_alpha hbaseAlpha hap, hxamp, zero_pow]
    norm_num
  have hKactualRoot : (sixNodeExplicitRecoveredQuadratic lam
      (sixNodeOneFaceWeight base alpha pivot x)).eval (lam alpha) = 0 :=
    explicitRecovered_eval_oneFace_deleted_eq_zero
      hlam hwAlpha hdetActual henergyActual
  have hKbaseRoot : (sixNodeExplicitRecoveredQuadratic lam base).eval
      (lam alpha) = 0 :=
    explicitRecovered_eval_oneFace_deleted_eq_zero
      hlam hbaseAlpha hdetBase henergyBase
  constructor
  · apply monicCubic_eq_of_centered_lower_coefficients
      (P₀ := sixNodeCanonicalCubic lam base)
      (Q₀ := d.crossedIncomingCubic 0)
      (sixNodeCanonicalCubic_isMonicOfDegree lam _)
      (d.crossedIncomingCubic_isMonicOfDegree s.1.1)
    · simpa [s] using hPzero.symm
    · intro j
      have hj := congrFun (congrArg (fun y ↦ y.1.1) hstate) j
      dsimp only [sixNodeOneFacePKSignedCoordinateMap,
        oneFaceCrossedKStateMap] at hj
      simpa only [s, crossedIncomingCoefficients] using hj
  · apply monicQuadratic_eq_of_lower_coefficients hKactual hKbase
    intro j
    fin_cases j
    · have hactualEval := monicQuadratic_eval_eq_coefficients
        hKactual (lam alpha)
      have hbaseEval := monicQuadratic_eval_eq_coefficients
        hKbase (lam alpha)
      rw [hKactualRoot] at hactualEval
      rw [hKbaseRoot] at hbaseEval
      have hcoeffOne := congrArg (fun y ↦ y.1.2) hstate
      dsimp only [sixNodeOneFacePKSignedCoordinateMap,
        oneFaceCrossedKStateMap] at hcoeffOne
      rw [hsk] at hcoeffOne
      norm_num at hactualEval hbaseEval hcoeffOne ⊢
      have hc1 :
          (sixNodeExplicitRecoveredQuadratic lam
              (sixNodeOneFaceWeight base alpha pivot x)).coeff 1 =
            (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 :=
        sub_eq_zero.mp hcoeffOne
      rw [hc1] at hactualEval
      linarith
    · have hcoeffOne := congrArg (fun y ↦ y.1.2) hstate
      dsimp only [sixNodeOneFacePKSignedCoordinateMap,
        oneFaceCrossedKStateMap] at hcoeffOne
      rw [hsk] at hcoeffOne
      norm_num at hcoeffOne ⊢
      linarith

/-- Boundary-regular version of the divided-difference nonvanishing
argument. -/
theorem oneFaceNormalCrossingDividedDifference_ne
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    {theta : ℝ}
    (htheta : 0 ≤ (sixNodeNodalPolynomial lam).eval theta) :
    (sixNodeDividedDifference (sixNodeNodalPolynomial lam) theta).eval
        (d.root 0 0) -
      (sixNodeDividedDifference (sixNodeNodalPolynomial lam) theta).eval
        (d.root 0 2) ≠ 0 := by
  intro heq
  let J := sixNodeDividedDifference (sixNodeNodalPolynomial lam) theta
  have h₀ := sixNodeDividedDifference_eval
    (sixNodeNodalPolynomial lam) theta (d.root 0 0)
  have h₁ := sixNodeDividedDifference_eval
    (sixNodeNodalPolynomial lam) theta (d.root 0 2)
  change (d.root 0 0 - theta) * J.eval (d.root 0 0) +
      (sixNodeNodalPolynomial lam).eval theta =
        (sixNodeNodalPolynomial lam).eval (d.root 0 0) at h₀
  change (d.root 0 2 - theta) * J.eval (d.root 0 2) +
      (sixNodeNodalPolynomial lam).eval theta =
        (sixNodeNodalPolynomial lam).eval (d.root 0 2) at h₁
  have hlevel₀ := d.root_zero_level 0
  have hlevel₁ := d.root_zero_level 2
  change J.eval (d.root 0 0) - J.eval (d.root 0 2) = 0 at heq
  have hJeq : J.eval (d.root 0 0) = J.eval (d.root 0 2) :=
    sub_eq_zero.mp heq
  have hrootNe : d.root 0 0 ≠ d.root 0 2 := by
    simpa [d.root_zero] using hr₀r₁
  have hJzero : J.eval (d.root 0 0) = 0 := by
    rw [hJeq] at h₀
    rw [hlevel₀] at h₀
    rw [hlevel₁] at h₁
    have hprod : (d.root 0 0 - d.root 0 2) *
        J.eval (d.root 0 2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hroot | hJ
    · exact (hrootNe (sub_eq_zero.mp hroot)).elim
    · exact hJeq.trans hJ
  rw [hJzero, hlevel₀] at h₀
  linarith

theorem oneFaceLowerNormalCrossingScale_ne_zero
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hord : SixNodeStrictOrder lam) {rho sigma : ℝ}
    (hrs : rho ≠ sigma) (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    d.positiveLowerNormalCrossingScale
      (sixNodeNodalPolynomial lam) rho sigma 0 ≠ 0 := by
  have hJ := d.oneFaceNormalCrossingDividedDifference_ne
    hr₀r₁ henergyPos
      (sixNodeNodalPolynomial_nonneg_on_three_four hord hsigma)
  unfold positiveLowerNormalCrossingScale
  norm_num only [zero_add]
  apply div_ne_zero
  · intro hz
    apply hJ
    linarith
  · exact sub_ne_zero.mpr hrs.symm

theorem oneFaceUpperNormalCrossingScale_ne_zero
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁)
    (henergyPos : 0 < threeStepWeightEnergy lam base)
    (hord : SixNodeStrictOrder lam) {rho sigma : ℝ}
    (hrs : rho ≠ sigma) (hrho : rho ∈ Icc (lam 1) (lam 2)) :
    d.positiveUpperNormalCrossingScale
      (sixNodeNodalPolynomial lam) rho sigma 0 ≠ 0 := by
  have hJ := d.oneFaceNormalCrossingDividedDifference_ne
    hr₀r₁ henergyPos
      (sixNodeNodalPolynomial_nonneg_on_one_two hord hrho)
  unfold positiveUpperNormalCrossingScale
  norm_num only [zero_add]
  apply div_ne_zero
  · intro hz
    apply hJ
    linarith
  · exact sub_ne_zero.mpr hrs

/-- Pointwise lower-primary diagonal crossing in the signed one-face
chart. -/
theorem oneFaceLower_diagonal_scaled_crossing_pointwise
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {x : SixNodeOneFaceWeightChartSpace alpha} {t : ℝ}
    (hchart : primaryStraightenedChart
      (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot) x =
        (((((0 : ℝ), 0), t), t), 0))
    (hstate : sixNodeOneFacePKSignedCoordinateMap
        lam base alpha pivot x =
      d.oneFaceCrossedKStateMap
        (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm
          (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
            hlam hap hbaseAlpha hsum hdet henergy hfixed x)))
    (hregular :
      let w := sixNodeOneFaceWeight base alpha pivot x
      (finiteMomentGram 3 lam w).det ≠ 0 ∧
        threeStepWeightEnergy lam w ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hmorse :
      (sixNodeNodalPolynomial lam).eval (d.root (t + t) 0) -
        (sixNodeNodalPolynomial lam).eval (d.root 0 0) = (t + t) ^ 2) :
    d.positiveLowerNormalCrossingScale
        (sixNodeNodalPolynomial lam) rho sigma t *
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot x =
        4 * t ^ 2 := by
  let prechart := d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let q := prechart x
  let s := sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q
  let w := sixNodeOneFaceWeight base alpha pivot x
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let K₁ := sixNodeExplicitRecoveredQuadratic lam (threeStepWeightMap lam w)
  let U := sixNodeExplicitFactorNormal lam w
  let H₁ := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let D₀ := sixNodeNodalPolynomial lam
  have hqcore := congrArg Prod.fst hchart
  have hprimary := congrArg Prod.snd hchart
  change q.1 = ((((0 : ℝ), 0), t), t) at hqcore
  change sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot x = 0 at hprimary
  have hqKx : q.1.1.1 = ((0 : ℝ), (0 : ℝ)) := by
    simpa only using congrArg (fun z ↦ z.1.1) hqcore
  have hqu : q.1.1.2 = t := by
    simpa only using congrArg (fun z ↦ z.1.2) hqcore
  have hqv : q.1.2 = t := by
    simpa only using congrArg Prod.snd hqcore
  dsimp only at hregular
  change (finiteMomentGram 3 lam w).det ≠ 0 ∧
      threeStepWeightEnergy lam w ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
      H₁ ≠ 0 at hregular
  have hKmono : K.IsMonicOfDegree 2 := by
    simpa only [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hregular.1 hregular.2.1
  have hK₁mono : K₁.IsMonicOfDegree 2 := by
    simpa only [K₁] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hregular.2.2.1 hregular.2.2.2
  have hKbaseMono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hPK := d.actual_PK_eq_crossed_of_oneFace_state
    hlam hbaseAlpha hap hdet henergy hPzero
      (by simpa only [prechart, q] using hstate) hqKx
        hKmono hKbaseMono hregular.1 hregular.2.1
  change P = d.crossedIncomingCubic s.1.1 ∧
      K = sixNodeExplicitRecoveredQuadratic lam base at hPK
  have hKfac : K = (X - C rho) * (X - C sigma) :=
    hPK.2.trans hKbase
  have hroot₀ : P.eval (d.root (t + t) 0) = 0 := by
    rw [hPK.1]
    simp [s, crossedIncomingCubic, hqu, hqv]
  have hroot₁ : P.eval (d.root 0 2) = 0 := by
    rw [hPK.1]
    simp [s, crossedIncomingCubic, hqu, hqv]
  have hUdegree : U.natDegree ≤ 1 := by
    simpa only [U] using
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  have hk0 :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 0 =
        rho * sigma := by
    change K.coeff 0 = _
    rw [hKfac]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 =
        -(rho + sigma) := by
    change K.coeff 1 = _
    rw [hKfac]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hlowerRoot : sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = rho :=
    sixNodeLowerRootOfCoefficients_eq hk0 hk1 hrs
  have hupperRoot : sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = sigma :=
    sixNodeUpperRootOfCoefficients_eq hk0 hk1 hrs
  have hlowerEval : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot x = U.eval rho := by
    unfold sixNodeOneFaceCurrentLowerMovingNormal
      sixNodeOneFaceCurrentLowerRoot
      sixNodeOneFaceCurrentQuadraticCoefficients
    change U.eval
      (sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) = U.eval rho
    rw [hlowerRoot]
  have hupperEval : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot x = U.eval sigma := by
    unfold sixNodeOneFaceCurrentUpperMovingNormal
      sixNodeOneFaceCurrentUpperRoot
      sixNodeOneFaceCurrentQuadraticCoefficients
    change U.eval
      (sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) = U.eval sigma
    rw [hupperRoot]
  have hUrho : U.eval rho = 0 := by rw [← hlowerEval, hprimary]
  have hfactor : K * P * Q = D₀ * (K + U) + C H₁ * K₁ := by
    simpa only [K, P, Q, D₀, U, H₁, K₁] using
      sixNode_explicit_factor_identity_of_regular
        hlam hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  have hDcross : D₀.eval (d.root (t + t) 0) -
      D₀.eval (d.root 0 2) = 4 * t ^ 2 := by
    have hlevel₀ := d.root_zero_level 0
    have hlevel₁ := d.root_zero_level 2
    change D₀.eval (d.root 0 0) = _ at hlevel₀
    change D₀.eval (d.root 0 2) = _ at hlevel₁
    change D₀.eval (d.root (t + t) 0) -
      D₀.eval (d.root 0 0) = _ at hmorse
    nlinarith [sq_nonneg t]
  have hscaled := dividedDifference_scaled_crossing_of_factor
    hKmono hK₁mono hregular.2.2.2 hfactor hKfac hUdegree hUrho
      hupperEval hroot₀ hroot₁ hDcross hrs.ne
  simpa only [positiveLowerNormalCrossingScale, D₀] using hscaled

/-- Pointwise upper-primary counterpart. -/
theorem oneFaceUpper_diagonal_scaled_crossing_pointwise
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {x : SixNodeOneFaceWeightChartSpace alpha} {t : ℝ}
    (hchart : primaryStraightenedChart
      (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot) x =
        (((((0 : ℝ), 0), t), t), 0))
    (hstate : sixNodeOneFacePKSignedCoordinateMap
        lam base alpha pivot x =
      d.oneFaceCrossedKStateMap
        (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm
          (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
            hlam hap hbaseAlpha hsum hdet henergy hfixed x)))
    (hregular :
      let w := sixNodeOneFaceWeight base alpha pivot x
      (finiteMomentGram 3 lam w).det ≠ 0 ∧
        threeStepWeightEnergy lam w ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hmorse :
      (sixNodeNodalPolynomial lam).eval (d.root (t + t) 0) -
        (sixNodeNodalPolynomial lam).eval (d.root 0 0) = (t + t) ^ 2) :
    d.positiveUpperNormalCrossingScale
        (sixNodeNodalPolynomial lam) rho sigma t *
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot x =
        4 * t ^ 2 := by
  let prechart := d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let q := prechart x
  let s := sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q
  let w := sixNodeOneFaceWeight base alpha pivot x
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let K₁ := sixNodeExplicitRecoveredQuadratic lam (threeStepWeightMap lam w)
  let U := sixNodeExplicitFactorNormal lam w
  let H₁ := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let D₀ := sixNodeNodalPolynomial lam
  have hqcore := congrArg Prod.fst hchart
  have hprimary := congrArg Prod.snd hchart
  change q.1 = ((((0 : ℝ), 0), t), t) at hqcore
  change sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot x = 0 at hprimary
  have hqKx : q.1.1.1 = ((0 : ℝ), (0 : ℝ)) := by
    simpa only using congrArg (fun z ↦ z.1.1) hqcore
  have hqu : q.1.1.2 = t := by
    simpa only using congrArg (fun z ↦ z.1.2) hqcore
  have hqv : q.1.2 = t := by
    simpa only using congrArg Prod.snd hqcore
  dsimp only at hregular
  change (finiteMomentGram 3 lam w).det ≠ 0 ∧
      threeStepWeightEnergy lam w ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
      H₁ ≠ 0 at hregular
  have hKmono : K.IsMonicOfDegree 2 := by
    simpa only [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hregular.1 hregular.2.1
  have hK₁mono : K₁.IsMonicOfDegree 2 := by
    simpa only [K₁] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hregular.2.2.1 hregular.2.2.2
  have hKbaseMono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hPK := d.actual_PK_eq_crossed_of_oneFace_state
    hlam hbaseAlpha hap hdet henergy hPzero
      (by simpa only [prechart, q] using hstate) hqKx
        hKmono hKbaseMono hregular.1 hregular.2.1
  change P = d.crossedIncomingCubic s.1.1 ∧
      K = sixNodeExplicitRecoveredQuadratic lam base at hPK
  have hKfac : K = (X - C rho) * (X - C sigma) :=
    hPK.2.trans hKbase
  have hKfacRev : K = (X - C sigma) * (X - C rho) := by
    rw [hKfac]
    ring
  have hroot₀ : P.eval (d.root (t + t) 0) = 0 := by
    rw [hPK.1]
    simp [s, crossedIncomingCubic, hqu, hqv]
  have hroot₁ : P.eval (d.root 0 2) = 0 := by
    rw [hPK.1]
    simp [s, crossedIncomingCubic, hqu, hqv]
  have hUdegree : U.natDegree ≤ 1 := by
    simpa only [U] using
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  have hk0 :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 0 =
        rho * sigma := by
    change K.coeff 0 = _
    rw [hKfac]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 :
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 =
        -(rho + sigma) := by
    change K.coeff 1 = _
    rw [hKfac]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hlowerRoot : sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = rho :=
    sixNodeLowerRootOfCoefficients_eq hk0 hk1 hrs
  have hupperRoot : sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) = sigma :=
    sixNodeUpperRootOfCoefficients_eq hk0 hk1 hrs
  have hlowerEval : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot x = U.eval rho := by
    unfold sixNodeOneFaceCurrentLowerMovingNormal
      sixNodeOneFaceCurrentLowerRoot
      sixNodeOneFaceCurrentQuadraticCoefficients
    change U.eval
      (sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) = U.eval rho
    rw [hlowerRoot]
  have hupperEval : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot x = U.eval sigma := by
    unfold sixNodeOneFaceCurrentUpperMovingNormal
      sixNodeOneFaceCurrentUpperRoot
      sixNodeOneFaceCurrentQuadraticCoefficients
    change U.eval
      (sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) = U.eval sigma
    rw [hupperRoot]
  have hUsigma : U.eval sigma = 0 := by rw [← hupperEval, hprimary]
  have hfactor : K * P * Q = D₀ * (K + U) + C H₁ * K₁ := by
    simpa only [K, P, Q, D₀, U, H₁, K₁] using
      sixNode_explicit_factor_identity_of_regular
        hlam hregular.1 hregular.2.1 hregular.2.2.1 hregular.2.2.2
  have hDcross : D₀.eval (d.root (t + t) 0) -
      D₀.eval (d.root 0 2) = 4 * t ^ 2 := by
    have hlevel₀ := d.root_zero_level 0
    have hlevel₁ := d.root_zero_level 2
    change D₀.eval (d.root 0 0) = _ at hlevel₀
    change D₀.eval (d.root 0 2) = _ at hlevel₁
    change D₀.eval (d.root (t + t) 0) -
      D₀.eval (d.root 0 0) = _ at hmorse
    nlinarith [sq_nonneg t]
  have hscaled := dividedDifference_scaled_crossing_of_factor
    hKmono hK₁mono hregular.2.2.2 hfactor hKfacRev hUdegree hUsigma
      hlowerEval hroot₀ hroot₁ hDcross hrs.ne'
  simpa only [positiveUpperNormalCrossingScale, D₀] using hscaled

/-- The lower-primary crossing identity holds along the diagonal of the
straightened signed local inverse. -/
theorem eventually_oneFaceLower_diagonal_scaled_crossing
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {curveV curveU : SixNodeOneFaceQuadraticGcdAxisParameter →
      SixNodeOneFaceWeightChartSpace alpha}
    (data : PrimaryStraightenedCrossingAxesData
      (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) curveV curveU) :
    ∀ᶠ t in nhds (0 : ℝ),
      d.positiveLowerNormalCrossingScale
          (sixNodeNodalPolynomial lam) rho sigma t *
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (data.inverse (((((0 : ℝ), 0), t), t), 0)) = 4 * t ^ 2 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let prechart := d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let preinverse := d.oneFaceHorizontalPreInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let line : ℝ → HorizontalNormalCrossingCoord ℝ :=
    fun t ↦ (((((0 : ℝ), 0), t), t), 0)
  let x : ℝ → SixNodeOneFaceWeightChartSpace alpha :=
    fun t ↦ data.inverse (line t)
  let q : ℝ → HorizontalNormalCrossingCoord ℝ :=
    fun t ↦ prechart (x t)
  let s : ℝ → SixNodeOneFaceQuadraticGcdCrossedKSource := fun t ↦
    sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm (q t)
  have hlineT : Tendsto line (nhds 0) (nhds 0) := by
    have hc : ContinuousAt line 0 := by
      dsimp only [line]
      fun_prop
    have hzero : line 0 = 0 := by rfl
    rw [← hzero]
    exact hc.tendsto
  have hxT : Tendsto x (nhds 0) (nhds origin) := by
    have h := data.inverse_contDiffAt.continuousAt.tendsto.comp hlineT
    change Tendsto x (nhds 0) (nhds (data.inverse 0)) at h
    rw [data.inverse_base] at h
    exact h
  have hqT : Tendsto q (nhds 0) (nhds 0) := by
    have h := (d.oneFaceHorizontalPreChart_contDiffAt_eight
      hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed)
        |>.continuousAt.tendsto.comp hxT
    change Tendsto q (nhds 0) (nhds (prechart origin)) at h
    rw [show prechart origin = 0 by
      simpa only [prechart, origin] using d.oneFaceHorizontalPreChart_origin
        hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed] at h
    exact h
  have hsT : Tendsto s (nhds 0) (nhds 0) := by
    change Tendsto
      (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm ∘ q)
      (nhds 0) (nhds 0)
    simpa only [map_zero] using
      sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm.continuous
        |>.continuousAt.tendsto.comp hqT
  have hchart := hlineT.eventually data.chart_inverse
  have hleft := hxT.eventually
    (d.eventually_oneFaceHorizontalPreInverse_preChart
      hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed)
  have hstateRaw := hsT.eventually
    (d.eventually_oneFacePKSignedCoordinateMap_oneFaceCrossedKChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  have hregular := hxT.eventually
    (eventually_sixNodeOneFaceWeight_regular_denominators
      (alpha := alpha) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have haddT : Tendsto (fun t : ℝ ↦ t + t) (nhds 0) (nhds 0) := by
    simpa only [zero_add] using
      (show ContinuousAt (fun t : ℝ ↦ t + t) 0 by fun_prop).tendsto
  have hmorse := haddT.eventually (d.eventually_root_morse_level 0)
  filter_upwards [hchart, hleft, hstateRaw, hregular, hmorse] with
      t hchart hleft hstate hregular hmorse
  have hstate' : sixNodeOneFacePKSignedCoordinateMap
      lam base alpha pivot (x t) = d.oneFaceCrossedKStateMap (s t) := by
    change sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
      (preinverse (q t)) = d.oneFaceCrossedKStateMap (s t) at hstate
    have hxleft : preinverse (q t) = x t := by
      simpa only [preinverse, q, prechart] using hleft
    rw [hxleft] at hstate
    exact hstate
  apply d.oneFaceLower_diagonal_scaled_crossing_pointwise
    hr₀r₁ hr₀a hr₁a hlam hbaseAlpha hap hsum hdet henergy hfixed
      hPzero hKbase hrs (x := x t) (t := t)
  · simpa only [x, line, prechart] using hchart
  · simpa only [q, s, prechart] using hstate'
  · simpa only [x] using hregular
  · simpa only using hmorse

/-- The upper-primary crossing identity along the same diagonal. -/
theorem eventually_oneFaceUpper_diagonal_scaled_crossing
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {curveV curveU : SixNodeOneFaceQuadraticGcdAxisParameter →
      SixNodeOneFaceWeightChartSpace alpha}
    (data : PrimaryStraightenedCrossingAxesData
      (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) curveV curveU) :
    ∀ᶠ t in nhds (0 : ℝ),
      d.positiveUpperNormalCrossingScale
          (sixNodeNodalPolynomial lam) rho sigma t *
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (data.inverse (((((0 : ℝ), 0), t), t), 0)) = 4 * t ^ 2 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let prechart := d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let preinverse := d.oneFaceHorizontalPreInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let line : ℝ → HorizontalNormalCrossingCoord ℝ :=
    fun t ↦ (((((0 : ℝ), 0), t), t), 0)
  let x : ℝ → SixNodeOneFaceWeightChartSpace alpha :=
    fun t ↦ data.inverse (line t)
  let q : ℝ → HorizontalNormalCrossingCoord ℝ :=
    fun t ↦ prechart (x t)
  let s : ℝ → SixNodeOneFaceQuadraticGcdCrossedKSource := fun t ↦
    sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm (q t)
  have hlineT : Tendsto line (nhds 0) (nhds 0) := by
    have hc : ContinuousAt line 0 := by
      dsimp only [line]
      fun_prop
    have hzero : line 0 = 0 := by rfl
    rw [← hzero]
    exact hc.tendsto
  have hxT : Tendsto x (nhds 0) (nhds origin) := by
    have h := data.inverse_contDiffAt.continuousAt.tendsto.comp hlineT
    change Tendsto x (nhds 0) (nhds (data.inverse 0)) at h
    rw [data.inverse_base] at h
    exact h
  have hqT : Tendsto q (nhds 0) (nhds 0) := by
    have h := (d.oneFaceHorizontalPreChart_contDiffAt_eight
      hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed)
        |>.continuousAt.tendsto.comp hxT
    change Tendsto q (nhds 0) (nhds (prechart origin)) at h
    rw [show prechart origin = 0 by
      simpa only [prechart, origin] using d.oneFaceHorizontalPreChart_origin
        hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed] at h
    exact h
  have hsT : Tendsto s (nhds 0) (nhds 0) := by
    change Tendsto
      (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm ∘ q)
      (nhds 0) (nhds 0)
    simpa only [map_zero] using
      sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm.continuous
        |>.continuousAt.tendsto.comp hqT
  have hchart := hlineT.eventually data.chart_inverse
  have hleft := hxT.eventually
    (d.eventually_oneFaceHorizontalPreInverse_preChart
      hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed)
  have hstateRaw := hsT.eventually
    (d.eventually_oneFacePKSignedCoordinateMap_oneFaceCrossedKChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  have hregular := hxT.eventually
    (eventually_sixNodeOneFaceWeight_regular_denominators
      (alpha := alpha) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have haddT : Tendsto (fun t : ℝ ↦ t + t) (nhds 0) (nhds 0) := by
    simpa only [zero_add] using
      (show ContinuousAt (fun t : ℝ ↦ t + t) 0 by fun_prop).tendsto
  have hmorse := haddT.eventually (d.eventually_root_morse_level 0)
  filter_upwards [hchart, hleft, hstateRaw, hregular, hmorse] with
      t hchart hleft hstate hregular hmorse
  have hstate' : sixNodeOneFacePKSignedCoordinateMap
      lam base alpha pivot (x t) = d.oneFaceCrossedKStateMap (s t) := by
    change sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
      (preinverse (q t)) = d.oneFaceCrossedKStateMap (s t) at hstate
    have hxleft : preinverse (q t) = x t := by
      simpa only [preinverse, q, prechart] using hleft
    rw [hxleft] at hstate
    exact hstate
  apply d.oneFaceUpper_diagonal_scaled_crossing_pointwise
    hr₀r₁ hr₀a hr₁a hlam hbaseAlpha hap hsum hdet henergy hfixed
      hPzero hKbase hrs (x := x t) (t := t)
  · simpa only [x, line, prechart] using hchart
  · simpa only [q, s, prechart] using hstate'
  · simpa only [x] using hregular
  · simpa only using hmorse

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
