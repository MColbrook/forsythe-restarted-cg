module

public import ProofProject.SixNodePositiveQuadraticGcdDiagonalAlgebra
public import ProofProject.SixNodeQuadraticGcdNormalCrossingCharts

@[expose] public section


/-!
# Positive quadratic-gcd diagonal crossing

The positive `(P,K)` chart fixes the recovered quadratic on its diagonal.
The two incoming crossed-root parameters then turn the exact product-defect
quotient into a nonzero quadratic crossing of the opposite moving normal.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 6000000

/-- Monic quadratics are determined by their two lower coefficients. -/
theorem monicQuadratic_eq_of_lower_coefficients
    {K L : ℝ[X]} (hK : K.IsMonicOfDegree 2)
    (hL : L.IsMonicOfDegree 2)
    (hcoeff : ∀ j : Fin 2, K.coeff (j : ℕ) = L.coeff (j : ℕ)) :
    K = L := by
  apply Polynomial.ext
  intro n
  by_cases hn : n < 2
  · exact hcoeff ⟨n, hn⟩
  · by_cases hn2 : n = 2
    · subst n
      have hk2 : K.coeff 2 = 1 :=
        (Polynomial.isMonicOfDegree_iff K 2).mp hK |>.2
      have hl2 : L.coeff 2 = 1 :=
        (Polynomial.isMonicOfDegree_iff L 2).mp hL |>.2
      rw [hk2, hl2]
    · have h2n : 2 < n := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (hK.natDegree_eq.trans_lt h2n),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (hL.natDegree_eq.trans_lt h2n)]

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- The other local-inverse identity for the positive preliminary chart. -/
theorem eventually_positiveHorizontalPreInverse_preChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ x : SixNodeProbabilityTangent in nhds 0,
      d.positiveHorizontalPreInverse hlam hbase hsum hfixed
          (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
            hlam hbase hsum hfixed x) = x := by
  have hstrict := (d.positiveHorizontalPreInverse_contDiffAt_twelve
    hlam hbase hsum hfixed).hasStrictFDerivAt'
      (d.hasFDerivAt_positiveHorizontalPreInverse
        hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed) (by norm_num)
  simpa only [positiveHorizontalPreChart, ContDiffAt.localInverse,
    d.positiveHorizontalPreInverse_zero hlam hbase hsum hfixed] using
      hstrict.eventually_right_inverse

/-- Reading a positive crossed `(P,K)` state with zero quadratic slots gives
the crossed incoming cubic and the base recovered quadratic. -/
theorem actual_PK_eq_crossed_of_positive_state
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    {x : SixNodeProbabilityTangent}
    {q : HorizontalNormalCrossingCoord ℝ}
    (hstate : sixNodePositivePKCoordinateMap lam base x =
      d.positiveCrossedKStateMap
        (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q))
    (hqK : q.1.1.1 = ((0 : ℝ), (0 : ℝ)))
    (hKactual : (sixNodeExplicitRecoveredQuadratic lam
        (sixNodeProbabilityAffineChart base x)).IsMonicOfDegree 2)
    (hKbase : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2) :
    sixNodeCanonicalCubic lam (sixNodeProbabilityAffineChart base x) =
        d.crossedIncomingCubic
          (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q).1 ∧
      sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart base x) =
        sixNodeExplicitRecoveredQuadratic lam base := by
  let s := sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q
  have hsK : s.2 = 0 := by
    dsimp only [s, sixNodePositiveQuadraticGcdHorizontalCoordEquiv_symm_apply]
    rw [hqK]
    ext i
    fin_cases i <;> rfl
  constructor
  · apply monicCubic_eq_of_centered_lower_coefficients
      (P₀ := sixNodeCanonicalCubic lam base)
      (Q₀ := d.crossedIncomingCubic 0)
      (sixNodeCanonicalCubic_isMonicOfDegree lam _)
      (d.crossedIncomingCubic_isMonicOfDegree s.1)
    · simpa [s] using hPzero.symm
    · intro j
      have hj := congrFun (congrArg Prod.fst hstate) j
      dsimp only [sixNodePositivePKCoordinateMap,
        positiveCrossedKStateMap] at hj
      simpa only [s, crossedIncomingCoefficients] using hj
  · apply monicQuadratic_eq_of_lower_coefficients hKactual hKbase
    intro j
    have hj := congrFun (congrArg Prod.snd hstate) j
    dsimp only [sixNodePositivePKCoordinateMap,
      positiveCrossedKStateMap] at hj
    have hz : s.2 j = 0 := by rw [hsK]; rfl
    change
      (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart base x)).coeff (j : ℕ) -
        (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) =
          s.2 j at hj
    rw [hz] at hj
    linarith

/-- Scale for a lower-primary positive chart. -/
def positiveLowerNormalCrossingScale
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (D₀ : Polynomial ℝ) (rho sigma t : ℝ) : ℝ :=
  (-(sixNodeDividedDifference D₀ sigma).eval (d.root (t + t) 0) +
    (sixNodeDividedDifference D₀ sigma).eval (d.root 0 2)) /
      (sigma - rho)

/-- Scale for an upper-primary positive chart. -/
def positiveUpperNormalCrossingScale
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (D₀ : Polynomial ℝ) (rho sigma t : ℝ) : ℝ :=
  (-(sixNodeDividedDifference D₀ rho).eval (d.root (t + t) 0) +
    (sixNodeDividedDifference D₀ rho).eval (d.root 0 2)) /
      (rho - sigma)

theorem positiveLowerNormalCrossingScale_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (D₀ : Polynomial ℝ) (rho sigma : ℝ) :
    ContDiffAt ℝ 2 (d.positiveLowerNormalCrossingScale D₀ rho sigma) 0 := by
  have hr : ContDiffAt ℝ 2 (fun t : ℝ ↦ d.root (t + t) 0) 0 := by
    change ContDiffAt ℝ 2
      ((fun q : ℝ ↦ d.root q 0) ∘ (fun t : ℝ ↦ t + t)) 0
    have hout : ContDiffAt ℝ 2 (fun q : ℝ ↦ d.root q 0)
        ((0 : ℝ) + 0) := by
      simpa using (d.root_analyticAt 0).contDiffAt
    have hin : ContDiffAt ℝ 2 (fun t : ℝ ↦ t + t) 0 := by
      fun_prop
    exact ContDiffAt.comp (f := fun t : ℝ ↦ t + t) 0 hout hin
  have hJ : ContDiff ℝ 2
      (fun x : ℝ ↦ (sixNodeDividedDifference D₀ sigma).eval x) := by
    simpa only [← Polynomial.coe_aeval_eq_eval] using
      (sixNodeDividedDifference D₀ sigma).contDiff_aeval 2
  exact ((hJ.contDiffAt.comp 0 hr).neg.add contDiffAt_const).div_const _

theorem positiveUpperNormalCrossingScale_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (D₀ : Polynomial ℝ) (rho sigma : ℝ) :
    ContDiffAt ℝ 2 (d.positiveUpperNormalCrossingScale D₀ rho sigma) 0 := by
  have hr : ContDiffAt ℝ 2 (fun t : ℝ ↦ d.root (t + t) 0) 0 := by
    change ContDiffAt ℝ 2
      ((fun q : ℝ ↦ d.root q 0) ∘ (fun t : ℝ ↦ t + t)) 0
    have hout : ContDiffAt ℝ 2 (fun q : ℝ ↦ d.root q 0)
        ((0 : ℝ) + 0) := by
      simpa using (d.root_analyticAt 0).contDiffAt
    have hin : ContDiffAt ℝ 2 (fun t : ℝ ↦ t + t) 0 := by
      fun_prop
    exact ContDiffAt.comp (f := fun t : ℝ ↦ t + t) 0 hout hin
  have hJ : ContDiff ℝ 2
      (fun x : ℝ ↦ (sixNodeDividedDifference D₀ rho).eval x) := by
    simpa only [← Polynomial.coe_aeval_eq_eval] using
      (sixNodeDividedDifference D₀ rho).contDiff_aeval 2
  exact ((hJ.contDiffAt.comp 0 hr).neg.add contDiffAt_const).div_const _

/-- The positive-gap divided-difference scale cannot vanish at the
collision. -/
theorem positiveNormalCrossingDividedDifference_ne
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hbase : ∀ i, 0 < base i)
    (hord : SixNodeStrictOrder lam) {theta : ℝ}
    (htheta : 0 < (sixNodeNodalPolynomial lam).eval theta) :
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
  have henergy : 0 < threeStepWeightEnergy lam base :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hbase
  change J.eval (d.root 0 0) - J.eval (d.root 0 2) = 0 at heq
  have hJeq : J.eval (d.root 0 0) = J.eval (d.root 0 2) := sub_eq_zero.mp heq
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

theorem positiveLowerNormalCrossingScale_ne_zero
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hbase : ∀ i, 0 < base i)
    (hord : SixNodeStrictOrder lam) {rho sigma : ℝ}
    (hrs : rho ≠ sigma) (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    d.positiveLowerNormalCrossingScale
      (sixNodeNodalPolynomial lam) rho sigma 0 ≠ 0 := by
  have hJ := d.positiveNormalCrossingDividedDifference_ne
    hr₀r₁ hbase hord
      (sixNodeNodalPolynomial_pos_on_three_four hord hsigma)
  unfold positiveLowerNormalCrossingScale
  norm_num only [zero_add]
  apply div_ne_zero
  · intro hz
    apply hJ
    linarith
  · exact sub_ne_zero.mpr hrs.symm

theorem positiveUpperNormalCrossingScale_ne_zero
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hbase : ∀ i, 0 < base i)
    (hord : SixNodeStrictOrder lam) {rho sigma : ℝ}
    (hrs : rho ≠ sigma) (hrho : rho ∈ Ioo (lam 1) (lam 2)) :
    d.positiveUpperNormalCrossingScale
      (sixNodeNodalPolynomial lam) rho sigma 0 ≠ 0 := by
  have hJ := d.positiveNormalCrossingDividedDifference_ne
    hr₀r₁ hbase hord
      (sixNodeNodalPolynomial_pos_on_one_two hord hrho)
  unfold positiveUpperNormalCrossingScale
  norm_num only [zero_add]
  apply div_ne_zero
  · intro hz
    apply hJ
    linarith
  · exact sub_ne_zero.mpr hrs

/-- Pointwise lower-primary diagonal crossing once the preliminary chart has
been identified with the actual positive `(P,K)` state. -/
theorem positiveLower_diagonal_scaled_crossing_pointwise
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {x : SixNodeProbabilityTangent} {t : ℝ}
    (hchart : primaryStraightenedChart
      (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hbase hsum hfixed)
      (sixNodePositiveTangentCurrentLowerNormal lam base) x =
        (((((0 : ℝ), 0), t), t), 0))
    (hstate : sixNodePositivePKCoordinateMap lam base x =
      d.positiveCrossedKStateMap
        (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm
          (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
            hlam hbase hsum hfixed x)))
    (hregular :
      let w := sixNodeProbabilityAffineChart base x
      (finiteMomentGram 3 lam w).det ≠ 0 ∧
        threeStepWeightEnergy lam w ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hmorse :
      (sixNodeNodalPolynomial lam).eval (d.root (t + t) 0) -
        (sixNodeNodalPolynomial lam).eval (d.root 0 0) = (t + t) ^ 2) :
    d.positiveLowerNormalCrossingScale
        (sixNodeNodalPolynomial lam) rho sigma t *
      sixNodePositiveTangentCurrentUpperNormal lam base x = 4 * t ^ 2 := by
  let prechart := d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hbase hsum hfixed
  let q := prechart x
  let s := sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q
  let w := sixNodeProbabilityAffineChart base x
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
  change sixNodePositiveTangentCurrentLowerNormal lam base x = 0 at hprimary
  have hqK : q.1.1.1 = ((0 : ℝ), (0 : ℝ)) := by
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
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive hlam hbase
  have hPK := d.actual_PK_eq_crossed_of_positive_state
    hPzero (by simpa only [prechart, q] using hstate) hqK hKmono hKbaseMono
  change P = d.crossedIncomingCubic s.1 ∧
      K = sixNodeExplicitRecoveredQuadratic lam base at hPK
  have hKfac : K = (X - C rho) * (X - C sigma) := hPK.2.trans hKbase
  have hsparam : s.1.1 = (t, t) := by
    apply Prod.ext
    · exact hqu
    · exact hqv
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
  have hlowerEval : sixNodePositiveTangentCurrentLowerNormal lam base x =
      U.eval rho := by
    unfold sixNodePositiveTangentCurrentLowerNormal
      sixNodeCleanFactorCoordinateCurrentLowerNormal
      sixNodeExplicitFactorCoordinates
    rw [hlowerRoot]
    change U.coeff 1 * rho + U.coeff 0 = U.eval rho
    exact (affinePolynomial_eval_eq_coefficients hUdegree rho).symm
  have hupperEval : sixNodePositiveTangentCurrentUpperNormal lam base x =
      U.eval sigma := by
    unfold sixNodePositiveTangentCurrentUpperNormal
      sixNodeCleanFactorCoordinateCurrentUpperNormal
      sixNodeExplicitFactorCoordinates
    rw [hupperRoot]
    change U.coeff 1 * sigma + U.coeff 0 = U.eval sigma
    exact (affinePolynomial_eval_eq_coefficients hUdegree sigma).symm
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

/-- The lower-primary scaled crossing holds along the diagonal of the
straightened local inverse. -/
theorem eventually_positiveLower_diagonal_scaled_crossing
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {curveV curveU : SixNodePositiveQuadraticGcdAxisParameter →
      SixNodeProbabilityTangent}
    (data : PrimaryStraightenedCrossingAxesData
      (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hbase hsum hfixed)
      (sixNodePositiveTangentCurrentLowerNormal lam base) 0
        curveV curveU) :
    ∀ᶠ t in nhds (0 : ℝ),
      d.positiveLowerNormalCrossingScale
          (sixNodeNodalPolynomial lam) rho sigma t *
        sixNodePositiveTangentCurrentUpperNormal lam base
          (data.inverse (((((0 : ℝ), 0), t), t), 0)) = 4 * t ^ 2 := by
  let prechart := d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hbase hsum hfixed
  let preinverse := d.positiveHorizontalPreInverse hlam hbase hsum hfixed
  let line : ℝ → HorizontalNormalCrossingCoord ℝ :=
    fun t ↦ (((((0 : ℝ), 0), t), t), 0)
  let x : ℝ → SixNodeProbabilityTangent := fun t ↦ data.inverse (line t)
  let q : ℝ → HorizontalNormalCrossingCoord ℝ := fun t ↦ prechart (x t)
  let s : ℝ → SixNodeQuadraticGcdPositiveCrossedKSource := fun t ↦
    sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm (q t)
  have hlineT : Tendsto line (nhds 0) (nhds 0) := by
    have hc : ContinuousAt line 0 := by
      dsimp only [line]
      fun_prop
    have hzero : line 0 = 0 := by rfl
    rw [← hzero]
    exact hc.tendsto
  have hxT : Tendsto x (nhds 0) (nhds 0) := by
    have h := data.inverse_contDiffAt.continuousAt.tendsto.comp hlineT
    change Tendsto x (nhds 0) (nhds (data.inverse 0)) at h
    rw [data.inverse_base] at h
    exact h
  have hqT : Tendsto q (nhds 0) (nhds 0) := by
    have h := (d.positiveHorizontalPreChart_contDiffAt_eight
      hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed).continuousAt.tendsto.comp hxT
    change Tendsto q (nhds 0) (nhds (prechart 0)) at h
    rw [show prechart 0 = 0 by
      simpa only [prechart] using d.positiveHorizontalPreChart_zero
        hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed] at h
    exact h
  have hsT : Tendsto s (nhds 0) (nhds 0) := by
    change Tendsto (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm ∘ q)
      (nhds 0) (nhds 0)
    simpa only [map_zero] using
      sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm.continuous.continuousAt.tendsto.comp hqT
  have hchart := hlineT.eventually data.chart_inverse
  have hleft := hxT.eventually
    (d.eventually_positiveHorizontalPreInverse_preChart
      hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed)
  have hstateRaw := hsT.eventually
    (d.eventually_positivePKCoordinateMap_positiveCrossedKProbabilityTangentChart
      hlam hbase hsum hfixed)
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase).ne'
  have hnextPos := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hbase hfixed
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have henergyNext :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hnextPos).ne'
  have hregular := hxT.eventually
    (eventually_sixNodeProbabilityAffineChart_regular_denominators
      hdet henergy hdetNext henergyNext)
  have haddT : Tendsto (fun t : ℝ ↦ t + t) (nhds 0) (nhds 0) := by
    simpa only [zero_add] using
      (show ContinuousAt (fun t : ℝ ↦ t + t) 0 by fun_prop).tendsto
  have hmorse := haddT.eventually (d.eventually_root_morse_level 0)
  filter_upwards [hchart, hleft, hstateRaw, hregular, hmorse] with
      t hchart hleft hstate hregular hmorse
  have hstate' : sixNodePositivePKCoordinateMap lam base (x t) =
      d.positiveCrossedKStateMap (s t) := by
    change sixNodePositivePKCoordinateMap lam base (preinverse (q t)) =
      d.positiveCrossedKStateMap (s t) at hstate
    have hxleft : preinverse (q t) = x t := by
      simpa only [preinverse, q, prechart] using hleft
    rw [hxleft] at hstate
    exact hstate
  apply d.positiveLower_diagonal_scaled_crossing_pointwise
    hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed hPzero hKbase hrs
      (x := x t) (t := t)
  · simpa only [x, line, prechart] using hchart
  · simpa only [q, s, prechart] using hstate'
  · simpa only [x] using hregular
  · simpa only using hmorse

/-- Pointwise upper-primary counterpart. -/
theorem positiveUpper_diagonal_scaled_crossing_pointwise
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {x : SixNodeProbabilityTangent} {t : ℝ}
    (hchart : primaryStraightenedChart
      (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hbase hsum hfixed)
      (sixNodePositiveTangentCurrentUpperNormal lam base) x =
        (((((0 : ℝ), 0), t), t), 0))
    (hstate : sixNodePositivePKCoordinateMap lam base x =
      d.positiveCrossedKStateMap
        (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm
          (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
            hlam hbase hsum hfixed x)))
    (hregular :
      let w := sixNodeProbabilityAffineChart base x
      (finiteMomentGram 3 lam w).det ≠ 0 ∧
        threeStepWeightEnergy lam w ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hmorse :
      (sixNodeNodalPolynomial lam).eval (d.root (t + t) 0) -
        (sixNodeNodalPolynomial lam).eval (d.root 0 0) = (t + t) ^ 2) :
    d.positiveUpperNormalCrossingScale
        (sixNodeNodalPolynomial lam) rho sigma t *
      sixNodePositiveTangentCurrentLowerNormal lam base x = 4 * t ^ 2 := by
  let prechart := d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hbase hsum hfixed
  let q := prechart x
  let s := sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm q
  let w := sixNodeProbabilityAffineChart base x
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
  change sixNodePositiveTangentCurrentUpperNormal lam base x = 0 at hprimary
  have hqK : q.1.1.1 = ((0 : ℝ), (0 : ℝ)) := by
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
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive hlam hbase
  have hPK := d.actual_PK_eq_crossed_of_positive_state
    hPzero (by simpa only [prechart, q] using hstate) hqK hKmono hKbaseMono
  change P = d.crossedIncomingCubic s.1 ∧
      K = sixNodeExplicitRecoveredQuadratic lam base at hPK
  have hKfac : K = (X - C rho) * (X - C sigma) := hPK.2.trans hKbase
  have hKfacRev : K = (X - C sigma) * (X - C rho) := by
    rw [hKfac]
    ring
  have hsparam : s.1.1 = (t, t) := by
    apply Prod.ext
    · exact hqu
    · exact hqv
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
  have hlowerEval : sixNodePositiveTangentCurrentLowerNormal lam base x =
      U.eval rho := by
    unfold sixNodePositiveTangentCurrentLowerNormal
      sixNodeCleanFactorCoordinateCurrentLowerNormal
      sixNodeExplicitFactorCoordinates
    rw [hlowerRoot]
    change U.coeff 1 * rho + U.coeff 0 = U.eval rho
    exact (affinePolynomial_eval_eq_coefficients hUdegree rho).symm
  have hupperEval : sixNodePositiveTangentCurrentUpperNormal lam base x =
      U.eval sigma := by
    unfold sixNodePositiveTangentCurrentUpperNormal
      sixNodeCleanFactorCoordinateCurrentUpperNormal
      sixNodeExplicitFactorCoordinates
    rw [hupperRoot]
    change U.coeff 1 * sigma + U.coeff 0 = U.eval sigma
    exact (affinePolynomial_eval_eq_coefficients hUdegree sigma).symm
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

theorem eventually_positiveUpper_diagonal_scaled_crossing
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {curveV curveU : SixNodePositiveQuadraticGcdAxisParameter →
      SixNodeProbabilityTangent}
    (data : PrimaryStraightenedCrossingAxesData
      (d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hbase hsum hfixed)
      (sixNodePositiveTangentCurrentUpperNormal lam base) 0
        curveV curveU) :
    ∀ᶠ t in nhds (0 : ℝ),
      d.positiveUpperNormalCrossingScale
          (sixNodeNodalPolynomial lam) rho sigma t *
        sixNodePositiveTangentCurrentLowerNormal lam base
          (data.inverse (((((0 : ℝ), 0), t), t), 0)) = 4 * t ^ 2 := by
  let prechart := d.positiveHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hbase hsum hfixed
  let preinverse := d.positiveHorizontalPreInverse hlam hbase hsum hfixed
  let line : ℝ → HorizontalNormalCrossingCoord ℝ :=
    fun t ↦ (((((0 : ℝ), 0), t), t), 0)
  let x : ℝ → SixNodeProbabilityTangent := fun t ↦ data.inverse (line t)
  let q : ℝ → HorizontalNormalCrossingCoord ℝ := fun t ↦ prechart (x t)
  let s : ℝ → SixNodeQuadraticGcdPositiveCrossedKSource := fun t ↦
    sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm (q t)
  have hlineT : Tendsto line (nhds 0) (nhds 0) := by
    have hc : ContinuousAt line 0 := by
      dsimp only [line]
      fun_prop
    have hzero : line 0 = 0 := by rfl
    rw [← hzero]
    exact hc.tendsto
  have hxT : Tendsto x (nhds 0) (nhds 0) := by
    have h := data.inverse_contDiffAt.continuousAt.tendsto.comp hlineT
    change Tendsto x (nhds 0) (nhds (data.inverse 0)) at h
    rw [data.inverse_base] at h
    exact h
  have hqT : Tendsto q (nhds 0) (nhds 0) := by
    have h := (d.positiveHorizontalPreChart_contDiffAt_eight
      hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed).continuousAt.tendsto.comp hxT
    change Tendsto q (nhds 0) (nhds (prechart 0)) at h
    rw [show prechart 0 = 0 by
      simpa only [prechart] using d.positiveHorizontalPreChart_zero
        hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed] at h
    exact h
  have hsT : Tendsto s (nhds 0) (nhds 0) := by
    change Tendsto (sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm ∘ q)
      (nhds 0) (nhds 0)
    simpa only [map_zero] using
      sixNodePositiveQuadraticGcdHorizontalCoordEquiv.symm.continuous.continuousAt.tendsto.comp hqT
  have hchart := hlineT.eventually data.chart_inverse
  have hleft := hxT.eventually
    (d.eventually_positiveHorizontalPreInverse_preChart
      hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed)
  have hstateRaw := hsT.eventually
    (d.eventually_positivePKCoordinateMap_positiveCrossedKProbabilityTangentChart
      hlam hbase hsum hfixed)
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase).ne'
  have hnextPos := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hbase hfixed
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have henergyNext :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hnextPos).ne'
  have hregular := hxT.eventually
    (eventually_sixNodeProbabilityAffineChart_regular_denominators
      hdet henergy hdetNext henergyNext)
  have haddT : Tendsto (fun t : ℝ ↦ t + t) (nhds 0) (nhds 0) := by
    simpa only [zero_add] using
      (show ContinuousAt (fun t : ℝ ↦ t + t) 0 by fun_prop).tendsto
  have hmorse := haddT.eventually (d.eventually_root_morse_level 0)
  filter_upwards [hchart, hleft, hstateRaw, hregular, hmorse] with
      t hchart hleft hstate hregular hmorse
  have hstate' : sixNodePositivePKCoordinateMap lam base (x t) =
      d.positiveCrossedKStateMap (s t) := by
    change sixNodePositivePKCoordinateMap lam base (preinverse (q t)) =
      d.positiveCrossedKStateMap (s t) at hstate
    have hxleft : preinverse (q t) = x t := by
      simpa only [preinverse, q, prechart] using hleft
    rw [hxleft] at hstate
    exact hstate
  apply d.positiveUpper_diagonal_scaled_crossing_pointwise
    hr₀r₁ hr₀a hr₁a hlam hbase hsum hfixed hPzero hKbase hrs
      (x := x t) (t := t)
  · simpa only [x, line, prechart] using hchart
  · simpa only [q, s, prechart] using hstate'
  · simpa only [x] using hregular
  · simpa only using hmorse




end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
