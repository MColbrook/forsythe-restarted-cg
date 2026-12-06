module

public import ProofProject.SixNodeMovingFixedSheet
public import ProofProject.SixNodeMovingRootCanonicalBarrier

@[expose] public section


/-!
# Recentring the moving six-node fixed sheet

This module relates the original clean factor chart to the normal chart
centred at the fixed-sheet point obtained by deleting the affine-normal
coordinates.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology BigOperators

/-- The two inverse-function-theorem presentations used by the local-factor
and actual-return developments select the same local inverse. -/
theorem sixNodeActualFactorCoordinateLocalInverse_eq_localFactorInverse
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    sixNodeActualFactorCoordinateLocalInverse
        hlam hw hsum hfixed hcoprime =
      sixNodeLocalFactorCoordinateInverse_of_cleanFixedSheet
        hlam hw hsum hfixed hcoprime := by
  rfl

/-- The monic quadratic retained by a factor-coordinate point. -/
def sixNodeFactorCoordinateQuadratic
    (x : SixNodeFactorCoordinateSpace) : Polynomial ℝ :=
  sixNodeRecoveredQuadratic x.2.1

/-- The affine normal represented by a factor-coordinate point. -/
def sixNodeFactorCoordinateNormal
    (x : SixNodeFactorCoordinateSpace) : Polynomial ℝ :=
  sixNodeAffinePolynomialOfCoefficients x.2.2

theorem sixNodeFactorCoordinateNormal_natDegree_le_one
    (x : SixNodeFactorCoordinateSpace) :
    (sixNodeFactorCoordinateNormal x).natDegree ≤ 1 := by
  unfold sixNodeFactorCoordinateNormal sixNodeAffinePolynomialOfCoefficients
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      Polynomial.natDegree_X_le
  · simp

theorem sixNodeFactorCoordinateNormal_coefficients
    (x : SixNodeFactorCoordinateSpace) :
    (fun j : Fin 2 ↦
      (sixNodeFactorCoordinateNormal x).coeff (j : ℕ)) = x.2.2 := by
  funext j
  fin_cases j <;>
    simp [sixNodeFactorCoordinateNormal,
      sixNodeAffinePolynomialOfCoefficients]

/-- If a weight realizes the fixed-base coordinates of `x`, its recovered
quadratic is the monic quadratic retained by `x`. -/
theorem sixNodeExplicitRecoveredQuadratic_eq_factorCoordinateQuadratic
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (x : SixNodeFactorCoordinateSpace)
    (hbaseCoordinates :
      sixNodeExplicitFactorCoordinates lam baseWeight =
        sixNodeFactorCoordinateFixedBase x) :
    sixNodeExplicitRecoveredQuadratic lam baseWeight =
      sixNodeFactorCoordinateQuadratic x := by
  have hcoeff := congrArg
    (fun c : SixNodeFactorCoordinateSpace ↦ c.2.1) hbaseCoordinates
  have hcoeff' : sixNodeExplicitRecoveredQuadraticCoefficients
      lam baseWeight = x.2.1 := by
    change sixNodeExplicitRecoveredQuadraticCoefficients
      lam baseWeight = x.2.1 at hcoeff
    exact hcoeff
  unfold sixNodeFactorCoordinateQuadratic
  apply Polynomial.funext
  intro t
  rw [monicQuadratic_eval_eq_coefficients
      (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
        hlam hbasePos),
    monicQuadratic_eval_eq_coefficients
      (sixNodeRecoveredQuadratic_isMonicOfDegree x.2.1)]
  have hzero := congrFun hcoeff' (0 : Fin 2)
  have hone := congrFun hcoeff' (1 : Fin 2)
  change
    (sixNodeExplicitRecoveredQuadratic lam baseWeight).coeff 0 = x.2.1 0
      at hzero
  change
    (sixNodeExplicitRecoveredQuadratic lam baseWeight).coeff 1 = x.2.1 1
      at hone
  rw [hzero, hone]
  simp [sixNodeRecoveredQuadratic]

/-- Exact coordinate recentering: the point `x` is the root-value normal
fibre over any realization of its fixed-base coordinates, with root values
obtained by evaluating its stored affine normal. -/
theorem sixNodeRootValueNormalFibre_recenter_coordinates
    (lam baseWeight : Fin 6 → ℝ) (x : SixNodeFactorCoordinateSpace)
    {rho sigma : ℝ} (hrs : rho < sigma)
    (hbaseCoordinates :
      sixNodeExplicitFactorCoordinates lam baseWeight =
        sixNodeFactorCoordinateFixedBase x) :
    let U := sixNodeFactorCoordinateNormal x
    sixNodeRootValueNormalFibre lam baseWeight rho sigma
        ![U.eval rho, U.eval sigma] = x := by
  dsimp only
  unfold sixNodeRootValueNormalFibre
  rw [sixNodeRootValueCoordinateDirection_apply,
    sixNodeAffineFromRootValues_evals_eq hrs.ne
      (sixNodeFactorCoordinateNormal_natDegree_le_one x)]
  rw [hbaseCoordinates]
  apply Prod.ext
  · simp [sixNodeFactorCoordinateFixedBase,
      sixNodePureNormalCoordinateDirection]
  · apply Prod.ext
    · simp [sixNodeFactorCoordinateFixedBase,
        sixNodePureNormalCoordinateDirection]
    · change (0 : Fin 2 → ℝ) +
          (fun j : Fin 2 ↦
            (sixNodeFactorCoordinateNormal x).coeff (j : ℕ)) = x.2.2
      rw [zero_add, sixNodeFactorCoordinateNormal_coefficients]

/-- The probability-tangent vector joining two normalized weights. -/
def sixNodeProbabilityTangentBetween
    (v baseWeight : Fin 6 → ℝ)
    (hvSum : ∑ i : Fin 6, v i = 1)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1) :
    SixNodeProbabilityTangent :=
  ⟨v - baseWeight, by
    change ∑ i : Fin 6, (v i - baseWeight i) = 0
    rw [Finset.sum_sub_distrib, hvSum, hbaseSum, sub_self]⟩

@[simp]
theorem sixNodeTangentWeight_probabilityTangentBetween
    (v baseWeight : Fin 6 → ℝ)
    (hvSum : ∑ i : Fin 6, v i = 1)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1) :
    sixNodeTangentWeight baseWeight
      (sixNodeProbabilityTangentBetween
        v baseWeight hvSum hbaseSum) = v := by
  funext i
  simp [sixNodeTangentWeight, sixNodeProbabilityTangentBetween]

/-- Exact overlap criterion for two clean local charts.  Membership of the
between-weight tangent in the recentered chart source is the precise local
inverse overlap condition: under it, the recentered inverse reconstructs
the already given normalized weight with the same explicit coordinates. -/
theorem sixNodeActualCoordinateWeight_eq_of_recenter_source
    {lam baseWeight v : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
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
    (hoverlap : sixNodeProbabilityTangentBetween
        v baseWeight hvSum hbaseSum ∈
      (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).source) :
    sixNodeActualCoordinateWeight
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime x = v := by
  let z := sixNodeProbabilityTangentBetween
    v baseWeight hvSum hbaseSum
  have hchart : sixNodeLocalFactorCoordinateMap lam baseWeight z = x := by
    unfold sixNodeLocalFactorCoordinateMap
    rw [show sixNodeProbabilityAffineChart baseWeight z = v by
      funext i
      simp [sixNodeProbabilityAffineChart, z,
        sixNodeProbabilityTangentBetween]]
    exact hvCoordinates
  have hinv := sixNodeLocalFactorCoordinateInverse_left_inv
    hlam hbasePos hbaseSum hbaseFixed hbaseCoprime hoverlap
  rw [hchart] at hinv
  unfold sixNodeActualCoordinateWeight
  rw [sixNodeActualFactorCoordinateLocalInverse_eq_localFactorInverse
    hlam hbasePos hbaseSum hbaseFixed hbaseCoprime, hinv]
  exact sixNodeTangentWeight_probabilityTangentBetween
    v baseWeight hvSum hbaseSum

/-- Moving-sheet normal form in the pointwise inverse-function charts.  Besides identifying the retained quadratic at the
recentered fixed weight, it reconstructs `v` from the root values of the
stored affine normal.  The sole chart-overlap input is explicit source
membership of the tangent joining `baseWeight` to `v`. -/
theorem sixNodeActualCoordinateWeight_rootValue_recenter_eq_of_source
    {lam baseWeight v : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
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
    {rho sigma : ℝ} (hrs : rho < sigma)
    (hK : sixNodeFactorCoordinateQuadratic x =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hoverlap : sixNodeProbabilityTangentBetween
        v baseWeight hvSum hbaseSum ∈
      (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).source) :
    let U := sixNodeFactorCoordinateNormal x
    sixNodeExplicitRecoveredQuadratic lam baseWeight =
        (Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma) ∧
      sixNodeActualCoordinateWeight
          hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
          (sixNodeRootValueNormalFibre lam baseWeight rho sigma
            ![U.eval rho, U.eval sigma]) = v := by
  dsimp only
  have hbaseK :=
    sixNodeExplicitRecoveredQuadratic_eq_factorCoordinateQuadratic
      hlam hbasePos x hbaseCoordinates
  have hfibre := sixNodeRootValueNormalFibre_recenter_coordinates
    lam baseWeight x hrs hbaseCoordinates
  constructor
  · exact hbaseK.trans hK
  · rw [hfibre]
    exact sixNodeActualCoordinateWeight_eq_of_recenter_source
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime hvSum x
        hvCoordinates hoverlap

/-- Moving-lower-root normal read directly from an actual weight and its
two-block returned weight, independently of a chosen local inverse. -/
noncomputable def sixNodeActualWeightMovingLowerRootNormalReturn
    (lam v : Fin 6 → ℝ) : ℝ :=
  let returned := sixNodeExplicitFactorCoordinates lam
    (threeStepWeightReturn lam v)
  sixNodeAffineCoefficientEval
    (sixNodeLowerRootOfCoefficients returned.2.1) returned.2.2

/-- Moving-upper-root normal read directly from the returned actual weight. -/
noncomputable def sixNodeActualWeightMovingUpperRootNormalReturn
    (lam v : Fin 6 → ℝ) : ℝ :=
  let returned := sixNodeExplicitFactorCoordinates lam
    (threeStepWeightReturn lam v)
  sixNodeAffineCoefficientEval
    (sixNodeUpperRootOfCoefficients returned.2.1) returned.2.2

/-- Once a recentered root-value fibre reconstructs the actual weight `v`,
the chart-defined lower moving-root normal is exactly the intrinsic value
read from the actual two-block returned weight. -/
theorem sixNodeActualMovingLowerRootNormalReturn_eq_weight
    {lam baseWeight v : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ)
    (hreconstruct : sixNodeActualCoordinateWeight
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
          (sixNodeRootValueNormalFibre
            lam baseWeight rho sigma z) = v) :
    sixNodeActualMovingLowerRootNormalReturn
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime rho sigma z =
      sixNodeActualWeightMovingLowerRootNormalReturn lam v := by
  unfold sixNodeActualMovingLowerRootNormalReturn
  unfold sixNodeActualReturnedLowerRoot
  unfold sixNodeActualReturnedQuadraticCoefficients
  unfold sixNodeActualReturnedNormalCoefficients
  unfold sixNodeActualFactorCoordinateReturn
  unfold sixNodeActualWeightMovingLowerRootNormalReturn
  rw [hreconstruct]

/-- The analogous exact identification for the upper moving root. -/
theorem sixNodeActualMovingUpperRootNormalReturn_eq_weight
    {lam baseWeight v : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ)
    (hreconstruct : sixNodeActualCoordinateWeight
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
          (sixNodeRootValueNormalFibre
            lam baseWeight rho sigma z) = v) :
    sixNodeActualMovingUpperRootNormalReturn
        hlam hbasePos hbaseSum hbaseFixed hbaseCoprime rho sigma z =
      sixNodeActualWeightMovingUpperRootNormalReturn lam v := by
  unfold sixNodeActualMovingUpperRootNormalReturn
  unfold sixNodeActualReturnedUpperRoot
  unfold sixNodeActualReturnedQuadraticCoefficients
  unfold sixNodeActualReturnedNormalCoefficients
  unfold sixNodeActualFactorCoordinateReturn
  unfold sixNodeActualWeightMovingUpperRootNormalReturn
  rw [hreconstruct]

/-- The unconditional canonical joint barrier, transferred to a weight
given by actual nearby factor coordinates.  No differential hypotheses
remain.  The explicit recentered-chart source membership is exactly the
pointwise overlap condition needed to identify the two local inverses. -/
theorem exists_sixNodeActualWeightMovingRootNormalReturn_joint_nonneg_barrier_of_recenter_source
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
        hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime).source) :
    let U := sixNodeFactorCoordinateNormal x
    ∃ delta : ℝ, 0 < delta ∧
      (|U.eval rho| < delta → |U.eval sigma| < delta →
        (0 ≤ U.eval rho →
            0 ≤ sixNodeActualWeightMovingLowerRootNormalReturn lam v) ∧
          (0 ≤ U.eval sigma →
            0 ≤ sixNodeActualWeightMovingUpperRootNormalReturn lam v)) := by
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
        (Polynomial.X - Polynomial.C sigma) := by
    exact hrecenter.1
  have hreconstruct : sixNodeActualCoordinateWeight
      hord.injective hbasePos hbaseSum hbaseFixed hbaseCoprime
        (sixNodeRootValueNormalFibre
          lam baseWeight rho sigma z) = v := by
    simpa [U, z] using hrecenter.2
  obtain ⟨delta, hdelta, hbarrier⟩ :=
    exists_sixNodeActualMovingRootNormalReturn_joint_nonneg_barrier
      hord hbasePos hbaseSum hbaseFixed hbaseCoprime
        hbaseK hrho hsigma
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

/-- All algebraic and positivity data used by the recentering construction
hold simultaneously near the base point in the original factor chart.  The
separate coprimality and cross-chart source-membership conditions are not
asserted here. -/
theorem eventually_sixNodeActualCoordinate_recenter_data
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      let v := sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime x
      let baseWeight := sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeFactorCoordinateFixedBase x)
      sixNodeExplicitFactorCoordinates lam v = x ∧
        sixNodeExplicitFactorCoordinates lam baseWeight =
          sixNodeFactorCoordinateFixedBase x ∧
        (∀ i, 0 < baseWeight i) ∧
        (∑ i : Fin 6, baseWeight i = 1) ∧
        sixNodeCanonicalCubic lam baseWeight *
              sixNodeCanonicalCubic lam
                (threeStepWeightMap lam baseWeight) =
          sixNodeNodalPolynomial lam +
            Polynomial.C (threeStepWeightEnergy lam baseWeight) := by
  let a := sixNodeExplicitFactorCoordinates lam w
  have hbaseA : sixNodeFactorCoordinateFixedBase a = a := by
    simpa [a] using sixNodeFactorCoordinateFixedBase_explicit_fixedSheet
      hlam hw hfixed
  have hbaseTendsto : Tendsto sixNodeFactorCoordinateFixedBase
      (nhds a) (nhds a) := by
    have h : ContinuousAt sixNodeFactorCoordinateFixedBase a :=
      continuous_sixNodeFactorCoordinateFixedBase.continuousAt
    change Tendsto sixNodeFactorCoordinateFixedBase (nhds a)
      (nhds (sixNodeFactorCoordinateFixedBase a)) at h
    simpa [hbaseA] using h
  have hright :=
    eventually_sixNodeExplicitFactorCoordinates_actualCoordinateWeight
      hlam hw hsum hfixed hcoprime
  have hrightBase := hbaseTendsto.eventually hright
  have hfixedData :=
    eventually_sixNodeActualCoordinateFixedBase_fixedSheet
      hlam hw hsum hfixed hcoprime
  filter_upwards [hright, hrightBase, hfixedData] with x hx hxBase hdata
  dsimp only
  exact ⟨hx, hxBase, hdata⟩

end

end ProofProject
