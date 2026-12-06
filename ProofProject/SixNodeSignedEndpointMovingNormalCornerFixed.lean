module

public import ProofProject.SixNodeSignedEndpointMovingNormalDeltaSymmetry
public import ProofProject.SixNodeBoundaryNormalFixedSheet

@[expose] public section


/-!
# Exact fixedness of the zero moving-normal corner

When both moving-root evaluations of the affine factor normal vanish, the
normal polynomial itself vanishes.  Boundary-regular algebra then puts the
reconstructed weight on the exact six-node fixed sheet, so both labelled
root increments are zero.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

set_option maxHeartbeats 3000000

/-- Both moving-normal root increments vanish identically on the local
zero-normal corner. -/
theorem eventually_sixNodeSignedEndpointMovingNormalRootIncrements_eq_zero_of_normal_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      deltaRho t = 0 ∧ deltaSigma t = 0 := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let source := fun t ↦ inv (movingInv t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  have hinv₀ : inv target₀ = 0 :=
    sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hmoving₀ : movingInv target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingSmooth : ContDiffAt ℝ ⊤ movingInv target₀ :=
    contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingT : Tendsto movingInv (nhds target₀) (nhds target₀) := by
    simpa only [hmoving₀] using hmovingSmooth.continuousAt.tendsto
  have hregularRaw :=
    eventually_sixNodeSignedEndpointTargetWeight_regular_denominators
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hregular := hmovingT.eventually hregularRaw
  have hnormal :=
    eventually_sixNodeSignedEndpointMovingNormalInverse_currentFactorNormal_evals_eq
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hlowerOuter := contDiffAt_sixNodeSignedEndpointTargetCurrentLowerRoot
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hupperOuter := contDiffAt_sixNodeSignedEndpointTargetCurrentUpperRoot
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower target₀ := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointTargetCurrentLowerRoot
          lam base gamma beta pivot inv) (movingInv target₀) := by
      rw [hmoving₀]
      exact hlowerOuter
    exact houter.comp target₀ hmovingSmooth
  have hupperSmooth : ContDiffAt ℝ ⊤ upper target₀ := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointTargetCurrentUpperRoot
          lam base gamma beta pivot inv) (movingInv target₀) := by
      rw [hmoving₀]
      exact hupperOuter
    exact houter.comp target₀ hmovingSmooth
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hlower₀ : lower target₀ = lam gamma := by
    have hraw : sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta) =
        lam gamma := by
      exact sixNodeLowerRootOfCoefficients_eq
        hcoeffZero hcoeffOne horder
    have harg :
        ((inv (movingInv target₀)).2, (inv (movingInv target₀)).1) =
          sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      rw [hmoving₀, hinv₀]
      rfl
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot
        ((inv (movingInv target₀)).2, (inv (movingInv target₀)).1) =
      lam gamma
    rw [harg]
    exact hraw
  have hupper₀ : upper target₀ = lam beta := by
    have hraw : sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot
          (sixNodeSignedEndpointWeightChartOrigin gamma beta) =
        lam beta := by
      exact sixNodeUpperRootOfCoefficients_eq
        hcoeffZero hcoeffOne horder
    have harg :
        ((inv (movingInv target₀)).2, (inv (movingInv target₀)).1) =
          sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      rw [hmoving₀, hinv₀]
      rfl
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot
        ((inv (movingInv target₀)).2, (inv (movingInv target₀)).1) =
      lam beta
    rw [harg]
    exact hraw
  have hgapCont : ContinuousAt (fun t ↦ upper t - lower t) target₀ :=
    hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
  have hgap₀ : upper target₀ - lower target₀ =
      lam beta - lam gamma := by rw [hupper₀, hlower₀]
  have hrootOrder : ∀ᶠ t in nhds target₀, lower t < upper t := by
    have hpos : 0 < upper target₀ - lower target₀ := by
      rw [hgap₀]
      exact sub_pos.mpr horder
    have hevent : ∀ᶠ t in nhds target₀, 0 < upper t - lower t :=
      hgapCont (eventually_gt_nhds hpos)
    filter_upwards [hevent] with t ht
    linarith
  filter_upwards [hregular, hnormal, hrootOrder] with t hreg hnorm hord
  intro htNormal
  let s := source t
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (s.2, s.1)
  let U := sixNodeExplicitFactorNormal lam w
  have hs : s = inv (movingInv t) := rfl
  have hw : w = sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv t) := by
    rfl
  have hdegree : U.natDegree ≤ 1 := by
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hnormalLower : U.eval (lower t) = 0 := by
    have hz := congrFun htNormal 0
    simpa [U, w, lower, source,
      sixNodeSignedEndpointTargetCurrentFactorNormal,
      sixNodeSignedEndpointTargetWeight] using hnorm.1.trans hz
  have hnormalUpper : U.eval (upper t) = 0 := by
    have hz := congrFun htNormal 1
    simpa [U, w, upper, source,
      sixNodeSignedEndpointTargetCurrentFactorNormal,
      sixNodeSignedEndpointTargetWeight] using hnorm.2.trans hz
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (ne_of_lt hord) hnormalLower hnormalUpper
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (s.2, s.1)
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  constructor
  · change sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot (s.2, s.1) = 0
    simp [sixNodeSignedEndpointLowerRootIncrement,
      sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients, w, hreturn]
  · change sixNodeSignedEndpointUpperRootIncrement
      lam base gamma beta pivot (s.2, s.1) = 0
    simp [sixNodeSignedEndpointUpperRootIncrement,
      sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients, w, hreturn]

end

end ProofProject
