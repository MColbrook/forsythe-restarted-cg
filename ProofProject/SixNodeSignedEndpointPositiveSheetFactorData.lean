module

public import ProofProject.SixNodeSignedEndpointMovingNormalPrimaryJet

@[expose] public section


/-!
# Factor data on the positive zero-normal sheet

This is the geometric part common to both primary-jet calculations.  A
zero moving normal forces the affine factor normal to vanish; regularity
then puts the reconstructed weight on the canonical fixed sheet and the
two chart roots factor its recovered monic quadratic exactly.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

/-- Regularity, fixed-sheet incidence, and exact root factorization on the
positive zero-normal sheet. -/
theorem eventually_sixNodeSignedEndpointMovingNormal_positiveSheet_factorData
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
    let W := fun t ↦ sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv t)
    let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv (movingInv t)
    let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv (movingInv t)
    ∀ᶠ t in nhds target₀, t.2.2 = 0 → (∀ i, 0 < W t i) →
      ((finiteMomentGram 3 lam (W t)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W t) ≠ 0 ∧
        (finiteMomentGram 3 lam
          (threeStepWeightMap lam (W t))).det ≠ 0 ∧
        threeStepWeightEnergy lam
          (threeStepWeightMap lam (W t)) ≠ 0) ∧
      lower t < upper t ∧
      sixNodeCanonicalCubic lam (W t) *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam (W t)) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam (W t)) ∧
      sixNodeExplicitRecoveredQuadratic lam (W t) =
        (Polynomial.X - Polynomial.C (lower t)) *
          (Polynomial.X - Polynomial.C (upper t)) := by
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
  let chart := fun t ↦ ((source t).2, (source t).1)
  let W := fun t ↦ sixNodeSignedEndpointWeight
    base gamma beta pivot (chart t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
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
  have hinvSmoothRaw : ContDiffAt ℝ ⊤ inv target₀ :=
    contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinvSmooth : ContDiffAt ℝ ⊤ inv (movingInv target₀) := by
    rw [hmoving₀]
    exact hinvSmoothRaw
  have hsourceSmooth : ContDiffAt ℝ ⊤ source target₀ :=
    hinvSmooth.comp target₀ hmovingSmooth
  have hsource₀ : source target₀ = 0 := by
    simp [source, hmoving₀, hinv₀]
  have hchartSmooth : ContDiffAt ℝ ⊤ chart target₀ := by
    have hreorder : ContDiff ℝ ⊤
        (fun s : SixNodeSignedEndpointParameterizedSource gamma beta ↦
          ((s.2, s.1) : SixNodeSignedEndpointWeightChartSpace gamma beta)) := by
      fun_prop
    exact hreorder.contDiffAt.comp target₀ hsourceSmooth
  have hchart₀ : chart target₀ =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    change ((source target₀).2, (source target₀).1) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta
    rw [hsource₀]
    rfl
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
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (chart target₀) = lam gamma
    rw [hchart₀]
    exact sixNodeLowerRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hupper₀ : upper target₀ = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (chart target₀) = lam beta
    rw [hchart₀]
    exact sixNodeUpperRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hrootOrder : ∀ᶠ t in nhds target₀, lower t < upper t := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper target₀ - lower target₀ := by
      rw [hupper₀, hlower₀]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with t ht
    change 0 < upper t - lower t at ht
    exact sub_pos.mp ht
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
  filter_upwards [hregular, hnormal, hrootOrder] with t hreg hnorm hord
  intro htNormal hwpos
  let w := W t
  let rho := lower t
  let sigma := upper t
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let U := sixNodeExplicitFactorNormal lam w
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUrho : U.eval rho = 0 := by
    simpa [U, w, rho, W, chart, source,
      sixNodeSignedEndpointTargetCurrentFactorNormal,
      sixNodeSignedEndpointTargetWeight] using
        hnorm.1.trans (congrFun htNormal 0)
  have hUsigma : U.eval sigma = 0 := by
    simpa [U, w, sigma, W, chart, source,
      sixNodeSignedEndpointTargetCurrentFactorNormal,
      sixNodeSignedEndpointTargetWeight] using
        hnorm.2.trans (congrFun htNormal 1)
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (ne_of_lt hord) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (chart t)
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma) := by
    have hlowerDef : rho = sixNodeLowerRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    have hupperDef : sigma = sixNodeUpperRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    rw [hlowerDef, hupperDef]
    exact monicQuadratic_eq_factored_formula_roots hKmonic hord
  exact ⟨hreg, hord, hfixedW, hKroots⟩

end

end ProofProject
