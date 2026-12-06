module

public import ProofProject.SixNodeSignedEndpointMovingNormalOppositeJet
public import ProofProject.SixNodeWeightRootIncrementExactShear

@[expose] public section


/-!
# Primary-normal first jets in the signed endpoint chart

The moving-normal coordinates record the affine factor normal at the two
current quadratic roots. This file computes the two diagonal first jets
of the actual two-block root return on the positive zero-normal sheet. In
the primary coordinate, the incoming affine normal has derivative exactly
one, so the quadratic shear gives the exact rootwise coefficient.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

/-- On the positive part of the zero-normal fixed sheet, the two primary
normal derivatives are the exact rootwise shear coefficients. -/
theorem eventually_sixNodeSignedEndpointMovingNormalRootIncrements_primary_fderiv_exact_of_positive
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
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    let dRho : SixNodeSignedEndpointParameterizedTarget :=
      ((0, 0), (0, ![1, 0]))
    let dSigma : SixNodeSignedEndpointParameterizedTarget :=
      ((0, 0), (0, ![0, 1]))
    ∀ᶠ t in nhds target₀, t.2.2 = 0 → (∀ i, 0 < W t i) →
      (fderiv ℝ deltaRho t) dRho =
          (((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
              (sixNodeNodalPolynomial lam).eval (lower t)) /
            (upper t - lower t)) ∧
        (fderiv ℝ deltaSigma t) dSigma =
          (((-(2 : ℝ) / threeStepWeightEnergy lam (W t)) *
              (sixNodeNodalPolynomial lam).eval (upper t)) /
            (lower t - upper t)) := by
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
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  let dRho : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![1, 0]))
  let dSigma : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![0, 1]))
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
  have hWSmooth : ContDiffAt ℝ ⊤ W target₀ :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp target₀ hchartSmooth
  have hW₀ : W target₀ = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (chart target₀) = base
    rw [hchart₀]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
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
  have hdeltaRhoSmooth : ContDiffAt ℝ ⊤ deltaRho target₀ := by
    have houter := contDiffAt_sixNodeSignedEndpointLowerRootIncrement
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta
    have houterAt : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointLowerRootIncrement
          lam base gamma beta pivot) (chart target₀) := by
      rw [hchart₀]
      exact houter
    change ContDiffAt ℝ ⊤
      (fun t ↦ sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot (chart t)) target₀
    exact houterAt.comp target₀ hchartSmooth
  have hdeltaSigmaSmooth : ContDiffAt ℝ ⊤ deltaSigma target₀ := by
    have houter := contDiffAt_sixNodeSignedEndpointUpperRootIncrement
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta
    have houterAt : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointUpperRootIncrement
          lam base gamma beta pivot) (chart target₀) := by
      rw [hchart₀]
      exact houter
    change ContDiffAt ℝ ⊤
      (fun t ↦ sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot (chart t)) target₀
    exact houterAt.comp target₀ hchartSmooth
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
  have hWlocal : ∀ᶠ t in nhds target₀, ContDiffAt ℝ 1 W t :=
    (hWSmooth.of_le (by simp)).eventually (by simp)
  have hlowerLocal : ∀ᶠ t in nhds target₀, ContDiffAt ℝ 1 lower t :=
    (hlowerSmooth.of_le (by simp)).eventually (by simp)
  have hupperLocal : ∀ᶠ t in nhds target₀, ContDiffAt ℝ 1 upper t :=
    (hupperSmooth.of_le (by simp)).eventually (by simp)
  have hdeltaRhoLocal : ∀ᶠ t in nhds target₀,
      ContDiffAt ℝ 2 deltaRho t :=
    (hdeltaRhoSmooth.of_le (by simp)).eventually (by simp)
  have hdeltaSigmaLocal : ∀ᶠ t in nhds target₀,
      ContDiffAt ℝ 2 deltaSigma t :=
    (hdeltaSigmaSmooth.of_le (by simp)).eventually (by simp)
  have hall : ∀ᶠ t in nhds target₀,
      ((finiteMomentGram 3 lam (W t)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W t) ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam (W t))).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam (W t)) ≠ 0) ∧
      ((sixNodeExplicitFactorNormal lam (W t)).eval (lower t) = t.2.2 0 ∧
        (sixNodeExplicitFactorNormal lam (W t)).eval (upper t) = t.2.2 1) ∧
      lower t < upper t ∧ ContDiffAt ℝ 1 W t ∧
      ContDiffAt ℝ 1 lower t ∧ ContDiffAt ℝ 1 upper t ∧
      ContDiffAt ℝ 2 deltaRho t ∧ ContDiffAt ℝ 2 deltaSigma t := by
    filter_upwards [hregular, hnormal, hrootOrder, hWlocal, hlowerLocal,
      hupperLocal, hdeltaRhoLocal, hdeltaSigmaLocal] with
      t hreg hnorm hord hWt hlt hut hdr hds
    exact ⟨hreg, hnorm, hord, hWt, hlt, hut, hdr, hds⟩
  rcases mem_nhds_iff.1 hall with ⟨V, hVsub, hVopen, htargetV⟩
  filter_upwards [hVopen.mem_nhds htargetV] with t htV
  intro htNormal hwpos
  obtain ⟨hreg, hnorm, hord, hWt, hlt, hut, hdr, hds⟩ := hVsub htV
  let w := W t
  let rho := lower t
  let sigma := upper t
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let U := sixNodeExplicitFactorNormal lam w
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUrho : U.eval rho = 0 := by
    simpa [U, w, rho] using hnorm.1.trans (congrFun htNormal 0)
  have hUsigma : U.eval sigma = 0 := by
    simpa [U, w, sigma] using hnorm.2.trans (congrFun htNormal 1)
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (ne_of_lt hord) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (chart t)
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
  have hcoeffDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hreg.1 hreg.2.1 hreg.2.2.1 j).differentiableAt (by simp)
  have hrootIncrementDiff :=
    differentiableAt_sixNodeWeightRootIncrements_of_positive_fixedSheet
      hlam hwpos hfixedW hKroots hord
  constructor
  · let line := sixNodeCoordinateLine t dRho
    let z := (fderiv ℝ W t) dRho
    have hline : HasDerivAt line dRho 0 :=
      hasDerivAt_sixNodeCoordinateLine t dRho
    have hline₀ : line 0 = t := by simp [line, sixNodeCoordinateLine]
    have hlineV : ∀ᶠ s in nhds (0 : ℝ), line s ∈ V :=
      hline.continuousAt (hVopen.mem_nhds (hline₀.symm ▸ htV))
    have hWline : HasDerivAt (fun s ↦ W (line s)) z 0 := by
      exact (hWt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
    have hlowerLine : HasDerivAt (fun s ↦ lower (line s))
        ((fderiv ℝ lower t) dRho) 0 :=
      (hlt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
    have haffine : ∀ᶠ s in nhds (0 : ℝ),
        (sixNodeExplicitFactorNormal lam (W (line s))).natDegree ≤ 1 := by
      filter_upwards [hlineV] with s hs
      have hsreg := (hVsub hs).1
      exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hsreg.1 hsreg.2.1 hsreg.2.2.1 hsreg.2.2.2
    have hWline₀ : W (line 0) = w := by rw [hline₀]
    have hlowerLine₀ : lower (line 0) = rho := by rw [hline₀]
    have hmove :=
      hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
        hWline hWline₀ hlowerLine hlowerLine₀ hUzero haffine hcoeffDiff
    have heqId :
        (fun s ↦ (sixNodeExplicitFactorNormal lam (W (line s))).eval
          (lower (line s))) =ᶠ[nhds 0] (fun s : ℝ ↦ s) := by
      filter_upwards [hlineV] with s hs
      have hsnormal := (hVsub hs).2.1.1
      rw [hsnormal]
      have hz := congrFun htNormal 0
      simp [line, sixNodeCoordinateLine, dRho, hz]
    have hid : HasDerivAt
        (fun s ↦ (sixNodeExplicitFactorNormal lam (W (line s))).eval
          (lower (line s))) 1 0 :=
      (hasDerivAt_id (x := (0 : ℝ))).congr_of_eventuallyEq heqId
    have huEval : (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w z).eval rho = 1 := by
      exact hmove.unique hid
    let deltaWeight : (Fin 6 → ℝ) → ℝ := fun v ↦
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam v)) -
        sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
    have hweightJetRaw :=
      fderiv_sixNodeWeightLowerRootIncrement_apply_exact
        (w := w) (z := z) (rho := rho) (sigma := sigma)
        hlam hwpos hfixedW hKroots hord
    have hweightJet : (fderiv ℝ deltaWeight w) z =
        (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
            (sixNodeNodalPolynomial lam).eval rho) / (sigma - rho)) := by
      calc
        (fderiv ℝ deltaWeight w) z =
            (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
                (sixNodeNodalPolynomial lam).eval rho *
                (sixNodeAffinePolynomialDirectionalVariation
                  (sixNodeExplicitFactorNormal lam) w z).eval rho) /
              (sigma - rho)) := by
          simpa only [deltaWeight] using hweightJetRaw
        _ = _ := by rw [huEval, mul_one]
    have hfun : deltaRho = deltaWeight ∘ W := by rfl
    change (fderiv ℝ deltaRho t) dRho =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho) / (sigma - rho))
    rw [hfun, fderiv_comp t hrootIncrementDiff.1
      (hWt.differentiableAt (by norm_num))]
    simpa [deltaWeight, z, W, chart, source,
      sixNodeSignedEndpointTargetWeight] using hweightJet
  · let line := sixNodeCoordinateLine t dSigma
    let z := (fderiv ℝ W t) dSigma
    have hline : HasDerivAt line dSigma 0 :=
      hasDerivAt_sixNodeCoordinateLine t dSigma
    have hline₀ : line 0 = t := by simp [line, sixNodeCoordinateLine]
    have hlineV : ∀ᶠ s in nhds (0 : ℝ), line s ∈ V :=
      hline.continuousAt (hVopen.mem_nhds (hline₀.symm ▸ htV))
    have hWline : HasDerivAt (fun s ↦ W (line s)) z 0 :=
      (hWt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
    have hupperLine : HasDerivAt (fun s ↦ upper (line s))
        ((fderiv ℝ upper t) dSigma) 0 :=
      (hut.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
    have haffine : ∀ᶠ s in nhds (0 : ℝ),
        (sixNodeExplicitFactorNormal lam (W (line s))).natDegree ≤ 1 := by
      filter_upwards [hlineV] with s hs
      have hsreg := (hVsub hs).1
      exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hsreg.1 hsreg.2.1 hsreg.2.2.1 hsreg.2.2.2
    have hWline₀ : W (line 0) = w := by rw [hline₀]
    have hupperLine₀ : upper (line 0) = sigma := by rw [hline₀]
    have hmove :=
      hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
        hWline hWline₀ hupperLine hupperLine₀ hUzero haffine hcoeffDiff
    have heqId :
        (fun s ↦ (sixNodeExplicitFactorNormal lam (W (line s))).eval
          (upper (line s))) =ᶠ[nhds 0] (fun s : ℝ ↦ s) := by
      filter_upwards [hlineV] with s hs
      have hsnormal := (hVsub hs).2.1.2
      rw [hsnormal]
      have hz := congrFun htNormal 1
      simp [line, sixNodeCoordinateLine, dSigma, hz]
    have hid : HasDerivAt
        (fun s ↦ (sixNodeExplicitFactorNormal lam (W (line s))).eval
          (upper (line s))) 1 0 :=
      (hasDerivAt_id (x := (0 : ℝ))).congr_of_eventuallyEq heqId
    have huEval : (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w z).eval sigma = 1 :=
      hmove.unique hid
    let deltaWeight : (Fin 6 → ℝ) → ℝ := fun v ↦
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam v)) -
        sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
    have hweightJetRaw :=
      fderiv_sixNodeWeightUpperRootIncrement_apply_exact
        (w := w) (z := z) (rho := rho) (sigma := sigma)
        hlam hwpos hfixedW hKroots hord
    have hweightJet : (fderiv ℝ deltaWeight w) z =
        (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
            (sixNodeNodalPolynomial lam).eval sigma) / (rho - sigma)) := by
      calc
        (fderiv ℝ deltaWeight w) z =
            (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
                (sixNodeNodalPolynomial lam).eval sigma *
                (sixNodeAffinePolynomialDirectionalVariation
                  (sixNodeExplicitFactorNormal lam) w z).eval sigma) /
              (rho - sigma)) := by
          simpa only [deltaWeight] using hweightJetRaw
        _ = _ := by rw [huEval, mul_one]
    have hfun : deltaSigma = deltaWeight ∘ W := by rfl
    change (fderiv ℝ deltaSigma t) dSigma =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma) / (rho - sigma))
    rw [hfun, fderiv_comp t hrootIncrementDiff.2
      (hWt.differentiableAt (by norm_num))]
    simpa [deltaWeight, z, W, chart, source,
      sixNodeSignedEndpointTargetWeight] using hweightJet

end

end ProofProject
