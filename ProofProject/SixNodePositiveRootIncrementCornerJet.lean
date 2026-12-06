module

public import ProofProject.SixNodePositiveRootIncrementRankTwoLocalContinuity

@[expose] public section


/-!
# Corner jets for positive actual-primary root increments

At a nearby common zero of the two current affine-normal evaluations, the
affine normal vanishes identically.  Hence the nearby weight is itself on the
fixed sheet.  The exact regular six-node root shear then identifies the full
first derivative of each gap-normalized root increment with its regularized
primary coefficient.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

private theorem positive_fderiv_div_apply_of_numerator_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (v : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfx : f x = 0) (hgx : g x ≠ 0) :
    (fderiv ℝ (fun y ↦ f y / g y) x) v =
      (fderiv ℝ f x) v / g x := by
  have hginv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x :=
    hg.inv hgx
  rw [show (fun y ↦ f y / g y) =
      (fun y ↦ f y * (g y)⁻¹) by rfl]
  rw [fderiv_fun_mul hf hginv]
  simp only [hfx, zero_smul, zero_add, ContinuousLinearMap.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

/-- Complete common-zero corner jet for the lower gap-normalized root
increment in the positive probability chart. -/
theorem
    eventually_sixNodePositiveTangentLowerRootGapNormalizedRemainder_corner_jet
    {lam base : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    (hlam : Function.Injective lam)
    (hbasePos : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (horder : rho₀ < sigma₀)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0) :
    let q := sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base
    let z := sixNodePositiveTangentCurrentLowerNormal lam base
    let s := sixNodePositiveTangentCurrentUpperNormal lam base
    let L := sixNodePositiveTangentLowerRootRegularizedPrincipal lam base
    ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
  dsimp only
  let Source := SixNodeProbabilityTangent
  let W : Source → Fin 6 → ℝ := sixNodeProbabilityAffineChart base
  let rho : Source → ℝ := sixNodePositiveTangentCurrentLowerRoot lam base
  let sigma : Source → ℝ := sixNodePositiveTangentCurrentUpperRoot lam base
  let delta : Source → ℝ := sixNodePositiveTangentLowerRootIncrement lam base
  let gap : Source → ℝ := fun p ↦ sixNodeLowerRootGapWeight lam (rho p)
  let q : Source → ℝ :=
    sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base
  let z : Source → ℝ := sixNodePositiveTangentCurrentLowerNormal lam base
  let s : Source → ℝ := sixNodePositiveTangentCurrentUpperNormal lam base
  let L : Source → ℝ :=
    sixNodePositiveTangentLowerRootRegularizedPrincipal lam base
  change ∀ᶠ p : Source in nhds 0, z p = 0 → s p = 0 →
    q p - z p * L p = 0 ∧
      fderiv ℝ (fun x ↦ q x - z x * L x) p = 0
  obtain ⟨hrho, hsigma, hdelta, _hupperDelta, hq, _hupperQ,
      hL, _hupperL⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hlam hdet henergy hdetNext henergyNext hfixed hK horder
        hlowerGap hupperGap
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : Source ↦ base) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun x : Source ↦ (x.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤ (fun x : Source ↦ base + x.1) 0
    simpa using hconst.add hsub
  have hgap : ContDiffAt ℝ ⊤ gap 0 := by
    dsimp only [gap, sixNodeLowerRootGapWeight]
    fun_prop
  obtain ⟨hz, hs⟩ := contDiffAt_sixNodePositiveTangentCurrentNormals
    hlam hbasePos hfixed hK horder
  have hrho' : ContDiffAt ℝ ⊤ rho 0 := by simpa only [rho] using hrho
  have hsigma' : ContDiffAt ℝ ⊤ sigma 0 := by simpa only [sigma] using hsigma
  have hdelta' : ContDiffAt ℝ ⊤ delta 0 := by
    simpa only [delta] using hdelta
  have hq' : ContDiffAt ℝ ⊤ q 0 := by simpa only [q] using hq
  have hz' : ContDiffAt ℝ ⊤ z 0 := by simpa only [z] using hz
  have hs' : ContDiffAt ℝ ⊤ s 0 := by simpa only [s] using hs
  have hL' : ContDiffAt ℝ ⊤ L 0 := by simpa only [L] using hL
  obtain ⟨hrho0, hsigma0⟩ := positiveTangent_currentRoots_origin_eq hK horder
  have hrootOrder : ∀ᶠ p in nhds (0 : Source), rho p < sigma p := by
    have hc := hsigma'.continuousAt.sub hrho'.continuousAt
    have hpos : 0 < sigma 0 - rho 0 := by
      rw [show rho 0 = rho₀ by simpa only [rho] using hrho0,
        show sigma 0 = sigma₀ by simpa only [sigma] using hsigma0]
      exact sub_pos.mpr horder
    filter_upwards [hc (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hregular := eventually_sixNodeProbabilityAffineChart_regular_denominators
    hdet henergy hdetNext henergyNext
  have hgapNe : ∀ᶠ p in nhds (0 : Source), gap p ≠ 0 := by
    have hgapAt : gap 0 ≠ 0 := by
      change sixNodeLowerRootGapWeight lam
        (sixNodePositiveTangentCurrentLowerRoot lam base 0) ≠ 0
      rw [hrho0]
      exact hlowerGap
    exact hgap.continuousAt (eventually_ne_nhds hgapAt)
  have hWLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 W p :=
    (hW.of_le (by simp)).eventually (by simp)
  have hrhoLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 rho p :=
    (hrho'.of_le (by simp)).eventually (by simp)
  have hsigmaLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 sigma p :=
    (hsigma'.of_le (by simp)).eventually (by simp)
  have hdeltaLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 delta p :=
    (hdelta'.of_le (by simp)).eventually (by simp)
  have hgapLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 gap p :=
    (hgap.of_le (by simp)).eventually (by simp)
  have hqLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 q p :=
    (hq'.of_le (by simp)).eventually (by simp)
  have hzLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 z p :=
    (hz'.of_le (by simp)).eventually (by simp)
  have hLLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 L p :=
    (hL'.of_le (by simp)).eventually (by simp)
  filter_upwards [hregular, hrootOrder, hgapNe, hWLocal, hrhoLocal,
      hsigmaLocal, hdeltaLocal, hgapLocal, hqLocal, hzLocal, hLLocal] with
      p hreg hrs hgapP hWp hrhop hsigmap hdeltap hgapp hqp hzp hLp
  intro hz0 hs0
  let w := W p
  let rhoP := rho p
  let sigmaP := sigma p
  let U := sixNodeExplicitFactorNormal lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hUdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUrho : U.eval rhoP = 0 := by
    rw [affinePolynomial_eval_eq_coefficients hUdegree]
    simpa [U, w, rhoP, W, rho, z,
      sixNodePositiveTangentCurrentLowerRoot,
      sixNodePositiveTangentCurrentLowerNormal,
      sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients] using hz0
  have hUsigma : U.eval sigmaP = 0 := by
    rw [affinePolynomial_eval_eq_coefficients hUdegree]
    simpa [U, w, sigmaP, W, sigma, s,
      sixNodePositiveTangentCurrentUpperRoot,
      sixNodePositiveTangentCurrentUpperNormal,
      sixNodeCleanFactorCoordinateCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients] using hs0
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hUdegree (ne_of_lt hrs) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 := by
    simpa only [w, W] using sum_sixNodeProbabilityAffineChart hsum p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K = (X - C rhoP) * (X - C sigmaP) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hdeltaZero : delta p = 0 := by
    simp [delta, sixNodePositiveTangentLowerRootIncrement,
      sixNodePositiveTangentReturnedLowerRoot,
      sixNodePositiveTangentCurrentLowerRoot, w, W, hreturn]
  have hqZero : q p = 0 := by
    change delta p / gap p = 0
    rw [hdeltaZero, zero_div]
  have hregularAt : ∀ᶠ r in nhds p,
      (finiteMomentGram 3 lam (W r)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W r) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W r))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W r)) ≠ 0 := by
    have hWT : Tendsto W (nhds p) (nhds w) := by
      simpa only [w] using hWp.continuousAt.tendsto
    have hdet0 : ∀ᶠ v in nhds w,
        (finiteMomentGram 3 lam v).det ≠ 0 :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto
        |>.eventually (eventually_ne_nhds hreg.1)
    have henergy0 : ∀ᶠ v in nhds w,
        threeStepWeightEnergy lam v ≠ 0 :=
      (contDiffAt_threeStepWeightEnergy lam hreg.1).continuousAt.tendsto
        |>.eventually (eventually_ne_nhds hreg.2.1)
    have hmapT : Tendsto (threeStepWeightMap lam) (nhds w)
        (nhds (threeStepWeightMap lam w)) :=
      (contDiffAt_threeStepWeightMap lam hreg.1
        hreg.2.1).continuousAt.tendsto
    have hdet1 : ∀ᶠ v in nhds w,
        (finiteMomentGram 3 lam (threeStepWeightMap lam v)).det ≠ 0 :=
      hmapT.eventually
        ((contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto
          |>.eventually (eventually_ne_nhds hreg.2.2.1))
    have henergy1 : ∀ᶠ v in nhds w,
        threeStepWeightEnergy lam (threeStepWeightMap lam v) ≠ 0 :=
      hmapT.eventually
        ((contDiffAt_threeStepWeightEnergy lam
          hreg.2.2.1).continuousAt.tendsto
          |>.eventually (eventually_ne_nhds hreg.2.2.2))
    exact hWT.eventually (hdet0.and (henergy0.and (hdet1.and henergy1)))
  have hzEvalEq : (fun x : Source ↦
      (sixNodeExplicitFactorNormal lam (W x)).eval (rho x)) =ᶠ[nhds p] z := by
    filter_upwards [hregularAt] with x hx
    rw [affinePolynomial_eval_eq_coefficients
      (sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)]
    rfl
  have hzJetRaw (v : Source) :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := rho) (p := p) (v := v) hlam hWp hrhop rfl rfl
        hUzero hreg hregularAt
  have hzJet (v : Source) : (fderiv ℝ z p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval
          rhoP := by
    rw [← hzEvalEq.fderiv_eq]
    simpa only [w, rhoP] using hzJetRaw v
  let deltaWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
    sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam u)) -
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam u)
  have hdeltaWeightDiff : DifferentiableAt ℝ deltaWeight w :=
    (contDiffAt_sixNodeWeightRootIncrements_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW hKroots hrs).1
        |>.differentiableAt (by simp)
  have hdeltaFun : delta = deltaWeight ∘ W := by rfl
  have hdeltaChain (v : Source) : (fderiv ℝ delta p) v =
      (fderiv ℝ deltaWeight w) ((fderiv ℝ W p) v) := by
    rw [hdeltaFun, fderiv_comp p hdeltaWeightDiff
      (hWp.differentiableAt (by norm_num))]
    rfl
  have hdeltaJet (v : Source) : (fderiv ℝ delta p) v =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rhoP *
          (fderiv ℝ z p) v) / (sigmaP - rhoP)) := by
    rw [hdeltaChain v,
      fderiv_sixNodeWeightLowerRootIncrement_apply_exact_of_regular
        (w := w) (z := (fderiv ℝ W p) v) (rho := rhoP)
          (sigma := sigmaP) hlam hreg.1 hreg.2.1 hreg.2.2.1
            hreg.2.2.2 hfixedW hKroots hrs,
      hzJet v]
  have hqDeriv : fderiv ℝ q p = L p • fderiv ℝ z p := by
    apply ContinuousLinearMap.ext
    intro v
    have hquot := positive_fderiv_div_apply_of_numerator_eq_zero
      (f := delta) (g := gap) v
      (hdeltap.differentiableAt (by norm_num))
      (hgapp.differentiableAt (by norm_num)) hdeltaZero hgapP
    have hqFun : q = fun x ↦ delta x / gap x := by rfl
    have hgapP' : sixNodeLowerRootGapWeight lam rhoP ≠ 0 := by
      simpa only [gap, rhoP] using hgapP
    have hprincipal :
        sixNodeLowerRootPrincipalCoefficient lam w rhoP sigmaP = L p := by
      rw [sixNodeLowerRootPrincipalCoefficient_eq_regularized
        hreg.2.1 hrs.ne hgapP']
      rfl
    have hcoefficient :
        (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
              (sixNodeNodalPolynomial lam).eval rhoP) /
            (sigmaP - rhoP)) /
          sixNodeLowerRootGapWeight lam rhoP =
        sixNodeLowerRootPrincipalCoefficient lam w rhoP sigmaP := by
      unfold sixNodeLowerRootPrincipalCoefficient
      rw [show sigmaP - rhoP = -(rhoP - sigmaP) by ring]
      field_simp [hreg.2.1, hgapP', sub_ne_zero.mpr hrs.ne,
        sub_ne_zero.mpr hrs.ne']
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    calc
      (fderiv ℝ q p) v = (fderiv ℝ delta p) v / gap p := by
        rw [hqFun]
        exact hquot
      _ = (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
              (sixNodeNodalPolynomial lam).eval rhoP) /
            (sigmaP - rhoP)) /
          sixNodeLowerRootGapWeight lam rhoP * (fderiv ℝ z p) v := by
        rw [hdeltaJet v]
        change _ / sixNodeLowerRootGapWeight lam rhoP = _
        ring
      _ = sixNodeLowerRootPrincipalCoefficient lam w rhoP sigmaP *
          (fderiv ℝ z p) v := by rw [hcoefficient]
      _ = L p * (fderiv ℝ z p) v := by rw [hprincipal]
  refine ⟨?_, ?_⟩
  · rw [hqZero, hz0]
    ring
  · have hqDiff : DifferentiableAt ℝ q p :=
      hqp.differentiableAt (by norm_num)
    have hzDiff : DifferentiableAt ℝ z p :=
      hzp.differentiableAt (by norm_num)
    have hLDiff : DifferentiableAt ℝ L p :=
      hLp.differentiableAt (by norm_num)
    have hsubHas := hqDiff.hasFDerivAt.sub
      (hzDiff.hasFDerivAt.mul hLDiff.hasFDerivAt)
    change fderiv ℝ (q - z * L) p = 0
    rw [hsubHas.fderiv, hqDeriv, hz0]
    simp

/-- Complete common-zero corner jet for the upper gap-normalized root
increment in the positive probability chart. -/
theorem
    eventually_sixNodePositiveTangentUpperRootGapNormalizedRemainder_corner_jet
    {lam base : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    (hlam : Function.Injective lam)
    (hbasePos : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (horder : rho₀ < sigma₀)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0) :
    let q := sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base
    let z := sixNodePositiveTangentCurrentUpperNormal lam base
    let s := sixNodePositiveTangentCurrentLowerNormal lam base
    let L := sixNodePositiveTangentUpperRootRegularizedPrincipal lam base
    ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
  dsimp only
  let Source := SixNodeProbabilityTangent
  let W : Source → Fin 6 → ℝ := sixNodeProbabilityAffineChart base
  let rho : Source → ℝ := sixNodePositiveTangentCurrentLowerRoot lam base
  let sigma : Source → ℝ := sixNodePositiveTangentCurrentUpperRoot lam base
  let delta : Source → ℝ := sixNodePositiveTangentUpperRootIncrement lam base
  let gap : Source → ℝ := fun p ↦ sixNodeUpperRootGapWeight lam (sigma p)
  let q : Source → ℝ :=
    sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base
  let z : Source → ℝ := sixNodePositiveTangentCurrentUpperNormal lam base
  let s : Source → ℝ := sixNodePositiveTangentCurrentLowerNormal lam base
  let L : Source → ℝ :=
    sixNodePositiveTangentUpperRootRegularizedPrincipal lam base
  change ∀ᶠ p : Source in nhds 0, z p = 0 → s p = 0 →
    q p - z p * L p = 0 ∧
      fderiv ℝ (fun x ↦ q x - z x * L x) p = 0
  obtain ⟨hrho, hsigma, _hlowerDelta, hdelta, _hlowerQ, hq,
      _hlowerL, hL⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hlam hdet henergy hdetNext henergyNext hfixed hK horder
        hlowerGap hupperGap
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : Source ↦ base) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun x : Source ↦ (x.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤ (fun x : Source ↦ base + x.1) 0
    simpa using hconst.add hsub
  have hgap : ContDiffAt ℝ ⊤ gap 0 := by
    dsimp only [gap, sixNodeUpperRootGapWeight]
    fun_prop
  obtain ⟨hs, hz⟩ := contDiffAt_sixNodePositiveTangentCurrentNormals
    hlam hbasePos hfixed hK horder
  have hrho' : ContDiffAt ℝ ⊤ rho 0 := by simpa only [rho] using hrho
  have hsigma' : ContDiffAt ℝ ⊤ sigma 0 := by simpa only [sigma] using hsigma
  have hdelta' : ContDiffAt ℝ ⊤ delta 0 := by
    simpa only [delta] using hdelta
  have hq' : ContDiffAt ℝ ⊤ q 0 := by simpa only [q] using hq
  have hz' : ContDiffAt ℝ ⊤ z 0 := by simpa only [z] using hz
  have hs' : ContDiffAt ℝ ⊤ s 0 := by simpa only [s] using hs
  have hL' : ContDiffAt ℝ ⊤ L 0 := by simpa only [L] using hL
  obtain ⟨hrho0, hsigma0⟩ := positiveTangent_currentRoots_origin_eq hK horder
  have hrootOrder : ∀ᶠ p in nhds (0 : Source), rho p < sigma p := by
    have hc := hsigma'.continuousAt.sub hrho'.continuousAt
    have hpos : 0 < sigma 0 - rho 0 := by
      rw [show rho 0 = rho₀ by simpa only [rho] using hrho0,
        show sigma 0 = sigma₀ by simpa only [sigma] using hsigma0]
      exact sub_pos.mpr horder
    filter_upwards [hc (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hregular := eventually_sixNodeProbabilityAffineChart_regular_denominators
    hdet henergy hdetNext henergyNext
  have hgapNe : ∀ᶠ p in nhds (0 : Source), gap p ≠ 0 := by
    have hgapAt : gap 0 ≠ 0 := by
      change sixNodeUpperRootGapWeight lam
        (sixNodePositiveTangentCurrentUpperRoot lam base 0) ≠ 0
      rw [hsigma0]
      exact hupperGap
    exact hgap.continuousAt (eventually_ne_nhds hgapAt)
  have hWLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 W p :=
    (hW.of_le (by simp)).eventually (by simp)
  have hrhoLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 rho p :=
    (hrho'.of_le (by simp)).eventually (by simp)
  have hsigmaLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 sigma p :=
    (hsigma'.of_le (by simp)).eventually (by simp)
  have hdeltaLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 delta p :=
    (hdelta'.of_le (by simp)).eventually (by simp)
  have hgapLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 gap p :=
    (hgap.of_le (by simp)).eventually (by simp)
  have hqLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 q p :=
    (hq'.of_le (by simp)).eventually (by simp)
  have hzLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 z p :=
    (hz'.of_le (by simp)).eventually (by simp)
  have hLLocal : ∀ᶠ p in nhds (0 : Source), ContDiffAt ℝ 1 L p :=
    (hL'.of_le (by simp)).eventually (by simp)
  filter_upwards [hregular, hrootOrder, hgapNe, hWLocal, hrhoLocal,
      hsigmaLocal, hdeltaLocal, hgapLocal, hqLocal, hzLocal, hLLocal] with
      p hreg hrs hgapP hWp hrhop hsigmap hdeltap hgapp hqp hzp hLp
  intro hz0 hs0
  let w := W p
  let rhoP := rho p
  let sigmaP := sigma p
  let U := sixNodeExplicitFactorNormal lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hUdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUrho : U.eval rhoP = 0 := by
    rw [affinePolynomial_eval_eq_coefficients hUdegree]
    simpa [U, w, rhoP, W, rho, s,
      sixNodePositiveTangentCurrentLowerRoot,
      sixNodePositiveTangentCurrentLowerNormal,
      sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients] using hs0
  have hUsigma : U.eval sigmaP = 0 := by
    rw [affinePolynomial_eval_eq_coefficients hUdegree]
    simpa [U, w, sigmaP, W, sigma, z,
      sixNodePositiveTangentCurrentUpperRoot,
      sixNodePositiveTangentCurrentUpperNormal,
      sixNodeCleanFactorCoordinateCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients] using hz0
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hUdegree (ne_of_lt hrs) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 := by
    simpa only [w, W] using sum_sixNodeProbabilityAffineChart hsum p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K = (X - C rhoP) * (X - C sigmaP) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hdeltaZero : delta p = 0 := by
    simp [delta, sixNodePositiveTangentUpperRootIncrement,
      sixNodePositiveTangentReturnedUpperRoot,
      sixNodePositiveTangentCurrentUpperRoot, w, W, hreturn]
  have hqZero : q p = 0 := by
    change delta p / gap p = 0
    rw [hdeltaZero, zero_div]
  have hregularAt : ∀ᶠ r in nhds p,
      (finiteMomentGram 3 lam (W r)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W r) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W r))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W r)) ≠ 0 := by
    have hWT : Tendsto W (nhds p) (nhds w) := by
      simpa only [w] using hWp.continuousAt.tendsto
    have hdet0 : ∀ᶠ v in nhds w,
        (finiteMomentGram 3 lam v).det ≠ 0 :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto
        |>.eventually (eventually_ne_nhds hreg.1)
    have henergy0 : ∀ᶠ v in nhds w,
        threeStepWeightEnergy lam v ≠ 0 :=
      (contDiffAt_threeStepWeightEnergy lam hreg.1).continuousAt.tendsto
        |>.eventually (eventually_ne_nhds hreg.2.1)
    have hmapT : Tendsto (threeStepWeightMap lam) (nhds w)
        (nhds (threeStepWeightMap lam w)) :=
      (contDiffAt_threeStepWeightMap lam hreg.1
        hreg.2.1).continuousAt.tendsto
    have hdet1 : ∀ᶠ v in nhds w,
        (finiteMomentGram 3 lam (threeStepWeightMap lam v)).det ≠ 0 :=
      hmapT.eventually
        ((contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto
          |>.eventually (eventually_ne_nhds hreg.2.2.1))
    have henergy1 : ∀ᶠ v in nhds w,
        threeStepWeightEnergy lam (threeStepWeightMap lam v) ≠ 0 :=
      hmapT.eventually
        ((contDiffAt_threeStepWeightEnergy lam
          hreg.2.2.1).continuousAt.tendsto
          |>.eventually (eventually_ne_nhds hreg.2.2.2))
    exact hWT.eventually (hdet0.and (henergy0.and (hdet1.and henergy1)))
  have hzEvalEq : (fun x : Source ↦
      (sixNodeExplicitFactorNormal lam (W x)).eval (sigma x)) =ᶠ[nhds p] z := by
    filter_upwards [hregularAt] with x hx
    rw [affinePolynomial_eval_eq_coefficients
      (sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)]
    rfl
  have hzJetRaw (v : Source) :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := sigma) (p := p) (v := v) hlam hWp hsigmap rfl rfl
        hUzero hreg hregularAt
  have hzJet (v : Source) : (fderiv ℝ z p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval
          sigmaP := by
    rw [← hzEvalEq.fderiv_eq]
    simpa only [w, sigmaP] using hzJetRaw v
  let deltaWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
    sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam u)) -
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam u)
  have hdeltaWeightDiff : DifferentiableAt ℝ deltaWeight w :=
    (contDiffAt_sixNodeWeightRootIncrements_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW hKroots hrs).2
        |>.differentiableAt (by simp)
  have hdeltaFun : delta = deltaWeight ∘ W := by rfl
  have hdeltaChain (v : Source) : (fderiv ℝ delta p) v =
      (fderiv ℝ deltaWeight w) ((fderiv ℝ W p) v) := by
    rw [hdeltaFun, fderiv_comp p hdeltaWeightDiff
      (hWp.differentiableAt (by norm_num))]
    rfl
  have hdeltaJet (v : Source) : (fderiv ℝ delta p) v =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigmaP *
          (fderiv ℝ z p) v) / (rhoP - sigmaP)) := by
    rw [hdeltaChain v,
      fderiv_sixNodeWeightUpperRootIncrement_apply_exact_of_regular
        (w := w) (z := (fderiv ℝ W p) v) (rho := rhoP)
          (sigma := sigmaP) hlam hreg.1 hreg.2.1 hreg.2.2.1
            hreg.2.2.2 hfixedW hKroots hrs,
      hzJet v]
  have hqDeriv : fderiv ℝ q p = L p • fderiv ℝ z p := by
    apply ContinuousLinearMap.ext
    intro v
    have hquot := positive_fderiv_div_apply_of_numerator_eq_zero
      (f := delta) (g := gap) v
      (hdeltap.differentiableAt (by norm_num))
      (hgapp.differentiableAt (by norm_num)) hdeltaZero hgapP
    have hqFun : q = fun x ↦ delta x / gap x := by rfl
    have hgapP' : sixNodeUpperRootGapWeight lam sigmaP ≠ 0 := by
      simpa only [gap, sigmaP] using hgapP
    have hprincipal :
        sixNodeUpperRootPrincipalCoefficient lam w rhoP sigmaP = L p := by
      rw [sixNodeUpperRootPrincipalCoefficient_eq_regularized
        hreg.2.1 hrs.ne hgapP']
      rfl
    have hcoefficient :
        (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
              (sixNodeNodalPolynomial lam).eval sigmaP) /
            (rhoP - sigmaP)) /
          sixNodeUpperRootGapWeight lam sigmaP =
        sixNodeUpperRootPrincipalCoefficient lam w rhoP sigmaP := by
      unfold sixNodeUpperRootPrincipalCoefficient
      rw [show rhoP - sigmaP = -(sigmaP - rhoP) by ring]
      field_simp [hreg.2.1, hgapP', sub_ne_zero.mpr hrs.ne,
        sub_ne_zero.mpr hrs.ne']
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    calc
      (fderiv ℝ q p) v = (fderiv ℝ delta p) v / gap p := by
        rw [hqFun]
        exact hquot
      _ = (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
              (sixNodeNodalPolynomial lam).eval sigmaP) /
            (rhoP - sigmaP)) /
          sixNodeUpperRootGapWeight lam sigmaP * (fderiv ℝ z p) v := by
        rw [hdeltaJet v]
        change _ / sixNodeUpperRootGapWeight lam sigmaP = _
        ring
      _ = sixNodeUpperRootPrincipalCoefficient lam w rhoP sigmaP *
          (fderiv ℝ z p) v := by rw [hcoefficient]
      _ = L p * (fderiv ℝ z p) v := by rw [hprincipal]
  refine ⟨?_, ?_⟩
  · rw [hqZero, hz0]
    ring
  · have hqDiff : DifferentiableAt ℝ q p :=
      hqp.differentiableAt (by norm_num)
    have hzDiff : DifferentiableAt ℝ z p :=
      hzp.differentiableAt (by norm_num)
    have hLDiff : DifferentiableAt ℝ L p :=
      hLp.differentiableAt (by norm_num)
    have hsubHas := hqDiff.hasFDerivAt.sub
      (hzDiff.hasFDerivAt.mul hLDiff.hasFDerivAt)
    change fderiv ℝ (q - z * L) p = 0
    rw [hsubHas.fderiv, hqDeriv, hz0]
    simp

end

end ProofProject
