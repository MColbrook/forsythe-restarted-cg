module

public import ProofProject.SixNodeOneFaceRootOuterLocalColon

@[expose] public section


/-!
# Retained-root normalized jets in a one-face chart

At a one-face endpoint only one labelled root has a singular endpoint gap.
The other root has a nonzero gap, so its current-to-return increment
can be divided directly by that gap. This file proves the complete corner
jet of that normalized retained-root increment on the nearby fixed locus.
The proof reconstructs the fixed-sheet identity at each common zero of the
two moving normals; no frozen return-gap coordinate is used.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 12000000

/-- Upper labelled-root increment divided by its current upper gap. -/
def sixNodeOneFaceUpperRootGapNormalizedIncrement
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceUpperRootIncrement lam base alpha pivot p /
    sixNodeUpperRootGapWeight lam
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)

/-- Lower labelled-root increment divided by its current lower gap. -/
def sixNodeOneFaceLowerRootGapNormalizedIncrement
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceLowerRootIncrement lam base alpha pivot p /
    sixNodeLowerRootGapWeight lam
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)

/-- The upper normalized increment is analytic whenever the retained upper
gap is nonzero at the base. -/
theorem analyticAt_sixNodeOneFaceUpperRootGapNormalizedIncrement
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hgap : sixNodeUpperRootGapWeight lam sigma ≠ 0) :
    AnalyticAt ℝ
      (sixNodeOneFaceUpperRootGapNormalizedIncrement
        lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let gap : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeUpperRootGapWeight lam
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)
  have hdelta := (analyticAt_sixNodeOneFaceRootIncrements
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs).2
  have hsigma := (analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs).2
  have hgapA : AnalyticAt ℝ gap origin := by
    dsimp only [gap, sixNodeUpperRootGapWeight]
    fun_prop
  have hroots := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK hrs
  have hgap0 : gap origin ≠ 0 := by
    change sixNodeUpperRootGapWeight lam
      (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin) ≠ 0
    rw [show sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin =
      sigma by simpa only [origin] using hroots.2]
    exact hgap
  exact hdelta.div hgapA hgap0

/-- The lower normalized increment is analytic whenever the retained lower
gap is nonzero at the base. -/
theorem analyticAt_sixNodeOneFaceLowerRootGapNormalizedIncrement
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hgap : sixNodeLowerRootGapWeight lam rho ≠ 0) :
    AnalyticAt ℝ
      (sixNodeOneFaceLowerRootGapNormalizedIncrement
        lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let gap : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeLowerRootGapWeight lam
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
  have hdelta := (analyticAt_sixNodeOneFaceRootIncrements
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs).1
  have hrho := (analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs).1
  have hgapA : AnalyticAt ℝ gap origin := by
    dsimp only [gap, sixNodeLowerRootGapWeight]
    fun_prop
  have hroots := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK hrs
  have hgap0 : gap origin ≠ 0 := by
    change sixNodeLowerRootGapWeight lam
      (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin) ≠ 0
    rw [show sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin =
      rho by simpa only [origin] using hroots.1]
    exact hgap
  exact hdelta.div hgapA hgap0

private theorem fderiv_div_apply_of_numerator_eq_zero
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

/-- Complete corner jet for the gap-normalized upper retained root. -/
theorem
    eventually_sixNodeOneFaceUpperRootGapNormalizedRemainder_corner_jet
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho₀ sigma₀ : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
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
    (hgap₀ : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0) :
    let q := sixNodeOneFaceUpperRootGapNormalizedIncrement
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let L := sixNodeOneFaceUpperRootRegularizedPrincipal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let delta : Source → ℝ :=
    sixNodeOneFaceUpperRootIncrement lam base alpha pivot
  let gap : Source → ℝ := fun p ↦
    sixNodeUpperRootGapWeight lam (sigma p)
  let q : Source → ℝ :=
    sixNodeOneFaceUpperRootGapNormalizedIncrement
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let L : Source → ℝ :=
    sixNodeOneFaceUpperRootRegularizedPrincipal lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin, z p = 0 → s p = 0 →
    q p - z p * L p = 0 ∧
      fderiv ℝ (fun x ↦ q x - z x * L x) p = 0
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  have hrho : ContDiffAt ℝ ⊤ rho origin := by
    simpa only [rho] using hrhoA.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma origin := by
    simpa only [sigma] using hsigmaA.contDiffAt
  have hdelta : ContDiffAt ℝ ⊤ delta origin := by
    simpa only [delta] using
      (analyticAt_sixNodeOneFaceRootIncrements
        (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
          henergyNext hfixed hK horder).2.contDiffAt
  have hgap : ContDiffAt ℝ ⊤ gap origin := by
    dsimp only [gap, sixNodeUpperRootGapWeight]
    fun_prop
  have hq : ContDiffAt ℝ ⊤ q origin := by
    simpa only [q] using
      (analyticAt_sixNodeOneFaceUpperRootGapNormalizedIncrement
        (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
          henergyNext hfixed hK horder hgap₀).contDiffAt
  obtain ⟨hsA, hzA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK horder
  have hz : ContDiffAt ℝ ⊤ z origin := by
    simpa only [z] using hzA.contDiffAt
  have hs : ContDiffAt ℝ ⊤ s origin := by
    simpa only [s] using hsA.contDiffAt
  have hstate : ContDiffAt ℝ ⊤
      (fun p ↦ (W p, (rho p, sigma p))) origin :=
    hW.prodMk (hrho.prodMk hsigma)
  have hroots₀ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate₀ : (W origin, (rho origin, sigma origin)) =
      (base, (rho₀, sigma₀)) := by
    apply Prod.ext
    · simpa only [W, origin] using
        sixNodeOneFaceWeight_origin base alpha pivot
    · apply Prod.ext
      · simpa only [rho, origin] using hroots₀.1
      · simpa only [sigma, origin] using hroots₀.2
  have hL : ContDiffAt ℝ ⊤ L origin := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at hout
    change ContDiffAt ℝ ⊤
      (fun p ↦ sixNodeUpperRootRegularizedPrincipalCoefficient
        lam (W p) (rho p) (sigma p)) origin
    simpa only [Function.comp_def] using hout.comp origin hstate
  have hrootOrder : ∀ᶠ p in nhds origin, rho p < sigma p := by
    have hc := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma origin - rho origin := by
      rw [show rho origin = rho₀ by simpa only [rho] using hroots₀.1,
        show sigma origin = sigma₀ by simpa only [sigma] using hroots₀.2]
      exact sub_pos.mpr horder
    filter_upwards [hc (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hregular := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot) hdet henergy hdetNext henergyNext
  have hgapNe : ∀ᶠ p in nhds origin, gap p ≠ 0 := by
    have hgapAt : gap origin ≠ 0 := by
      change sixNodeUpperRootGapWeight lam
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin) ≠ 0
      rw [show sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin =
        sigma₀ by simpa only [origin] using hroots₀.2]
      exact hgap₀
    exact hgap.continuousAt (eventually_ne_nhds hgapAt)
  have hWLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 W p :=
    (hW.of_le (by simp)).eventually (by simp)
  have hrhoLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 rho p :=
    (hrho.of_le (by simp)).eventually (by simp)
  have hsigmaLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 sigma p :=
    (hsigma.of_le (by simp)).eventually (by simp)
  have hdeltaLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 delta p :=
    (hdelta.of_le (by simp)).eventually (by simp)
  have hgapLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 gap p :=
    (hgap.of_le (by simp)).eventually (by simp)
  have hqLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 q p :=
    (hq.of_le (by simp)).eventually (by simp)
  have hzLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 z p :=
    (hz.of_le (by simp)).eventually (by simp)
  have hLLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 L p :=
    (hL.of_le (by simp)).eventually (by simp)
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
    simpa [U, w, rhoP, W, rho, s,
      sixNodeOneFaceCurrentLowerMovingNormal] using hs0
  have hUsigma : U.eval sigmaP = 0 := by
    simpa [U, w, sigmaP, W, sigma, z,
      sixNodeOneFaceCurrentUpperMovingNormal] using hz0
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hUdegree (ne_of_lt hrs) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeOneFaceWeight hsum alpha pivot p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (X - C rhoP) * (X - C sigmaP) := by
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hdeltaZero : delta p = 0 := by
    simp [delta, sixNodeOneFaceUpperRootIncrement,
      sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients, w, W, hreturn]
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
  have hzJetRaw (v : Source) :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := sigma) (p := p) (v := v) hlam hWp hsigmap rfl rfl
        hUzero hreg hregularAt
  have hzJet (v : Source) : (fderiv ℝ z p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval
          sigmaP := by
    have hzFun : z = fun x ↦
        (sixNodeExplicitFactorNormal lam (W x)).eval (sigma x) := by rfl
    rw [hzFun]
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
    have hquot := fderiv_div_apply_of_numerator_eq_zero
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

/-- Complete corner jet for the gap-normalized lower retained root. -/
theorem
    eventually_sixNodeOneFaceLowerRootGapNormalizedRemainder_corner_jet
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho₀ sigma₀ : ℝ}
    (hlam : Function.Injective lam)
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
    (hgap₀ : sixNodeLowerRootGapWeight lam rho₀ ≠ 0) :
    let q := sixNodeOneFaceLowerRootGapNormalizedIncrement
      lam base alpha pivot
    let z := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let s := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let L := sixNodeOneFaceLowerRootRegularizedPrincipal
      lam base alpha pivot
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
  dsimp only
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let delta : Source → ℝ :=
    sixNodeOneFaceLowerRootIncrement lam base alpha pivot
  let gap : Source → ℝ := fun p ↦
    sixNodeLowerRootGapWeight lam (rho p)
  let q : Source → ℝ :=
    sixNodeOneFaceLowerRootGapNormalizedIncrement
      lam base alpha pivot
  let z : Source → ℝ :=
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
  let s : Source → ℝ :=
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
  let L : Source → ℝ :=
    sixNodeOneFaceLowerRootRegularizedPrincipal lam base alpha pivot
  change ∀ᶠ p : Source in nhds origin, z p = 0 → s p = 0 →
    q p - z p * L p = 0 ∧
      fderiv ℝ (fun x ↦ q x - z x * L x) p = 0
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  obtain ⟨hrhoA, hsigmaA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK horder
  have hrho : ContDiffAt ℝ ⊤ rho origin := by
    simpa only [rho] using hrhoA.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma origin := by
    simpa only [sigma] using hsigmaA.contDiffAt
  have hdelta : ContDiffAt ℝ ⊤ delta origin := by
    simpa only [delta] using
      (analyticAt_sixNodeOneFaceRootIncrements
        (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
          henergyNext hfixed hK horder).1.contDiffAt
  have hgap : ContDiffAt ℝ ⊤ gap origin := by
    dsimp only [gap, sixNodeLowerRootGapWeight]
    fun_prop
  have hq : ContDiffAt ℝ ⊤ q origin := by
    simpa only [q] using
      (analyticAt_sixNodeOneFaceLowerRootGapNormalizedIncrement
        (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
          henergyNext hfixed hK horder hgap₀).contDiffAt
  obtain ⟨hzA, hsA⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK horder
  have hz : ContDiffAt ℝ ⊤ z origin := by
    simpa only [z] using hzA.contDiffAt
  have hs : ContDiffAt ℝ ⊤ s origin := by
    simpa only [s] using hsA.contDiffAt
  have hstate : ContDiffAt ℝ ⊤
      (fun p ↦ (W p, (rho p, sigma p))) origin :=
    hW.prodMk (hrho.prodMk hsigma)
  have hroots₀ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK horder
  have hstate₀ : (W origin, (rho origin, sigma origin)) =
      (base, (rho₀, sigma₀)) := by
    apply Prod.ext
    · simpa only [W, origin] using
        sixNodeOneFaceWeight_origin base alpha pivot
    · apply Prod.ext
      · simpa only [rho, origin] using hroots₀.1
      · simpa only [sigma, origin] using hroots₀.2
  have hL : ContDiffAt ℝ ⊤ L origin := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate₀] at hout
    change ContDiffAt ℝ ⊤
      (fun p ↦ sixNodeLowerRootRegularizedPrincipalCoefficient
        lam (W p) (rho p) (sigma p)) origin
    simpa only [Function.comp_def] using hout.comp origin hstate
  have hrootOrder : ∀ᶠ p in nhds origin, rho p < sigma p := by
    have hc := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma origin - rho origin := by
      rw [show rho origin = rho₀ by simpa only [rho] using hroots₀.1,
        show sigma origin = sigma₀ by simpa only [sigma] using hroots₀.2]
      exact sub_pos.mpr horder
    filter_upwards [hc (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hregular := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot) hdet henergy hdetNext henergyNext
  have hgapNe : ∀ᶠ p in nhds origin, gap p ≠ 0 := by
    have hgapAt : gap origin ≠ 0 := by
      change sixNodeLowerRootGapWeight lam
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin) ≠ 0
      rw [show sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin =
        rho₀ by simpa only [origin] using hroots₀.1]
      exact hgap₀
    exact hgap.continuousAt (eventually_ne_nhds hgapAt)
  have hWLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 W p :=
    (hW.of_le (by simp)).eventually (by simp)
  have hrhoLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 rho p :=
    (hrho.of_le (by simp)).eventually (by simp)
  have hsigmaLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 sigma p :=
    (hsigma.of_le (by simp)).eventually (by simp)
  have hdeltaLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 delta p :=
    (hdelta.of_le (by simp)).eventually (by simp)
  have hgapLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 gap p :=
    (hgap.of_le (by simp)).eventually (by simp)
  have hqLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 q p :=
    (hq.of_le (by simp)).eventually (by simp)
  have hzLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 z p :=
    (hz.of_le (by simp)).eventually (by simp)
  have hLLocal : ∀ᶠ p in nhds origin, ContDiffAt ℝ 1 L p :=
    (hL.of_le (by simp)).eventually (by simp)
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
    simpa [U, w, rhoP, W, rho, z,
      sixNodeOneFaceCurrentLowerMovingNormal] using hz0
  have hUsigma : U.eval sigmaP = 0 := by
    simpa [U, w, sigmaP, W, sigma, s,
      sixNodeOneFaceCurrentUpperMovingNormal] using hs0
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hUdegree (ne_of_lt hrs) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeOneFaceWeight hsum alpha pivot p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (X - C rhoP) * (X - C sigmaP) := by
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hdeltaZero : delta p = 0 := by
    simp [delta, sixNodeOneFaceLowerRootIncrement,
      sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients, w, W, hreturn]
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
  have hzJetRaw (v : Source) :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := rho) (p := p) (v := v) hlam hWp hrhop rfl rfl
        hUzero hreg hregularAt
  have hzJet (v : Source) : (fderiv ℝ z p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval
          rhoP := by
    have hzFun : z = fun x ↦
        (sixNodeExplicitFactorNormal lam (W x)).eval (rho x) := by rfl
    rw [hzFun]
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
    have hquot := fderiv_div_apply_of_numerator_eq_zero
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

end

end ProofProject
