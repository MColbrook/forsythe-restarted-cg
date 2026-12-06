module

public import ProofProject.SixNodeFaceCoefficientExactReturnChartAdapter
public import ProofProject.AnalyticPairSquareSeparateEvenRecovery
public import ProofProject.AnalyticFourLineSquareDivision
public import ProofProject.AnalyticPairSquareChartTransport
public import ProofProject.PairSquarePrimaryCoefficientAtBase
public import ProofProject.AnalyticSeparateEvenFixedSlice
public import ProofProject.AnalyticRootMassSelectedSourceCompletion
public import ProofProject.SixNodeCompletionAdaptedQuotientRootMassBox
public import ProofProject.SixNodeCompletionCubicPseudoDefect

@[expose] public section


/-!
# The coefficient on the upper exceptional face

This module gives the part of the upper selected-source construction that
follows from the exact-return graph. In particular, the returned
normal and the returned gap are never separated or frozen.

The first result transports the exact normalized-source square theorem to the
concrete chart. The square obtained there is the square of the two raw
current normals. It is not confused with the stronger
fixed-union square `(p*a, y*q)^2` required by the exceptional-face remainder.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

/-! ## Exact-return drift of the retained cubic coordinates -/

/-- The coefficientwise drift of the incoming canonical cubic under the
two-block return, pulled back to the upper chart.
Both terms are evaluated from the same current weight; in particular this
definition contains no independently frozen returned coordinate. -/
def sixNodeUpperFaceCoefficientCubicCoefficientDrift
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) (j : ℕ)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  (sixNodeCanonicalCubic lam
      (threeStepWeightReturn lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x))).coeff j -
    (sixNodeCanonicalCubic lam
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)).coeff j

/-- The exact-return cubic drift is analytic at the two-face corner whenever
the two moment/energy denominators of the return are regular there. -/
theorem analyticAt_sixNodeUpperFaceCoefficientCubicCoefficientDrift
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6} (j : ℕ)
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
          Polynomial.C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot j) 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun x : Raw ↦
      (x.1.1, (x.1.2, x.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hW : AnalyticAt ℝ W 0 := by
    have hout := analyticAt_sixNodeSignedEndpointWeight
      base gamma beta pivot (pack 0)
    exact hout.comp hpack
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hreturn : AnalyticAt ℝ (threeStepWeightReturn lam) (W 0) := by
    rw [hW0]
    exact analyticAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext
  have hreturnedWeight : AnalyticAt ℝ
      (fun x ↦ threeStepWeightReturn lam (W x)) 0 :=
    hreturn.comp hW
  have hreturnBase : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hcurrentCoeff : AnalyticAt ℝ
      (fun x ↦ (sixNodeCanonicalCubic lam (W x)).coeff j) 0 := by
    have hout : AnalyticAt ℝ
        (fun w : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam w).coeff j)
        (W 0) := by
      rw [hW0]
      exact analyticAt_sixNodeCanonicalCubic_coeff hdet j
    exact hout.comp hW
  have hreturnedCoeff : AnalyticAt ℝ
      (fun x ↦ (sixNodeCanonicalCubic lam
        (threeStepWeightReturn lam (W x))).coeff j) 0 := by
    have hout : AnalyticAt ℝ
        (fun w : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam w).coeff j)
        (threeStepWeightReturn lam (W 0)) := by
      rw [hW0, hreturnBase]
      exact analyticAt_sixNodeCanonicalCubic_coeff hdet j
    exact AnalyticAt.comp
      (g := fun w : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam w).coeff j)
      (f := fun x ↦ threeStepWeightReturn lam (W x))
      hout hreturnedWeight
  exact hreturnedCoeff.sub hcurrentCoeff

/-- On every nearby regular point where the full affine factor normal
vanishes, the exact-return cubic coefficient drift has zero value and zero
full first jet.  This is collision-safe: the proof uses the polynomial
fixed-sheet identity and never chooses roots of the two cubics. -/
theorem
    eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_of_factorNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (j : Fin 3) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      sixNodeExplicitFactorNormal lam
          (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) = 0 →
        sixNodeUpperFaceCoefficientCubicCoefficientDrift
            lam base gamma beta pivot (j : ℕ) x = 0 ∧
          fderiv ℝ
            (sixNodeUpperFaceCoefficientCubicCoefficientDrift
              lam base gamma beta pivot (j : ℕ)) x = 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let driftWeight : (Fin 6 → ℝ) → ℝ := fun w ↦
    (sixNodeCanonicalCubic lam (threeStepWeightReturn lam w)).coeff (j : ℕ) -
      (sixNodeCanonicalCubic lam w).coeff (j : ℕ)
  let G : Raw → ℝ := driftWeight ∘ W
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun x : Raw ↦
      (x.1.1, (x.1.2, x.2)))
    fun_prop
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hpack0]
    exact hpack.continuous.continuousAt.tendsto
  have hWDiff : Differentiable ℝ W := by
    have hsigned := (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
    intro x
    exact hsigned (pack x) |>.comp x (hpack.differentiable (by simp) x)
  have hregular := hpackT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  filter_upwards [hregular] with x hreg
  intro hnormal
  let w := W x
  have hmass : ∑ i : Fin 6, w i = 1 := by
    simpa only [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, pack] using
        sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (pack x)
  have hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass
        (by simpa only [w, W] using hnormal)
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixed
  have hcurrentDiff : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ))
      w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hreg.1 (j : ℕ)).differentiableAt
      (by simp)
  have hreturnDiff : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam hreg.1 hreg.2.1
      hreg.2.2.1 hreg.2.2.2).differentiableAt (by simp)
  have hreturnedCoeffDiff : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦
        (sixNodeCanonicalCubic lam (threeStepWeightReturn lam v)).coeff
          (j : ℕ)) w := by
    have hout : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam v).coeff
          (j : ℕ)) (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact hcurrentDiff
    exact hout.comp w hreturnDiff
  have hdriftWeightDiff : DifferentiableAt ℝ driftWeight w :=
    hreturnedCoeffDiff.sub hcurrentDiff
  have hdriftWeightDeriv : fderiv ℝ driftWeight w = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    have hvariation :=
      sixNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
        hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixed (z := z)
    have hcoeff := congrArg
      (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ)) hvariation
    have hcoeff' :
        (fderiv ℝ (fun v : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam
              (threeStepWeightReturn lam v)).coeff (j : ℕ)) w) z =
          (fderiv ℝ (fun v : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w) z := by
      fin_cases j <;>
        simpa [sixNodeCubicDirectionalVariation, w, W,
          sixNodeUpperFaceCoefficientCurrentWeight,
          sixNodeUpperFaceCoefficientLowerRawPoint,
          sixNodeSignedEndpointLowerRawColonPack] using hcoeff
    rw [show fderiv ℝ driftWeight w =
        fderiv ℝ (fun v : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam
              (threeStepWeightReturn lam v)).coeff (j : ℕ)) w -
          fderiv ℝ (fun v : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w by
          exact fderiv_sub hreturnedCoeffDiff hcurrentDiff]
    simp only [sub_apply, hcoeff', sub_self, zero_apply]
  have hWAt : DifferentiableAt ℝ W x := hWDiff x
  have hGDiff : DifferentiableAt ℝ G x :=
    hdriftWeightDiff.comp x hWAt
  have hGDeriv : fderiv ℝ G x = 0 := by
    rw [show G = driftWeight ∘ W by rfl,
      fderiv_comp x hdriftWeightDiff hWAt, hdriftWeightDeriv]
    simp
  have hG0 : G x = 0 := by
    simp [G, driftWeight, w, hreturn]
  constructor
  · simpa only [sixNodeUpperFaceCoefficientCubicCoefficientDrift, G, driftWeight,
      Function.comp_apply, W] using hG0
  · have heq : sixNodeUpperFaceCoefficientCubicCoefficientDrift
        lam base gamma beta pivot (j : ℕ) = G := by rfl
    rw [heq]
    exact hGDeriv

/-- The two physical normal coordinates detect the whole affine
factor normal near the ordered two-face corner. Division in `q` is harmless
because the moving-root gap remains nonzero. -/
theorem eventually_sixNodeUpperFaceCoefficient_factorNormal_eq_zero_of_physicalAQ
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x = 0 →
      sixNodeExplicitFactorNormal lam
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x) = 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let rho : Raw → ℝ :=
    sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot
  let sigma : Raw → ℝ :=
    sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun x : Raw ↦
      (x.1.1, (x.1.2, x.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hrho : AnalyticAt ℝ rho 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  have hsigma : AnalyticAt ℝ sigma 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeSignedEndpointCurrentLowerRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeSignedEndpointCurrentUpperRoot_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hgap : ∀ᶠ x in nhds 0, rho x ≠ sigma x := by
    have hcont := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma 0 - rho 0 := by
      rw [hsigma0, hrho0]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with x hx
    exact ne_of_lt (sub_pos.mp hx)
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hpack0]
    exact hpack.continuousAt.tendsto
  have hregular := hpackT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  filter_upwards [hgap, hregular] with x hgapx hreg
  intro ha hq
  let U := sixNodeExplicitFactorNormal lam (W x)
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have haEval : U.eval (rho x) = 0 := by
    change -U.eval (rho x) = 0 at ha
    exact neg_eq_zero.mp ha
  have hqDiv : -U.eval (sigma x) / (sigma x - rho x) = 0 := by
    change -U.eval (sigma x) / (sigma x - rho x) = 0 at hq
    exact hq
  have hgapSub : sigma x - rho x ≠ 0 := sub_ne_zero.mpr hgapx.symm
  have hqEval : U.eval (sigma x) = 0 := by
    have hnum : -U.eval (sigma x) = 0 :=
      (div_eq_zero_iff.mp hqDiv).resolve_right hgapSub
    exact neg_eq_zero.mp hnum
  have hUzero := polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
    hdegree hgapx haEval hqEval
  simpa only [U, W] using hUzero

/-- Consequently the `(a,q)` branch of the fixed-union square for every
retained incoming-cubic drift coefficient is unconditional. -/
theorem eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_on_physicalAQ
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta) (j : Fin 3) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientCubicCoefficientDrift
          lam base gamma beta pivot (j : ℕ) x = 0 ∧
        fderiv ℝ
          (sixNodeUpperFaceCoefficientCubicCoefficientDrift
            lam base gamma beta pivot (j : ℕ)) x = 0 := by
  have hnormal :=
    eventually_sixNodeUpperFaceCoefficient_factorNormal_eq_zero_of_physicalAQ
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta horder
  have hdrift :=
    eventually_sixNodeUpperFaceCoefficientCubicCoefficientDrift_zeroJets_of_factorNormal
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hsum hdet henergy hdetNext henergyNext j
  filter_upwards [hnormal, hdrift] with x hnormalx hdriftx
  intro ha hq
  exact hdriftx (hnormalx ha hq)

/-! ## A generic first-jet consequence of an pair square -/

/-- Pair-square membership kills the complete first jet on the common
zero set of its two generators. This is the `(a,q)` branch of the exceptional-face remainder;
it is already contained in the raw-normal square theorem and
therefore is not one of the remaining face-incidence assumptions. -/
theorem
    eventually_value_and_fderiv_zero_on_common_zero_of_analyticPairSquareMembershipAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f z s : E → ℝ} {x₀ : E}
    (hmem : AnalyticPairSquareMembershipAt f z s x₀) :
    ∀ᶠ x in nhds x₀, z x = 0 → s x = 0 →
      f x = 0 ∧ fderiv ℝ f x = 0 := by
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdecomp⟩ :=
    hmem.toAnalyticData
  let rhs : E → ℝ := fun x ↦
    z x ^ 2 * quad x + z x * s x * cross x + s x ^ 2 * opposite x
  have heq : f =ᶠ[nhds x₀] rhs := by
    filter_upwards [hdecomp] with x hx
    simpa only [rhs] using hx
  have hdeq : fderiv ℝ f =ᶠ[nhds x₀] fderiv ℝ rhs := heq.fderiv
  have hzDiff : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ z x :=
    hmem.2.1.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hsDiff : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ s x :=
    hmem.2.2.1.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hquadDiff : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ quad x :=
    hquad.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hcrossDiff : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ cross x :=
    hcross.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hoppositeDiff : ∀ᶠ x in nhds x₀,
      DifferentiableAt ℝ opposite x :=
    hopposite.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  filter_upwards [heq, hdeq, hzDiff, hsDiff, hquadDiff, hcrossDiff,
      hoppositeDiff] with x hx hdx hzd hsd hqd hcd hod
  intro hz0 hs0
  have hrhsFD :=
    ((((hzd.hasFDerivAt.pow 2).mul hqd.hasFDerivAt).add
      ((hzd.hasFDerivAt.mul hsd.hasFDerivAt).mul hcd.hasFDerivAt)).add
        ((hsd.hasFDerivAt.pow 2).mul hod.hasFDerivAt))
  have hrhs : fderiv ℝ rhs x = 0 := by
    have h := hrhsFD.fderiv
    change fderiv ℝ rhs x = _ at h
    rw [h]
    rw [hz0, hs0]
    simp [Pi.mul_apply, hz0, hs0]
  constructor
  · rw [hx]
    simp [rhs, hz0, hs0]
  · rw [hdx, hrhs]

/-! ## Independent four-normal analytic completion

The four fixed-union normals in exceptional-face remainder are independent local
coordinates (apart from passive parameters). The allocation
four-line lemma has only three active coordinates and cannot be substituted
for this statement. We therefore isolate the exact analytic completion
needed after the two coefficient divisions.

Coordinates below are `(P,q,p,a,y)`. Thus the target generators are
`p*a` and `y*q` exactly. -/

/-- Algebraic/analytic completion from the two coefficient divisions for
four independent normals.  The two final hypotheses say that `q*E+B`
vanishes on the `(p,y)` and `(a,y)` branches; analytic crossing division
then supplies its decomposition by `y` and `p*a`. -/
theorem
    exists_analyticAt_independentFourProduct_pair_sq_decomposition_of_intermediate_data
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {f A B C E Q : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ}
    (hB : AnalyticAt ℝ B 0) (hC : AnalyticAt ℝ C 0)
    (hE : AnalyticAt ℝ E 0) (hQ : AnalyticAt ℝ Q 0)
    (hf : ∀ᶠ x in nhds (0 : (((P × ℝ) × ℝ) × ℝ) × ℝ),
      f x = x.1.1.1.2 ^ 2 * A x +
        x.1.1.1.2 * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x)
    (hA : ∀ᶠ x in nhds (0 : (((P × ℝ) × ℝ) × ℝ) × ℝ),
      A x = x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x)
    (hzeroP : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      pa.1.2 * E (((pa.1, 0), pa.2), 0) +
        B (((pa.1, 0), pa.2), 0) = 0)
    (hzeroA : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      pp.1.2 * E (((pp.1, pp.2), 0), 0) +
        B (((pp.1, pp.2), 0), 0) = 0) :
    ∃ quad cross opposite : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : (((P × ℝ) × ℝ) × ℝ) × ℝ),
        f x = (x.2 * x.1.1.1.2) ^ 2 * quad x +
          (x.2 * x.1.1.1.2) * (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let g : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    x.1.1.1.2 * E x + B x
  have hqcoord : AnalyticAt ℝ
      (fun x : (((P × ℝ) × ℝ) × ℝ) × ℝ ↦ x.1.1.1.2) 0 := by
    exact analyticAt_snd.comp
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))
  have hg : AnalyticAt ℝ g 0 := by
    dsimp only [g]
    exact (hqcoord.mul hE).add hB
  obtain ⟨R, S, hR, hS, hgdec⟩ :=
    exists_analyticAt_last_add_crossing_decomposition_of_axis_values
      (P := P × ℝ) hg
        (by simpa only [g] using hzeroP)
        (by simpa only [g] using hzeroA)
  let opposite : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    C x + x.1.1.1.2 * S x
  have hopposite : AnalyticAt ℝ opposite 0 := by
    dsimp only [opposite]
    exact hC.add (hqcoord.mul hS)
  refine ⟨Q, R, opposite, hQ, hR, hopposite, ?_⟩
  filter_upwards [hf, hA, hgdec] with x hfx hAx hgx
  change g x = x.2 * R x + (x.1.1.2 * x.1.2) * S x at hgx
  dsimp only [g] at hgx
  dsimp only [opposite]
  rw [hfx, hAx]
  have hBpoint : B x = x.2 * R x +
      (x.1.1.2 * x.1.2) * S x - x.1.1.1.2 * E x := by
    linarith [hgx]
  rw [hBpoint]
  ring

/-- Promotion from a square decomposition in `(q,p*a)` to the required
fixed-union square `(y*q,p*a)`.  The added hypotheses are exactly the zero
value and zero full first jet on the remaining `(p,y)` and `(a,y)`
branches.  No three-coordinate allocation relation is assumed. -/
theorem
    exists_analyticAt_independentFourProduct_pair_sq_decomposition_of_remaining_zeroJets
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {f A B C : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ}
    (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0)
    (hC : AnalyticAt ℝ C 0)
    (hf : ∀ᶠ x in nhds (0 : (((P × ℝ) × ℝ) × ℝ) × ℝ),
      f x = x.1.1.1.2 ^ 2 * A x +
        x.1.1.1.2 * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x)
    (hvalueP : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      f (((pa.1, 0), pa.2), 0) = 0)
    (hlinearP : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f (((pa.1, 0), pa.2), 0) = 0)
    (hvalueA : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      f (((pp.1, pp.2), 0), 0) = 0)
    (hlinearA : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f (((pp.1, pp.2), 0), 0) = 0) :
    ∃ quad cross opposite : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : (((P × ℝ) × ℝ) × ℝ) × ℝ),
        f x = (x.2 * x.1.1.1.2) ^ 2 * quad x +
          (x.2 * x.1.1.1.2) * (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let X := (((P × ℝ) × ℝ) × ℝ) × ℝ
  let base : X := 0
  let q : X → ℝ := fun x ↦ x.1.1.1.2
  let t : X → ℝ := fun x ↦ x.1.1.2 * x.1.2
  let rhs : X → ℝ := fun x ↦
    q x ^ 2 * A x + q x * t x * B x + t x ^ 2 * C x
  let insertP : (P × ℝ) × ℝ → X := fun pa ↦
    (((pa.1, 0), pa.2), 0)
  let insertA : (P × ℝ) × ℝ → X := fun pp ↦
    (((pp.1, pp.2), 0), 0)
  let eY : X := (0, 1)
  let eP : X := (((((0 : P), 0), 1), 0), 0)
  let eA : X := (((((0 : P), 0), 0), 1), 0)
  have hinsertP : ContDiff ℝ ⊤ insertP := by
    dsimp only [insertP]
    fun_prop
  have hinsertA : ContDiff ℝ ⊤ insertA := by
    dsimp only [insertA]
    fun_prop
  have hinsertP0 : insertP 0 = base := by
    ext <;> simp [insertP, base]
  have hinsertA0 : insertA 0 = base := by
    ext <;> simp [insertA, base]
  have hinsertPT : Tendsto insertP (nhds 0) (nhds base) := by
    rw [← hinsertP0]
    exact hinsertP.continuous.continuousAt.tendsto
  have hinsertAT : Tendsto insertA (nhds 0) (nhds base) := by
    rw [← hinsertA0]
    exact hinsertA.continuous.continuousAt.tendsto
  have hfEq : f =ᶠ[nhds base] rhs := by
    change ∀ᶠ x in nhds base, f x = rhs x
    simpa only [base, rhs, q, t] using hf
  have hAinsertP : ContDiffAt ℝ ⊤
      (fun pa ↦ A (insertP pa)) 0 := by
    have hout : ContDiffAt ℝ ⊤ A (insertP 0) := by
      rw [hinsertP0]
      simpa only [base] using hA.contDiffAt
    exact hout.comp 0 hinsertP.contDiffAt
  have hAinsertA : ContDiffAt ℝ ⊤
      (fun pp ↦ A (insertA pp)) 0 := by
    have hout : ContDiffAt ℝ ⊤ A (insertA 0) := by
      rw [hinsertA0]
      simpa only [base] using hA.contDiffAt
    exact hout.comp 0 hinsertA.contDiffAt
  have hAvaluePProduct : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      (pa.1.2 * pa.2) ^ 2 * A (insertP pa) = 0 := by
    have hpull := hinsertPT.eventually hfEq
    filter_upwards [hpull, hvalueP] with pa hfac hzero
    change f (insertP pa) = rhs (insertP pa) at hfac
    change f (insertP pa) = 0 at hzero
    have hqA : pa.1.2 ^ 2 * A (insertP pa) = 0 := by
      have hrhs : rhs (insertP pa) =
          pa.1.2 ^ 2 * A (insertP pa) := by
        simp [rhs, q, t, insertP]
      rw [hzero, hrhs] at hfac
      exact hfac.symm
    calc
      (pa.1.2 * pa.2) ^ 2 * A (insertP pa) =
          pa.2 ^ 2 * (pa.1.2 ^ 2 * A (insertP pa)) := by ring
      _ = 0 := by rw [hqA, mul_zero]
  have hAvalueAProduct : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      (pp.1.2 * pp.2) ^ 2 * A (insertA pp) = 0 := by
    have hpull := hinsertAT.eventually hfEq
    filter_upwards [hpull, hvalueA] with pp hfac hzero
    change f (insertA pp) = rhs (insertA pp) at hfac
    change f (insertA pp) = 0 at hzero
    have hqA : pp.1.2 ^ 2 * A (insertA pp) = 0 := by
      have hrhs : rhs (insertA pp) =
          pp.1.2 ^ 2 * A (insertA pp) := by
        simp [rhs, q, t, insertA]
      rw [hzero, hrhs] at hfac
      exact hfac.symm
    calc
      (pp.1.2 * pp.2) ^ 2 * A (insertA pp) =
          pp.2 ^ 2 * (pp.1.2 ^ 2 * A (insertA pp)) := by ring
      _ = 0 := by rw [hqA, mul_zero]
  have hAvalueP' : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      A (insertP pa) = 0 :=
    eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero
      hAinsertP hAvaluePProduct
  have hAvalueA' : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      A (insertA pp) = 0 :=
    eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero
      hAinsertA hAvalueAProduct

  let qL : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P ℝ).comp
      ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
        ((ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ).comp
          (ContinuousLinearMap.fst ℝ (((P × ℝ) × ℝ) × ℝ) ℝ)))
  let pL : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
      ((ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ (((P × ℝ) × ℝ) × ℝ) ℝ))
  let aL : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ (((P × ℝ) × ℝ) × ℝ) ℝ)
  have hqFD (x : X) : HasFDerivAt q qL x := by
    exact hasFDerivAt_snd.comp x
      (hasFDerivAt_fst.comp x (hasFDerivAt_fst.comp x hasFDerivAt_fst))
  have hpFD (x : X) : HasFDerivAt (fun z : X ↦ z.1.1.2) pL x := by
    exact hasFDerivAt_snd.comp x
      (hasFDerivAt_fst.comp x hasFDerivAt_fst)
  have haFD (x : X) : HasFDerivAt (fun z : X ↦ z.1.2) aL x := by
    exact hasFDerivAt_snd.comp x hasFDerivAt_fst
  have htFD (x : X) :
      HasFDerivAt t (x.1.1.2 • aL + x.1.2 • pL) x := by
    exact (hpFD x).mul (haFD x)
  have hderivEq : fderiv ℝ f =ᶠ[nhds base] fderiv ℝ rhs := hfEq.fderiv
  have hADiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ A x :=
    hA.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hBDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ B x :=
    hB.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hCDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ C x :=
    hC.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hAderivYInsertP : AnalyticAt ℝ
      (fun pa ↦ fderiv ℝ A (insertP pa) eY) 0 := by
    let evalY : (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ eY
    have hi : AnalyticAt ℝ insertP 0 := by
      dsimp only [insertP]
      exact (((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd).prod
        analyticAt_const)
    have hc : AnalyticAt ℝ (fun pa ↦ fderiv ℝ A (insertP pa)) 0 :=
      AnalyticAt.comp (f := insertP) (g := fderiv ℝ A) hA.fderiv hi
    exact (evalY.analyticAt _).comp hc
  have hAderivYInsertA : AnalyticAt ℝ
      (fun pp ↦ fderiv ℝ A (insertA pp) eY) 0 := by
    let evalY : (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ eY
    have hi : AnalyticAt ℝ insertA 0 := by
      dsimp only [insertA]
      exact (((analyticAt_fst.prod analyticAt_snd).prod analyticAt_const).prod
        analyticAt_const)
    have hc : AnalyticAt ℝ (fun pp ↦ fderiv ℝ A (insertA pp)) 0 :=
      AnalyticAt.comp (f := insertA) (g := fderiv ℝ A) hA.fderiv hi
    exact (evalY.analyticAt _).comp hc
  have hAyPProduct : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      (pa.1.2 * pa.2) ^ 2 * fderiv ℝ A (insertP pa) eY = 0 := by
    have hdeq := hinsertPT.eventually hderivEq
    have haD := hinsertPT.eventually hADiff
    have hbD := hinsertPT.eventually hBDiff
    have hcD := hinsertPT.eventually hCDiff
    filter_upwards [hdeq, haD, hbD, hcD, hAvalueP', hlinearP]
      with pa hdeq haD hbD hcD hAval hzero
    have hrhsFD :=
      (((((hqFD (insertP pa)).pow 2).mul haD.hasFDerivAt).add
        (((hqFD (insertP pa)).mul (htFD (insertP pa))).mul
          hbD.hasFDerivAt)).add
            (((htFD (insertP pa)).pow 2).mul hcD.hasFDerivAt))
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertP pa) = _ at hrhsFDeriv
    have hcalc : fderiv ℝ rhs (insertP pa) eY =
        pa.1.2 ^ 2 * fderiv ℝ A (insertP pa) eY := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      simp [rhs, q, t, insertP, eY, X, qL, pL, aL, hAval] <;> ring
    have hzeroY := congrArg (fun L : X →L[ℝ] ℝ ↦ L eY) hzero
    rw [hdeq, hcalc] at hzeroY
    have hzeroY' : pa.1.2 ^ 2 *
        fderiv ℝ A (insertP pa) eY = 0 := by
      simpa using hzeroY
    calc
      (pa.1.2 * pa.2) ^ 2 * fderiv ℝ A (insertP pa) eY =
          pa.2 ^ 2 * (pa.1.2 ^ 2 *
            fderiv ℝ A (insertP pa) eY) := by ring
      _ = 0 := by rw [hzeroY', mul_zero]
  have hAyAProduct : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      (pp.1.2 * pp.2) ^ 2 * fderiv ℝ A (insertA pp) eY = 0 := by
    have hdeq := hinsertAT.eventually hderivEq
    have haD := hinsertAT.eventually hADiff
    have hbD := hinsertAT.eventually hBDiff
    have hcD := hinsertAT.eventually hCDiff
    filter_upwards [hdeq, haD, hbD, hcD, hAvalueA', hlinearA]
      with pp hdeq haD hbD hcD hAval hzero
    have hrhsFD :=
      (((((hqFD (insertA pp)).pow 2).mul haD.hasFDerivAt).add
        (((hqFD (insertA pp)).mul (htFD (insertA pp))).mul
          hbD.hasFDerivAt)).add
            (((htFD (insertA pp)).pow 2).mul hcD.hasFDerivAt))
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertA pp) = _ at hrhsFDeriv
    have hcalc : fderiv ℝ rhs (insertA pp) eY =
        pp.1.2 ^ 2 * fderiv ℝ A (insertA pp) eY := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      simp [rhs, q, t, insertA, eY, X, qL, pL, aL, hAval] <;> ring
    have hzeroY := congrArg (fun L : X →L[ℝ] ℝ ↦ L eY) hzero
    rw [hdeq, hcalc] at hzeroY
    have hzeroY' : pp.1.2 ^ 2 *
        fderiv ℝ A (insertA pp) eY = 0 := by
      simpa using hzeroY
    calc
      (pp.1.2 * pp.2) ^ 2 * fderiv ℝ A (insertA pp) eY =
          pp.2 ^ 2 * (pp.1.2 ^ 2 *
            fderiv ℝ A (insertA pp) eY) := by ring
      _ = 0 := by rw [hzeroY', mul_zero]
  have hAyP : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ A (insertP pa) eY = 0 :=
    eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero
      (n := ⊤) hAderivYInsertP.contDiffAt hAyPProduct
  have hAyA : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ A (insertA pp) eY = 0 :=
    eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero
      (n := ⊤) hAderivYInsertA.contDiffAt hAyAProduct
  obtain ⟨Q, E, hQ, hE, hAdec⟩ :=
    exists_analyticAt_last_sq_add_crossing_decomposition_of_axis_jets
      (P := P × ℝ) hA
        (by simpa only [insertP] using hAvalueP')
        (by simpa only [insertA] using hAvalueA')
        (by simpa only [insertP, eY] using hAyP)
        (by simpa only [insertA, eY] using hAyA)

  let rhsA : X → ℝ := fun x ↦
    x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x
  have hAeq : A =ᶠ[nhds base] rhsA := by
    change ∀ᶠ x in nhds base, A x = rhsA x
    simpa only [base, rhsA] using hAdec
  have hAderivEq : fderiv ℝ A =ᶠ[nhds base] fderiv ℝ rhsA := hAeq.fderiv
  have hQDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ Q x :=
    hQ.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hEDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ E x :=
    hE.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  let g : X → ℝ := fun x ↦ q x * E x + B x
  have hg : AnalyticAt ℝ g 0 := by
    have hq : AnalyticAt ℝ q 0 := qL.analyticAt 0
    exact (hq.mul hE).add hB
  let gP : (P × ℝ) × ℝ → ℝ := fun pa ↦ g (insertP pa)
  let gA : (P × ℝ) × ℝ → ℝ := fun pp ↦ g (insertA pp)
  have hgP : ContDiffAt ℝ ⊤ gP 0 := by
    have hi : AnalyticAt ℝ insertP 0 := by
      dsimp only [insertP]
      exact (((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd).prod
        analyticAt_const)
    exact (AnalyticAt.comp (f := insertP) (g := g) hg hi).contDiffAt
  have hgA : ContDiffAt ℝ ⊤ gA 0 := by
    have hi : AnalyticAt ℝ insertA 0 := by
      dsimp only [insertA]
      exact (((analyticAt_fst.prod analyticAt_snd).prod analyticAt_const).prod
        analyticAt_const)
    exact (AnalyticAt.comp (f := insertA) (g := g) hg hi).contDiffAt
  have hgPProduct : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      (pa.1.2 * pa.2) ^ 2 * gP pa = 0 := by
    have hdeq := hinsertPT.eventually hderivEq
    have hAdeq := hinsertPT.eventually hAderivEq
    have hqd := hinsertPT.eventually hQDiff
    have hed := hinsertPT.eventually hEDiff
    have haD := hinsertPT.eventually hADiff
    have hbD := hinsertPT.eventually hBDiff
    have hcD := hinsertPT.eventually hCDiff
    filter_upwards [hdeq, hAdeq, hqd, hed, haD, hbD, hcD,
        hAvalueP', hlinearP] with pa hdeq hAdeq hqd hed haD hbD hcD hAval hzero
    have hcoordY : DifferentiableAt ℝ (fun x : X ↦ x.2 ^ 2)
        (insertP pa) := by fun_prop
    have htDiff : DifferentiableAt ℝ t (insertP pa) :=
      (htFD (insertP pa)).differentiableAt
    have hrhsAFD :=
      ((hcoordY.hasFDerivAt.mul hqd.hasFDerivAt).add
        (htDiff.hasFDerivAt.mul hed.hasFDerivAt))
    have hrhsAFDeriv := hrhsAFD.fderiv
    change fderiv ℝ rhsA (insertP pa) = _ at hrhsAFDeriv
    have htP : fderiv ℝ t (insertP pa) eP = pa.2 := by
      rw [(htFD (insertP pa)).fderiv]
      simp [insertP, eP, X, pL, aL]
    have hyP : fderiv ℝ (fun x : X ↦ x.2 ^ 2)
        (insertP pa) eP = 0 := by
      rw [(hasFDerivAt_snd.pow 2).fderiv]
      simp [insertP, eP, X]
    have hAcalc : fderiv ℝ A (insertP pa) eP =
        pa.2 * E (insertP pa) := by
      have heq := congrArg (fun L : X →L[ℝ] ℝ ↦ L eP) hAdeq
      rw [hrhsAFDeriv] at heq
      simp only [add_apply, smul_apply, smul_eq_mul] at heq
      rw [htP, hyP] at heq
      simp [rhsA, t, insertP, eP] at heq
      linarith
    have hrhsFD :=
      (((((hqFD (insertP pa)).pow 2).mul haD.hasFDerivAt).add
        (((hqFD (insertP pa)).mul (htFD (insertP pa))).mul
          hbD.hasFDerivAt)).add
            (((htFD (insertP pa)).pow 2).mul hcD.hasFDerivAt))
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertP pa) = _ at hrhsFDeriv
    have hcalc : fderiv ℝ rhs (insertP pa) eP =
        pa.1.2 * pa.2 * gP pa := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hAcalc]
      simp [rhs, q, t, insertP, eP, X, qL, pL, aL, gP, g] <;> ring
    have hzeroP := congrArg (fun L : X →L[ℝ] ℝ ↦ L eP) hzero
    rw [hdeq, hcalc] at hzeroP
    have hzeroP' : pa.1.2 * pa.2 * gP pa = 0 := by
      simpa using hzeroP
    calc
      (pa.1.2 * pa.2) ^ 2 * gP pa =
          (pa.1.2 * pa.2) * (pa.1.2 * pa.2 * gP pa) := by ring
      _ = 0 := by rw [hzeroP', mul_zero]
  have hgAProduct : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      (pp.1.2 * pp.2) ^ 2 * gA pp = 0 := by
    have hdeq := hinsertAT.eventually hderivEq
    have hAdeq := hinsertAT.eventually hAderivEq
    have hqd := hinsertAT.eventually hQDiff
    have hed := hinsertAT.eventually hEDiff
    have haD := hinsertAT.eventually hADiff
    have hbD := hinsertAT.eventually hBDiff
    have hcD := hinsertAT.eventually hCDiff
    filter_upwards [hdeq, hAdeq, hqd, hed, haD, hbD, hcD,
        hAvalueA', hlinearA] with pp hdeq hAdeq hqd hed haD hbD hcD hAval hzero
    have hcoordY : DifferentiableAt ℝ (fun x : X ↦ x.2 ^ 2)
        (insertA pp) := by fun_prop
    have htDiff : DifferentiableAt ℝ t (insertA pp) :=
      (htFD (insertA pp)).differentiableAt
    have hrhsAFD :=
      ((hcoordY.hasFDerivAt.mul hqd.hasFDerivAt).add
        (htDiff.hasFDerivAt.mul hed.hasFDerivAt))
    have hrhsAFDeriv := hrhsAFD.fderiv
    change fderiv ℝ rhsA (insertA pp) = _ at hrhsAFDeriv
    have htA : fderiv ℝ t (insertA pp) eA = pp.2 := by
      rw [(htFD (insertA pp)).fderiv]
      simp [insertA, eA, X, pL, aL]
    have hyA : fderiv ℝ (fun x : X ↦ x.2 ^ 2)
        (insertA pp) eA = 0 := by
      rw [(hasFDerivAt_snd.pow 2).fderiv]
      simp [insertA, eA, X]
    have hAcalc : fderiv ℝ A (insertA pp) eA =
        pp.2 * E (insertA pp) := by
      have heq := congrArg (fun L : X →L[ℝ] ℝ ↦ L eA) hAdeq
      rw [hrhsAFDeriv] at heq
      simp only [add_apply, smul_apply, smul_eq_mul] at heq
      rw [htA, hyA] at heq
      simp [rhsA, t, insertA, eA] at heq
      linarith
    have hrhsFD :=
      (((((hqFD (insertA pp)).pow 2).mul haD.hasFDerivAt).add
        (((hqFD (insertA pp)).mul (htFD (insertA pp))).mul
          hbD.hasFDerivAt)).add
            (((htFD (insertA pp)).pow 2).mul hcD.hasFDerivAt))
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertA pp) = _ at hrhsFDeriv
    have hcalc : fderiv ℝ rhs (insertA pp) eA =
        pp.1.2 * pp.2 * gA pp := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hAcalc]
      simp [rhs, q, t, insertA, eA, X, qL, pL, aL, gA, g] <;> ring
    have hzeroA := congrArg (fun L : X →L[ℝ] ℝ ↦ L eA) hzero
    rw [hdeq, hcalc] at hzeroA
    have hzeroA' : pp.1.2 * pp.2 * gA pp = 0 := by
      simpa using hzeroA
    calc
      (pp.1.2 * pp.2) ^ 2 * gA pp =
          (pp.1.2 * pp.2) * (pp.1.2 * pp.2 * gA pp) := by ring
      _ = 0 := by rw [hzeroA', mul_zero]
  have hgPZero : ∀ᶠ pa : (P × ℝ) × ℝ in nhds 0,
      gP pa = 0 :=
    eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero
      hgP hgPProduct
  have hgAZero : ∀ᶠ pp : (P × ℝ) × ℝ in nhds 0,
      gA pp = 0 :=
    eventually_eq_zero_of_contDiffAt_of_crossing_sq_mul_eq_zero
      hgA hgAProduct
  exact
    exists_analyticAt_independentFourProduct_pair_sq_decomposition_of_intermediate_data
      hB hC hE hQ hf hAdec
        (by simpa only [gP, g, q, insertP] using hgPZero)
        (by simpa only [gA, g, q, insertA] using hgAZero)

/-- The four-independent-normal square-division theorem.
Zero value and zero full first jet on the four planes
`(a,q)`, `(p,q)`, `(p,y)`, and `(a,y)` imply analytic square membership
in the fixed-union ideal `(p*a,y*q)^2`. -/
theorem
    exists_analyticAt_independentFourProduct_pair_sq_decomposition_of_all_plane_zeroJets
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {f : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hvalueAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      f ((((yp.1.1, 0), yp.2), 0), yp.1.2) = 0)
    (hlinearAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f ((((yp.1.1, 0), yp.2), 0), yp.1.2) = 0)
    (hvaluePQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      f ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0)
    (hlinearPQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0)
    (hvaluePY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      f (((qa.1, 0), qa.2), 0) = 0)
    (hlinearPY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f (((qa.1, 0), qa.2), 0) = 0)
    (hvalueAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      f (((qp.1, qp.2), 0), 0) = 0)
    (hlinearAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f (((qp.1, qp.2), 0), 0) = 0) :
    ∃ quad cross opposite : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : (((P × ℝ) × ℝ) × ℝ) × ℝ),
        f x = (x.2 * x.1.1.1.2) ^ 2 * quad x +
          (x.2 * x.1.1.1.2) * (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let X := (((P × ℝ) × ℝ) × ℝ) × ℝ
  let swap : X → X := fun x ↦
    ((((x.1.1.1.1, x.2), x.1.1.2), x.1.2), x.1.1.1.2)
  let g : X → ℝ := f ∘ swap
  have hPcoord : AnalyticAt ℝ (fun x : X ↦ x.1.1.1.1) 0 := by
    exact analyticAt_fst.comp
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))
  have hpcoord : AnalyticAt ℝ (fun x : X ↦ x.1.1.2) 0 := by
    exact analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have hacoord : AnalyticAt ℝ (fun x : X ↦ x.1.2) 0 := by
    exact analyticAt_snd.comp analyticAt_fst
  have hycoord : AnalyticAt ℝ (fun x : X ↦ x.1.1.1.2) 0 := by
    exact analyticAt_snd.comp
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))
  have hswap : AnalyticAt ℝ swap 0 := by
    dsimp only [swap]
    exact (((hPcoord.prod analyticAt_snd).prod hpcoord).prod hacoord).prod
      hycoord
  have hswap0 : swap 0 = (0 : X) := by
    rfl
  have hswapSelf (x : X) : swap (swap x) = x := by
    rfl
  have hswapDiff : Differentiable ℝ swap := by
    dsimp only [swap]
    fun_prop
  have hg : AnalyticAt ℝ g 0 := by
    have hout : AnalyticAt ℝ f (swap 0) := by
      rw [hswap0]
      exact hf
    exact AnalyticAt.comp (f := swap) (g := f) hout hswap
  have hfdiff : ∀ᶠ x in nhds (0 : X), DifferentiableAt ℝ f x :=
    hf.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt

  let insertAQ : (P × ℝ) × ℝ → X := fun yp ↦
    ((yp, 0), 0)
  let insertPQ : (P × ℝ) × ℝ → X := fun ya ↦
    (((ya.1, 0), ya.2), 0)
  have hinsertAQT : Tendsto insertAQ (nhds 0) (nhds (0 : X)) := by
    have hc : ContinuousAt insertAQ 0 := by
      dsimp only [insertAQ]
      fun_prop
    simpa only [show insertAQ 0 = (0 : X) by rfl] using hc.tendsto
  have hinsertPQT : Tendsto insertPQ (nhds 0) (nhds (0 : X)) := by
    have hc : ContinuousAt insertPQ 0 := by
      dsimp only [insertPQ]
      fun_prop
    simpa only [show insertPQ 0 = (0 : X) by rfl] using hc.tendsto
  have hswapAQT : Tendsto (fun yp ↦ swap (insertAQ yp))
      (nhds 0) (nhds (0 : X)) := by
    have hs := hswap.continuousAt.tendsto.comp hinsertAQT
    change Tendsto (swap ∘ insertAQ) (nhds 0) (nhds (0 : X))
    simpa only [hswap0] using hs
  have hswapPQT : Tendsto (fun ya ↦ swap (insertPQ ya))
      (nhds 0) (nhds (0 : X)) := by
    have hs := hswap.continuousAt.tendsto.comp hinsertPQT
    change Tendsto (swap ∘ insertPQ) (nhds 0) (nhds (0 : X))
    simpa only [hswap0] using hs
  have hgFullAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ g (insertAQ yp) = 0 := by
    have hdiff := hswapAQT.eventually hfdiff
    filter_upwards [hdiff, hlinearAQ] with yp hdiff hzero
    change fderiv ℝ (f ∘ swap) (insertAQ yp) = 0
    rw [fderiv_comp (insertAQ yp) hdiff hswapDiff.differentiableAt]
    have hz : fderiv ℝ f (swap (insertAQ yp)) = 0 := by
      simpa only [swap, insertAQ] using hzero
    rw [hz]
    exact ContinuousLinearMap.zero_comp _
  have hgFullPQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ g (insertPQ ya) = 0 := by
    have hdiff := hswapPQT.eventually hfdiff
    filter_upwards [hdiff, hlinearPQ] with ya hdiff hzero
    change fderiv ℝ (f ∘ swap) (insertPQ ya) = 0
    rw [fderiv_comp (insertPQ ya) hdiff hswapDiff.differentiableAt]
    have hz : fderiv ℝ f (swap (insertPQ ya)) = 0 := by
      simpa only [swap, insertPQ] using hzero
    rw [hz]
    exact ContinuousLinearMap.zero_comp _
  have hgValueAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      g (insertAQ yp) = 0 := by
    filter_upwards [hvalueAQ] with yp hzero
    simpa only [g, Function.comp_apply, swap, insertAQ] using hzero
  have hgValuePQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      g (insertPQ ya) = 0 := by
    filter_upwards [hvaluePQ] with ya hzero
    simpa only [g, Function.comp_apply, swap, insertPQ] using hzero

  let face : (((P × ℝ) × ℝ) × ℝ) → ℝ := fun z ↦
    g (z, 0)
  have hgdiff : ∀ᶠ x in nhds (0 : X), DifferentiableAt ℝ g x :=
    hg.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hfaceLinearAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ face (yp, 0) (0, 1) = 0 := by
    have hdiff := hinsertAQT.eventually hgdiff
    filter_upwards [hgFullAQ, hdiff] with yp hzero hgd
    let ins : (((P × ℝ) × ℝ) × ℝ) → X := fun z ↦
      (z, 0)
    have hi : DifferentiableAt ℝ ins (yp, 0) := by
      dsimp only [ins]
      fun_prop
    have hc := fderiv_comp (yp, (0 : ℝ)) hgd hi
    have hfun : face = g ∘ ins := rfl
    rw [hfun, hc, hzero]
    rfl
  have hfaceLinearPQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ face ((ya.1, 0), ya.2) (((0 : P × ℝ), 1), 0) = 0 := by
    have hdiff := hinsertPQT.eventually hgdiff
    filter_upwards [hgFullPQ, hdiff] with ya hzero hgd
    let ins : (((P × ℝ) × ℝ) × ℝ) → X := fun z ↦
      (z, 0)
    have hi : DifferentiableAt ℝ ins ((ya.1, 0), ya.2) := by
      dsimp only [ins]
      fun_prop
    have hc := fderiv_comp ((ya.1, 0), ya.2) hgd hi
    have hfun : face = g ∘ ins := rfl
    rw [hfun, hc, hzero]
    rfl
  have hprimaryAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ g (insertAQ yp) (0, 1) = 0 := by
    filter_upwards [hgFullAQ] with yp hzero
    rw [hzero]
    rfl
  have hprimaryPQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ g (insertPQ ya) (0, 1) = 0 := by
    filter_upwards [hgFullPQ] with ya hzero
    rw [hzero]
    rfl
  obtain ⟨Aq, Bq, Cq, hAq, hBq, hCq, hgdec⟩ :=
    exists_analyticAt_normalCrossing_pair_sq_decomposition_of_face_axis_jets
      (P := P × ℝ) hg
        (by simpa only [insertAQ] using hgValueAQ)
        (by simpa only [face] using hfaceLinearAQ)
        (by simpa only [insertPQ] using hgValuePQ)
        (by simpa only [face] using hfaceLinearPQ)
        (by simpa only [insertAQ] using hprimaryAQ)
        (by simpa only [insertPQ] using hprimaryPQ)
  let A : X → ℝ := Aq ∘ swap
  let B : X → ℝ := Bq ∘ swap
  let C : X → ℝ := Cq ∘ swap
  have hA : AnalyticAt ℝ A 0 := by
    have hout : AnalyticAt ℝ Aq (swap 0) := by
      rw [hswap0]
      exact hAq
    exact AnalyticAt.comp (f := swap) (g := Aq) hout hswap
  have hB : AnalyticAt ℝ B 0 := by
    have hout : AnalyticAt ℝ Bq (swap 0) := by
      rw [hswap0]
      exact hBq
    exact AnalyticAt.comp (f := swap) (g := Bq) hout hswap
  have hC : AnalyticAt ℝ C 0 := by
    have hout : AnalyticAt ℝ Cq (swap 0) := by
      rw [hswap0]
      exact hCq
    exact AnalyticAt.comp (f := swap) (g := Cq) hout hswap
  have hswapT : Tendsto swap (nhds (0 : X)) (nhds (0 : X)) := by
    have hs := hswap.continuousAt.tendsto
    simpa only [hswap0] using hs
  have hdec : ∀ᶠ x in nhds (0 : X),
      f x = x.1.1.1.2 ^ 2 * A x +
        x.1.1.1.2 * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x := by
    have hpull := hswapT.eventually hgdec
    filter_upwards [hpull] with x hx
    change g (swap x) = _ at hx
    have hleft : g (swap x) = f x := by
      change f (swap (swap x)) = f x
      rw [hswapSelf]
    rw [hleft] at hx
    simpa only [swap, A, B, C, Function.comp_apply] using hx
  exact
    exists_analyticAt_independentFourProduct_pair_sq_decomposition_of_remaining_zeroJets
      hA hB hC hdec hvaluePY hlinearPY hvalueAY hlinearAY

/-- Germ-interface form of the independent four-normal theorem. This is
the exact abstract output consumed by the recovered-source
argument: the first generator is `p*a` and the second is `y*q`. -/
theorem
    analyticPairSquareMembershipAt_independentFourProduct_of_all_plane_zeroJets
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {f : (((P × ℝ) × ℝ) × ℝ) × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hvalueAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      f ((((yp.1.1, 0), yp.2), 0), yp.1.2) = 0)
    (hlinearAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f ((((yp.1.1, 0), yp.2), 0), yp.1.2) = 0)
    (hvaluePQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      f ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0)
    (hlinearPQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0)
    (hvaluePY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      f (((qa.1, 0), qa.2), 0) = 0)
    (hlinearPY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f (((qa.1, 0), qa.2), 0) = 0)
    (hvalueAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      f (((qp.1, qp.2), 0), 0) = 0)
    (hlinearAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ f (((qp.1, qp.2), 0), 0) = 0) :
    AnalyticPairSquareMembershipAt f
      (fun x ↦ x.1.1.2 * x.1.2)
      (fun x ↦ x.2 * x.1.1.1.2) 0 := by
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdec⟩ :=
    exists_analyticAt_independentFourProduct_pair_sq_decomposition_of_all_plane_zeroJets
      hf hvalueAQ hlinearAQ hvaluePQ hlinearPQ hvaluePY hlinearPY
        hvalueAY hlinearAY
  have hpa : AnalyticAt ℝ
      (fun x : (((P × ℝ) × ℝ) × ℝ) × ℝ ↦
        x.1.1.2 * x.1.2) 0 := by
    exact (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).mul
      (analyticAt_snd.comp analyticAt_fst)
  have hyq : AnalyticAt ℝ
      (fun x : (((P × ℝ) × ℝ) × ℝ) × ℝ ↦
        x.2 * x.1.1.1.2) 0 := by
    exact analyticAt_snd.mul
      (analyticAt_snd.comp
        (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)))
  apply analyticPairSquareMembershipAt_of_explicit_decomposition
    hf hpa hyq hopposite hcross hquad
  filter_upwards [hdec] with x hx
  rw [hx]
  ring

/-! ## Transport through an independent-normal chart -/

/-- Coordinate-invariant form of the four-plane theorem.

The source chart has coordinates `(P,q,p,a,y)`. The two eventual
coordinate identities below are the generator
identifications

`z = p*a`, `s = y*q`.

Unlike a transport from the raw-current-normal square, this theorem asks
for the four fixed-union branch jets before it concludes square membership.
It is therefore suitable for a collision-safe analytic chart once the
generator lemma has been instantiated. -/
theorem
    analyticPairSquareMembershipAt_of_independentFourProduct_chart_zeroJets
    {E : Type*} {P : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {f z s : E → ℝ} {x₀ : E}
    {phi : ((((P × ℝ) × ℝ) × ℝ) × ℝ) → E}
    {psi : E → ((((P × ℝ) × ℝ) × ℝ) × ℝ)}
    (hphi : AnalyticAt ℝ phi 0) (hphi_zero : phi 0 = x₀)
    (hpsi : AnalyticAt ℝ psi x₀) (hpsi_base : psi x₀ = 0)
    (hright : ∀ᶠ x in nhds x₀, phi (psi x) = x)
    (hf : AnalyticAt ℝ f x₀) (hz : AnalyticAt ℝ z x₀)
    (hs : AnalyticAt ℝ s x₀)
    (hzcoord : ∀ᶠ x in nhds 0,
      z (phi x) = x.1.1.2 * x.1.2)
    (hscoord : ∀ᶠ x in nhds 0,
      s (phi x) = x.2 * x.1.1.1.2)
    (hvalueAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      f (phi ((((yp.1.1, 0), yp.2), 0), yp.1.2)) = 0)
    (hlinearAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ (f ∘ phi) ((((yp.1.1, 0), yp.2), 0), yp.1.2) = 0)
    (hvaluePQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      f (phi ((((ya.1.1, 0), 0), ya.2), ya.1.2)) = 0)
    (hlinearPQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ (f ∘ phi) ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0)
    (hvaluePY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      f (phi (((qa.1, 0), qa.2), 0)) = 0)
    (hlinearPY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ (f ∘ phi) (((qa.1, 0), qa.2), 0) = 0)
    (hvalueAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      f (phi (((qp.1, qp.2), 0), 0)) = 0)
    (hlinearAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ (f ∘ phi) (((qp.1, qp.2), 0), 0) = 0) :
    AnalyticPairSquareMembershipAt f z s x₀ := by
  let X := ((((P × ℝ) × ℝ) × ℝ) × ℝ)
  let g : X → ℝ := f ∘ phi
  have hphiAt : AnalyticAt ℝ f (phi 0) := by
    simpa only [hphi_zero] using hf
  have hg : AnalyticAt ℝ g 0 := hphiAt.comp hphi
  have hvalueAQ' : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      g ((((yp.1.1, 0), yp.2), 0), yp.1.2) = 0 := by
    simpa only [g, Function.comp_apply] using hvalueAQ
  have hvaluePQ' : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      g ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0 := by
    simpa only [g, Function.comp_apply] using hvaluePQ
  have hvaluePY' : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      g (((qa.1, 0), qa.2), 0) = 0 := by
    simpa only [g, Function.comp_apply] using hvaluePY
  have hvalueAY' : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      g (((qp.1, qp.2), 0), 0) = 0 := by
    simpa only [g, Function.comp_apply] using hvalueAY
  have hlinearAQ' : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ g ((((yp.1.1, 0), yp.2), 0), yp.1.2) = 0 := by
    simpa only [g] using hlinearAQ
  have hlinearPQ' : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ g ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0 := by
    simpa only [g] using hlinearPQ
  have hlinearPY' : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ g (((qa.1, 0), qa.2), 0) = 0 := by
    simpa only [g] using hlinearPY
  have hlinearAY' : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ g (((qp.1, qp.2), 0), 0) = 0 := by
    simpa only [g] using hlinearAY
  have hcoordinateSquare :=
    analyticPairSquareMembershipAt_independentFourProduct_of_all_plane_zeroJets
      hg hvalueAQ' hlinearAQ' hvaluePQ' hlinearPQ' hvaluePY'
        hlinearPY' hvalueAY' hlinearAY'
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdecomp⟩ :=
    hcoordinateSquare.toAnalyticData
  have hzphi : AnalyticAt ℝ (z ∘ phi) 0 := by
    have hzAt : AnalyticAt ℝ z (phi 0) := by
      simpa only [hphi_zero] using hz
    exact hzAt.comp hphi
  have hsphi : AnalyticAt ℝ (s ∘ phi) 0 := by
    have hsAt : AnalyticAt ℝ s (phi 0) := by
      simpa only [hphi_zero] using hs
    exact hsAt.comp hphi
  have hsourceSquare : AnalyticPairSquareMembershipAt
      g (z ∘ phi) (s ∘ phi) 0 := by
    apply analyticPairSquareMembershipAt_of_explicit_decomposition
      hg hzphi hsphi hquad hcross hopposite
    filter_upwards [hdecomp, hzcoord, hscoord] with x hx hzx hsx
    change g x =
      z (phi x) ^ 2 * quad x + z (phi x) * s (phi x) * cross x +
        s (phi x) ^ 2 * opposite x
    rw [hzx, hsx]
    exact hx
  exact hsourceSquare.of_analyticLocalRightInverse
    hpsi hpsi_base hright hf hz hs

/-- The upper exact-return source, pulled back to the concrete
chart, lies in the square of the pulled-back current-normal ideal.
Both terms use their own current/returned gaps on the same
exact return graph. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_of_lowerClearedIdealMembership
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hU : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot)
      (fun x ↦ sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot (sixNodeUpperFaceCoefficientUpperRawPoint x))
      (fun x ↦ sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot (sixNodeUpperFaceCoefficientUpperRawPoint x)) 0 := by
  have hraw :=
    (analyticPairSquareMembershipAt_sixNodeSignedEndpointRaw_exactReturnNormalized_pair_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared).2
  change AnalyticPairSquareMembershipAt
    (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
    (sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot ∘ sixNodeUpperFaceCoefficientUpperRawPoint)
    (sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot ∘ sixNodeUpperFaceCoefficientUpperRawPoint) 0
  exact hraw.toUpperFaceCoefficientConcreteChart

/-- The raw-normal square already discharges the complete
`(a,q)` branch of exceptional-face remainder in the physical upper chart. The only extra
point is that physical `q` differs from the raw upper normal by the current moving-root gap, which is a nonzero analytic unit near the base. -/
theorem
    eventually_sixNodeUpperFaceCoefficient_source_zeroJet_on_physicalAQ_of_lowerClearedIdealMembership
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hU : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot x = 0 ∧
        fderiv ℝ (sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot) x = 0 := by
  let rawPoint := sixNodeUpperFaceCoefficientUpperRawPoint
    (gamma := gamma) (beta := beta)
  let primary := fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦
    sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot (rawPoint x)
  let opposite := fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦
    sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot (rawPoint x)
  let gap := fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦
    sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot (rawPoint x)
  have hmem :=
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared
  have hjets :=
    eventually_value_and_fderiv_zero_on_common_zero_of_analyticPairSquareMembershipAt
      hmem
  have hgapA : AnalyticAt ℝ gap 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawCurrentGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawCurrentGap
          lam base gamma beta pivot) (rawPoint 0) := by
      rw [show rawPoint 0 = 0 by rfl]
      exact hout
    exact houtAt.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
  have hgap0 : gap 0 ≠ 0 := by
    have hne : lam beta - lam gamma ≠ 0 :=
      sub_ne_zero.mpr horder.ne'
    change sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot (rawPoint 0) ≠ 0
    rw [show rawPoint 0 = 0 by rfl]
    rw [sixNodeSignedEndpointUpperRawCurrentGap_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder]
    exact hne
  have hgapNe : ∀ᶠ x in nhds 0, gap x ≠ 0 :=
    hgapA.continuousAt (eventually_ne_nhds hgap0)
  filter_upwards [hjets, hgapNe] with x hx hgapx
  intro ha hq
  have hopposite : opposite x = 0 := by
    have heq : opposite x =
        -sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x := by
      simp [opposite, rawPoint, sixNodeUpperFaceCoefficientPhysicalA,
        sixNodeSignedEndpointUpperRawOppositeNormal,
        sixNodeSignedEndpointLowerRawPrimaryNormal,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]
    rw [heq, ha, neg_zero]
  have hprimary : primary x = 0 := by
    have hq' : -primary x / gap x = 0 := by
      simpa [sixNodeUpperFaceCoefficientPhysicalQ, primary, gap, rawPoint,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeSignedEndpointUpperRawCurrentGap,
        sixNodeSignedEndpointUpperRawCurrentRoot,
        sixNodeUpperFaceCoefficientCurrentUpperRoot,
        sixNodeUpperFaceCoefficientCurrentLowerRoot,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack] using hq
    have hneg : -primary x = 0 := (div_eq_zero_iff).mp hq' |>.resolve_right hgapx
    exact neg_eq_zero.mp hneg
  exact hx hprimary hopposite

/-- The first fixed-union generator in exceptional-face remainder is `p*a`, not merely the
raw current normal `a`. -/
def sixNodeUpperFaceCoefficientFixedLowerGenerator
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  x.1.2 * sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x

/-- The second fixed-union generator in exceptional-face remainder is `y*q`, not merely the
raw current normal `q`. -/
def sixNodeUpperFaceCoefficientFixedUpperGenerator
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  x.2 * sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x

/-! ## Source-specific completion of the fourth fixed-union branch -/

/-- Once a collision-safe analytic chart identifies its four active
coordinates with the physical variables `(q,p,a,y)`, the
exact-return `(a,q)` zero jet can be inserted into the abstract four-plane
division theorem. This leaves the three branches `(p,q)`, `(p,y)`, and `(a,y)`.

The hypothesis `hzeroAQ` is stated in the physical chart.
In the exact six-node application it is supplied by
`eventually_sixNodeUpperFaceCoefficient_source_zeroJet_on_physicalAQ_of_lowerClearedIdealMembership`;
thus this theorem never replaces the moving returned gap by a frozen one. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientFixedUnion_of_chart_three_zeroJets
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {phi : ((((P × ℝ) × ℝ) × ℝ) × ℝ) →
      SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    {psi : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      ((((P × ℝ) × ℝ) × ℝ) × ℝ)}
    (hphi : AnalyticAt ℝ phi 0) (hphi_zero : phi 0 = 0)
    (hpsi : AnalyticAt ℝ psi 0) (hpsi_base : psi 0 = 0)
    (hright : ∀ᶠ x in nhds 0, phi (psi x) = x)
    (hsource : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot) 0)
    (hphysicalA : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot) 0)
    (hphysicalQ : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot) 0)
    (hpcoord : ∀ᶠ x in nhds 0, (phi x).1.2 = x.1.1.2)
    (hycoord : ∀ᶠ x in nhds 0, (phi x).2 = x.2)
    (hacoord : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot (phi x) =
        x.1.2)
    (hqcoord : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot (phi x) =
        x.1.1.1.2)
    (hzeroAQ : ∀ᶠ x in
      nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x = 0 →
      sixNodeUpperFaceCoefficientRawSourceDifference
            lam base gamma beta pivot x = 0 ∧
        fderiv ℝ (sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot) x = 0)
    (hvaluePQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        (phi ((((ya.1.1, 0), 0), ya.2), ya.1.2)) = 0)
    (hlinearPQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ
        (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot ∘
          phi) ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0)
    (hvaluePY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        (phi (((qa.1, 0), qa.2), 0)) = 0)
    (hlinearPY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ
        (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot ∘
          phi) (((qa.1, 0), qa.2), 0) = 0)
    (hvalueAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        (phi (((qp.1, qp.2), 0), 0)) = 0)
    (hlinearAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ
        (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot ∘
          phi) (((qp.1, qp.2), 0), 0) = 0) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0 := by
  let X := ((((P × ℝ) × ℝ) × ℝ) × ℝ)
  let source := sixNodeUpperFaceCoefficientRawSourceDifference
    lam base gamma beta pivot
  let physicalA := sixNodeUpperFaceCoefficientPhysicalA
    lam base gamma beta pivot
  let physicalQ := sixNodeUpperFaceCoefficientPhysicalQ
    lam base gamma beta pivot
  let insertAQ : (P × ℝ) × ℝ → X := fun yp ↦
    ((((yp.1.1, 0), yp.2), 0), yp.1.2)
  have hinsertAQT : Tendsto insertAQ (nhds 0) (nhds (0 : X)) := by
    have hc : ContinuousAt insertAQ 0 := by
      dsimp only [insertAQ]
      fun_prop
    simpa only [show insertAQ 0 = (0 : X) by rfl] using hc.tendsto
  have hphiT : Tendsto phi (nhds (0 : X))
      (nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta)) := by
    simpa only [hphi_zero] using hphi.continuousAt.tendsto
  have hAQMapT : Tendsto (fun yp ↦ phi (insertAQ yp))
      (nhds 0)
      (nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta)) := by
    exact hphiT.comp hinsertAQT
  have hzeroAQPull := hAQMapT.eventually hzeroAQ
  have hacoordPull := hinsertAQT.eventually hacoord
  have hqcoordPull := hinsertAQT.eventually hqcoord
  have hphiDiff : ∀ᶠ x in nhds (0 : X), DifferentiableAt ℝ phi x :=
    hphi.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hsourceDiff : ∀ᶠ x in
      nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      DifferentiableAt ℝ source x :=
    hsource.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hphiDiffPull := hinsertAQT.eventually hphiDiff
  have hsourceDiffPull := hAQMapT.eventually hsourceDiff
  have hvalueAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      source (phi (insertAQ yp)) = 0 := by
    filter_upwards [hzeroAQPull, hacoordPull, hqcoordPull] with
      yp hzero ha hq
    exact (hzero (by simpa only [insertAQ] using ha)
      (by simpa only [insertAQ] using hq)).1
  have hlinearAQ : ∀ᶠ yp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ (source ∘ phi) (insertAQ yp) = 0 := by
    filter_upwards [hzeroAQPull, hacoordPull, hqcoordPull,
        hphiDiffPull, hsourceDiffPull] with yp hzero ha hq hpd hsd
    have hjet := (hzero (by simpa only [insertAQ] using ha)
      (by simpa only [insertAQ] using hq)).2
    rw [fderiv_comp (insertAQ yp) hsd hpd, hjet]
    exact ContinuousLinearMap.zero_comp _
  have hz : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientFixedLowerGenerator
        lam base gamma beta pivot) 0 := by
    exact (analyticAt_snd.comp analyticAt_fst).mul hphysicalA
  have hs : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientFixedUpperGenerator
        lam base gamma beta pivot) 0 := by
    exact analyticAt_snd.mul hphysicalQ
  have hzcoord : ∀ᶠ x in nhds (0 : X),
      sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot
          (phi x) = x.1.1.2 * x.1.2 := by
    filter_upwards [hpcoord, hacoord] with x hp ha
    simp only [sixNodeUpperFaceCoefficientFixedLowerGenerator, hp, ha]
  have hscoord : ∀ᶠ x in nhds (0 : X),
      sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot
          (phi x) = x.2 * x.1.1.1.2 := by
    filter_upwards [hycoord, hqcoord] with x hy hq
    simp only [sixNodeUpperFaceCoefficientFixedUpperGenerator, hy, hq]
  apply analyticPairSquareMembershipAt_of_independentFourProduct_chart_zeroJets
    hphi hphi_zero hpsi hpsi_base hright hsource hz hs hzcoord hscoord
      (by simpa only [source, insertAQ] using hvalueAQ)
      (by simpa only [source, insertAQ] using hlinearAQ)
      hvaluePQ hlinearPQ hvaluePY hlinearPY hvalueAY hlinearAY

/-- Exact-return specialization of the preceding boundary theorem. The
lower-cleared hypotheses supply analyticity and the complete
physical `(a,q)` zero jet. What remains visible in the interface is
exactly the collision-safe chart and the other three branch jets.
-/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientFixedUnion_of_lowerClearedIdealMembership_chart_three_zeroJets
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hU : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    {phi : ((((P × ℝ) × ℝ) × ℝ) × ℝ) →
      SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    {psi : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      ((((P × ℝ) × ℝ) × ℝ) × ℝ)}
    (hphi : AnalyticAt ℝ phi 0) (hphi_zero : phi 0 = 0)
    (hpsi : AnalyticAt ℝ psi 0) (hpsi_base : psi 0 = 0)
    (hright : ∀ᶠ x in nhds 0, phi (psi x) = x)
    (hpcoord : ∀ᶠ x in nhds 0, (phi x).1.2 = x.1.1.2)
    (hycoord : ∀ᶠ x in nhds 0, (phi x).2 = x.2)
    (hacoord : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot (phi x) =
        x.1.2)
    (hqcoord : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot (phi x) =
        x.1.1.1.2)
    (hvaluePQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        (phi ((((ya.1.1, 0), 0), ya.2), ya.1.2)) = 0)
    (hlinearPQ : ∀ᶠ ya : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ
        (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot ∘
          phi) ((((ya.1.1, 0), 0), ya.2), ya.1.2) = 0)
    (hvaluePY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        (phi (((qa.1, 0), qa.2), 0)) = 0)
    (hlinearPY : ∀ᶠ qa : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ
        (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot ∘
          phi) (((qa.1, 0), qa.2), 0) = 0)
    (hvalueAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        (phi (((qp.1, qp.2), 0), 0)) = 0)
    (hlinearAY : ∀ᶠ qp : (P × ℝ) × ℝ in nhds 0,
      fderiv ℝ
        (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot ∘
          phi) (((qp.1, qp.2), 0), 0) = 0) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0 := by
  let rawPoint := sixNodeUpperFaceCoefficientUpperRawPoint
    (gamma := gamma) (beta := beta)
  let primary := fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦
    sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot (rawPoint x)
  let opposite := fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦
    sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot (rawPoint x)
  let gap := fun x : SixNodeUpperFaceCoefficientConcreteChart gamma beta ↦
    sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot (rawPoint x)
  have hraw :=
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared
  have hsource : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot) 0 := hraw.1
  have hopposite : AnalyticAt ℝ opposite 0 := by
    simpa only [opposite, rawPoint] using hraw.2.2.1
  have hphysicalA : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot) 0 := by
    have heq : sixNodeUpperFaceCoefficientPhysicalA
        lam base gamma beta pivot = fun x ↦ -opposite x := by
      funext x
      simp [opposite, rawPoint, sixNodeUpperFaceCoefficientPhysicalA,
        sixNodeSignedEndpointUpperRawOppositeNormal,
        sixNodeSignedEndpointLowerRawPrimaryNormal,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]
    rw [heq]
    exact hopposite.neg
  have hprimary : AnalyticAt ℝ primary 0 := by
    simpa only [primary, rawPoint] using hraw.2.1
  have hgap : AnalyticAt ℝ gap 0 := by
    have hout := analyticAt_sixNodeSignedEndpointUpperRawCurrentGap
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointUpperRawCurrentGap
          lam base gamma beta pivot) (rawPoint 0) := by
      rw [show rawPoint 0 = 0 by rfl]
      exact hout
    exact houtAt.comp analyticAt_sixNodeUpperFaceCoefficientUpperRawPoint
  have hgap0 : gap 0 ≠ 0 := by
    have hne : lam beta - lam gamma ≠ 0 := sub_ne_zero.mpr horder.ne'
    change sixNodeSignedEndpointUpperRawCurrentGap
      lam base gamma beta pivot (rawPoint 0) ≠ 0
    rw [show rawPoint 0 = 0 by rfl]
    rw [sixNodeSignedEndpointUpperRawCurrentGap_origin
      hlam hdet henergy hgb hbaseGamma hbaseBeta horder]
    exact hne
  have hphysicalQ : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot) 0 := by
    have heq : sixNodeUpperFaceCoefficientPhysicalQ
        lam base gamma beta pivot = fun x ↦ -primary x / gap x := by
      funext x
      simp [primary, gap, rawPoint, sixNodeUpperFaceCoefficientPhysicalQ,
        sixNodeUpperFaceCoefficientUpperRawPoint,
        sixNodeSignedEndpointUpperRawCurrentGap,
        sixNodeSignedEndpointUpperRawCurrentRoot,
        sixNodeUpperFaceCoefficientCurrentUpperRoot,
        sixNodeUpperFaceCoefficientCurrentLowerRoot,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointTwoFaceReturnCoefficientSwap,
        sixNodeSignedEndpointUpperRawColonPack,
        sixNodeSignedEndpointLowerRawColonPack]
    rw [heq]
    exact hprimary.neg.div hgap hgap0
  have hzeroAQ :=
    eventually_sixNodeUpperFaceCoefficient_source_zeroJet_on_physicalAQ_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared
  exact
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientFixedUnion_of_chart_three_zeroJets
      hphi hphi_zero hpsi hpsi_base hright hsource hphysicalA hphysicalQ
        hpcoord hycoord hacoord hqcoord hzeroAQ hvaluePQ hlinearPQ
          hvaluePY hlinearPY hvalueAY hlinearAY

/-- The analytic endpoint unit used to replace the square of the first
signed amplitude by the lower-root gap factor. -/
def sixNodeUpperFaceCoefficientRecoveryUnit
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
    (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x)
    (sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot x)
    (sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot x)

/-! ## Exact signed parities in the concrete chart -/

theorem sixNodeUpperFaceCoefficientCurrentWeight_reflectFirst
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
        (analyticPairSquareReflectFirst x) =
      sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x := by
  rcases x with ⟨⟨v, p⟩, y⟩
  exact sixNodeSignedEndpointWeight_neg_lower base gamma beta pivot v p y

theorem sixNodeUpperFaceCoefficientCurrentWeight_reflectSecond
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
        (analyticPairSquareReflectSecond x) =
      sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot x := by
  rcases x with ⟨⟨v, p⟩, y⟩
  exact sixNodeSignedEndpointWeight_neg_upper base gamma beta pivot v p y

theorem sixNodeUpperFaceCoefficientPivotD_reflectFirst
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot
        (analyticPairSquareReflectFirst x) =
      sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x := by
  have hW := sixNodeUpperFaceCoefficientCurrentWeight_reflectFirst
    base gamma beta pivot x
  exact congrArg (fun w : Fin 6 → ℝ ↦
    (sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w) - lam 1) *
      (lam 2 - sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w))) hW

theorem sixNodeUpperFaceCoefficientPivotD_reflectSecond
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot
        (analyticPairSquareReflectSecond x) =
      sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x := by
  have hW := sixNodeUpperFaceCoefficientCurrentWeight_reflectSecond
    base gamma beta pivot x
  exact congrArg (fun w : Fin 6 → ℝ ↦
    (sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w) - lam 1) *
      (lam 2 - sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w))) hW

/-- The selected lower endpoint unit is analytic in the full concrete
two-face chart and has a positive value at its corner. -/
theorem analyticAt_sixNodeUpperFaceCoefficientRecoveryUnit_and_pos
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (horder : lam gamma < lam beta)
    (hH : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    AnalyticAt ℝ
        (sixNodeUpperFaceCoefficientRecoveryUnit
          lam base gamma beta pivot) 0 ∧
      0 < sixNodeUpperFaceCoefficientRecoveryUnit
        lam base gamma beta pivot 0 := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let rho : Raw → ℝ :=
    sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot
  let sigma : Raw → ℝ :=
    sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot
  let unit : Raw → ℝ :=
    sixNodeUpperFaceCoefficientRecoveryUnit lam base gamma beta pivot
  have hpack : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun x : Raw ↦
      (x.1.1, (x.1.2, x.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hW : AnalyticAt ℝ W 0 := by
    have hout := analyticAt_sixNodeSignedEndpointWeight
      base gamma beta pivot (pack 0)
    exact hout.comp hpack
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : AnalyticAt ℝ rho 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  have hsigma : AnalyticAt ℝ sigma 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpack
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeSignedEndpointCurrentLowerRoot_origin
      hord.injective hdet henergy hgb hbaseGamma hbaseBeta horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeSignedEndpointCurrentUpperRoot_origin
      hord.injective hdet henergy hgb hbaseGamma hbaseBeta horder
  have henergyA : AnalyticAt ℝ
      (fun x ↦ threeStepWeightEnergy lam (W x)) 0 := by
    have houter : AnalyticAt ℝ
        (fun w ↦ threeStepWeightEnergy lam w) (W 0) := by
      rw [hW0]
      exact analyticAt_threeStepWeightEnergy lam hdet
    exact AnalyticAt.comp
      (g := fun w ↦ threeStepWeightEnergy lam w) (f := W)
        houter hW
  have hevalA (i : Fin 6) : AnalyticAt ℝ
      (fun x ↦ (sixNodeCanonicalCubic lam (W x)).eval (lam i)) 0 := by
    have houter : AnalyticAt ℝ
        (fun w ↦ threeStepWeightEval lam w (lam i)) (W 0) := by
      rw [hW0]
      exact analyticAt_threeStepWeightEval lam hdet (lam i)
    rw [show (fun x ↦
        (sixNodeCanonicalCubic lam (W x)).eval (lam i)) =
      (fun w ↦ threeStepWeightEval lam w (lam i)) ∘ W by
        funext x
        exact sixNodeCanonicalCubic_eval lam (W x) (lam i)]
    exact AnalyticAt.comp
      (g := fun w ↦ threeStepWeightEval lam w (lam i)) (f := W)
        houter hW
  have hunitA : AnalyticAt ℝ unit 0 := by
    rcases hgamma with hgamma | hgamma
    · subst gamma
      change AnalyticAt ℝ
        (fun x ↦ threeStepWeightEnergy lam (W x) *
              sixNodeNodalWeight lam 1 * (sigma x - lam 1) /
            (sixNodeCanonicalCubic lam (W x)).eval (lam 1) /
          (lam 2 - rho x)) 0
      have hcubic :
          (sixNodeCanonicalCubic lam (W 0)).eval (lam 1) ≠ 0 := by
        rw [hW0]
        exact hP.2.1.ne'
      exact (((henergyA.mul analyticAt_const).mul
          (hsigma.sub analyticAt_const)).div (hevalA 1)
            hcubic).div
        (analyticAt_const.sub hrho)
          (by rw [hrho0]; exact sub_ne_zero.mpr hord.2.1.ne')
    · subst gamma
      change AnalyticAt ℝ
        (fun x ↦ threeStepWeightEnergy lam (W x) *
              sixNodeNodalWeight lam 2 * (lam 2 - sigma x) /
            (sixNodeCanonicalCubic lam (W x)).eval (lam 2) /
          (rho x - lam 1)) 0
      have hcubic :
          (sixNodeCanonicalCubic lam (W 0)).eval (lam 2) ≠ 0 := by
        rw [hW0]
        exact hP.2.2.1.ne'
      exact (((henergyA.mul analyticAt_const).mul
          (analyticAt_const.sub hsigma)).div (hevalA 2)
            hcubic).div
        (hrho.sub analyticAt_const)
          (by rw [hrho0]; exact sub_ne_zero.mpr hord.2.1.ne')
  have hunit0 : 0 < unit 0 := by
    have hpos := sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    simpa only [unit, sixNodeUpperFaceCoefficientRecoveryUnit, W, rho, sigma,
      hW0, hrho0, hsigma0] using hpos
  exact ⟨hunitA, hunit0⟩

/-- In the concrete two-face chart the lower signed amplitude is recovered
from the moving lower-root gap on a full neighbourhood, including
the zero-amplitude face. No punctured-chart or common-normal assumption is
used. -/
theorem eventually_sixNodeUpperFaceCoefficient_endpoint_recovery_full_neighborhood
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (horder : lam gamma < lam beta)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
      x.1.2 ^ 2 =
        sixNodeUpperFaceCoefficientRecoveryUnit lam base gamma beta pivot x *
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x := by
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun x ↦ (x.1.1, (x.1.2, x.2))
  let W : Raw → Fin 6 → ℝ :=
    sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let rho : Raw → ℝ :=
    sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot
  let sigma : Raw → ℝ :=
    sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun x : Raw ↦
      (x.1.1, (x.1.2, x.2)))
    fun_prop
  have hpackA : AnalyticAt ℝ pack 0 := by
    change AnalyticAt ℝ (fun x : Raw ↦
      (x.1.1, (x.1.2, x.2))) 0
    exact (analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hpack0]
    exact hpack.continuous.continuousAt.tendsto
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    have hout : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointWeight base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact (contDiff_sixNodeSignedEndpointWeight
        base gamma beta pivot).contDiffAt
    exact hout.comp 0 hpack.contDiffAt
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : AnalyticAt ℝ rho 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpackA
  have hsigma : AnalyticAt ℝ sigma 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp hpackA
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeSignedEndpointCurrentLowerRoot_origin
      hord.injective hdet henergy hgb hbaseGamma hbaseBeta horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeSignedEndpointCurrentUpperRoot_origin
      hord.injective hdet henergy hgb hbaseGamma hbaseBeta horder
  have hregular := hpackT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have hrootOrder : ∀ᶠ x in nhds 0, rho x < sigma x := by
    have hcont := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma 0 - rho 0 := by
      rw [hsigma0, hrho0]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with x hx
    exact sub_pos.mp hx
  have hcubicBase :
      (sixNodeCanonicalCubic lam base).eval (lam gamma) ≠ 0 := by
    rcases hgamma with hgamma | hgamma
    · subst gamma
      exact hP.2.1.ne'
    · subst gamma
      exact hP.2.2.1.ne'
  have hcubicCont : ContinuousAt
      (fun x ↦ (sixNodeCanonicalCubic lam (W x)).eval (lam gamma)) 0 := by
    exact continuousAt_sixNodeCanonicalCubic_eval_comp hW.continuousAt
      continuousAt_const (by simpa only [hW0] using hdet)
  have hcubicNe : ∀ᶠ x in nhds 0,
      (sixNodeCanonicalCubic lam (W x)).eval (lam gamma) ≠ 0 := by
    have hbase :
        (sixNodeCanonicalCubic lam (W 0)).eval (lam gamma) ≠ 0 := by
      simpa only [hW0] using hcubicBase
    exact hcubicCont (eventually_ne_nhds hbase)
  have hrhoAway : ∀ᶠ x in nhds 0,
      (gamma = 1 ∧ rho x ≠ lam 2) ∨
        (gamma = 2 ∧ rho x ≠ lam 1) := by
    rcases hgamma with hgamma | hgamma
    · have hbase : rho 0 ≠ lam 2 := by
        rw [hrho0, hgamma]
        exact ne_of_lt hord.2.1
      have hne := hrho.continuousAt (eventually_ne_nhds hbase)
      filter_upwards [hne] with x hx
      exact Or.inl ⟨hgamma, hx⟩
    · have hbase : rho 0 ≠ lam 1 := by
        rw [hrho0, hgamma]
        exact ne_of_gt hord.2.1
      have hne := hrho.continuousAt (eventually_ne_nhds hbase)
      filter_upwards [hne] with x hx
      exact Or.inr ⟨hgamma, hx⟩
  filter_upwards [hregular, hrootOrder, hcubicNe, hrhoAway] with
      x hreg hrs hcubic haway
  let w := W x
  let rhoX := rho x
  let sigmaX := sigma x
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hord.injective hreg.1 hreg.2.1
  have hKroots : K =
      (Polynomial.X - Polynomial.C rhoX) *
        (Polynomial.X - Polynomial.C sigmaX) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hweight : w gamma = x.1.2 ^ 2 := by
    simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, pack] using
      sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp (pack x)
  have hrecover : w gamma =
      sixNodeLowerRootGapWeight lam rhoX *
        sixNodeExplicitLowerEndpointRecoveryUnit gamma lam w rhoX sigmaX := by
    rcases haway with ⟨hgamma, haway⟩ | ⟨hgamma, haway⟩
    · subst gamma
      simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack, pack,
        sixNodeExplicitLowerEndpointRecoveryUnit] using
        weight_one_eq_lowerGap_mul_explicitLeftEndpointRecoveryUnit
          hord.injective hreg.1 hreg.2.1 hKroots hcubic haway
    · subst gamma
      simpa [w, W, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack, pack,
        sixNodeExplicitLowerEndpointRecoveryUnit] using
        weight_two_eq_lowerGap_mul_explicitRightEndpointRecoveryUnit
          hord.injective hreg.1 hreg.2.1 hKroots hcubic haway
  rw [hweight] at hrecover
  simpa [sixNodeUpperFaceCoefficientRecoveryUnit, sixNodeUpperFaceCoefficientPivotD,
    sixNodeLowerRootGapWeight, w, W, rhoX, rho, sigmaX, sigma,
    mul_comm] using hrecover

theorem sixNodeUpperFaceCoefficientPhysicalA_reflectFirst
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot
        (analyticPairSquareReflectFirst x) =
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x := by
  have hW := sixNodeUpperFaceCoefficientCurrentWeight_reflectFirst
    base gamma beta pivot x
  exact congrArg (fun w : Fin 6 → ℝ ↦
    -(sixNodeExplicitFactorNormal lam w).eval
      (sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w))) hW

theorem sixNodeUpperFaceCoefficientPhysicalA_reflectSecond
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot
        (analyticPairSquareReflectSecond x) =
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x := by
  have hW := sixNodeUpperFaceCoefficientCurrentWeight_reflectSecond
    base gamma beta pivot x
  exact congrArg (fun w : Fin 6 → ℝ ↦
    -(sixNodeExplicitFactorNormal lam w).eval
      (sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w))) hW

theorem sixNodeUpperFaceCoefficientPhysicalQ_reflectFirst
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot
        (analyticPairSquareReflectFirst x) =
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x := by
  have hW := sixNodeUpperFaceCoefficientCurrentWeight_reflectFirst
    base gamma beta pivot x
  exact congrArg (fun w : Fin 6 → ℝ ↦
    -(sixNodeExplicitFactorNormal lam w).eval
        (sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) /
      (sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w) -
        sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w))) hW

theorem sixNodeUpperFaceCoefficientPhysicalQ_reflectSecond
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot
        (analyticPairSquareReflectSecond x) =
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x := by
  have hW := sixNodeUpperFaceCoefficientCurrentWeight_reflectSecond
    base gamma beta pivot x
  exact congrArg (fun w : Fin 6 → ℝ ↦
    -(sixNodeExplicitFactorNormal lam w).eval
        (sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) /
      (sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w) -
        sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w))) hW

theorem sixNodeUpperFaceCoefficientReturnedPhysicalQ_reflectFirst
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientReturnedPhysicalQ lam base gamma beta pivot
        (analyticPairSquareReflectFirst x) =
      sixNodeUpperFaceCoefficientReturnedPhysicalQ lam base gamma beta pivot x := by
  have hW := sixNodeUpperFaceCoefficientCurrentWeight_reflectFirst
    base gamma beta pivot x
  exact congrArg (fun w : Fin 6 → ℝ ↦
    -sixNodeActualWeightMovingUpperRootNormalReturn lam w /
      (sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)) -
        sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)))) hW

theorem sixNodeUpperFaceCoefficientReturnedPhysicalQ_reflectSecond
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientReturnedPhysicalQ lam base gamma beta pivot
        (analyticPairSquareReflectSecond x) =
      sixNodeUpperFaceCoefficientReturnedPhysicalQ lam base gamma beta pivot x := by
  have hW := sixNodeUpperFaceCoefficientCurrentWeight_reflectSecond
    base gamma beta pivot x
  exact congrArg (fun w : Fin 6 → ℝ ↦
    -sixNodeActualWeightMovingUpperRootNormalReturn lam w /
      (sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)) -
        sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)))) hW

theorem sixNodeUpperFaceCoefficientRawSourceDifference_reflectFirst
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        (analyticPairSquareReflectFirst x) =
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x := by
  unfold sixNodeUpperFaceCoefficientRawSourceDifference
  rw [sixNodeUpperFaceCoefficientReturnedPhysicalQ_reflectFirst,
    sixNodeUpperFaceCoefficientPhysicalQ_reflectFirst]

theorem sixNodeUpperFaceCoefficientRawSourceDifference_reflectSecond
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
        (analyticPairSquareReflectSecond x) =
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x := by
  unfold sixNodeUpperFaceCoefficientRawSourceDifference
  rw [sixNodeUpperFaceCoefficientReturnedPhysicalQ_reflectSecond,
    sixNodeUpperFaceCoefficientPhysicalQ_reflectSecond]

theorem sixNodeUpperFaceCoefficientFixedLowerGenerator_reflectFirst
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot
        (analyticPairSquareReflectFirst x) =
      -sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot x := by
  rw [sixNodeUpperFaceCoefficientFixedLowerGenerator,
    sixNodeUpperFaceCoefficientFixedLowerGenerator,
    sixNodeUpperFaceCoefficientPhysicalA_reflectFirst]
  simp [analyticPairSquareReflectFirst]

theorem sixNodeUpperFaceCoefficientFixedLowerGenerator_reflectSecond
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot
        (analyticPairSquareReflectSecond x) =
      sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot x := by
  rw [sixNodeUpperFaceCoefficientFixedLowerGenerator,
    sixNodeUpperFaceCoefficientFixedLowerGenerator,
    sixNodeUpperFaceCoefficientPhysicalA_reflectSecond]
  rfl

theorem sixNodeUpperFaceCoefficientFixedUpperGenerator_reflectFirst
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot
        (analyticPairSquareReflectFirst x) =
      sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot x := by
  rw [sixNodeUpperFaceCoefficientFixedUpperGenerator,
    sixNodeUpperFaceCoefficientFixedUpperGenerator,
    sixNodeUpperFaceCoefficientPhysicalQ_reflectFirst]
  rfl

theorem sixNodeUpperFaceCoefficientFixedUpperGenerator_reflectSecond
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot
        (analyticPairSquareReflectSecond x) =
      -sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot x := by
  rw [sixNodeUpperFaceCoefficientFixedUpperGenerator,
    sixNodeUpperFaceCoefficientFixedUpperGenerator,
    sixNodeUpperFaceCoefficientPhysicalQ_reflectSecond]
  simp [analyticPairSquareReflectSecond]

/-! ## Descent from the fixed-union square to recovered form -/

/-- Once the stronger fixed-union square `(p*a,y*q)^2` and the
endpoint recovery `p²=u*d_theta` are available, the exact-return source has
the three-term recovered form. This statement intentionally does
not infer fixed-union membership from the weaker raw-normal square proved
above. -/
theorem
    exists_sixNodeUpperFaceCoefficient_recovered_decomposition_of_fixedUnionSquare
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hfixedUnion : AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0)
    {u : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hu : AnalyticAt ℝ u 0)
    (hrecovery : ∀ᶠ x in nhds 0,
      x.1.2 ^ 2 = u x *
        sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x) :
    ∃ coeffA coeffMixed f₂ :
        SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ,
      AnalyticAt ℝ coeffA 0 ∧ AnalyticAt ℝ coeffMixed 0 ∧
      AnalyticAt ℝ f₂ 0 ∧
      ∀ᶠ x in nhds 0,
        sixNodeUpperFaceCoefficientRawSourceDifference
              lam base gamma beta pivot x =
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x ^ 2 * coeffA x +
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x * coeffMixed x +
          x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x ^ 2 * f₂ x := by
  apply hfixedUnion.exists_recovered_separately_even_decomposition
      (u := u)
      (a := sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot)
      (q := sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot)
      (d := sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot)
  · exact Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientRawSourceDifference_reflectFirst
        lam base gamma beta pivot x
  · exact Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientRawSourceDifference_reflectSecond
        lam base gamma beta pivot x
  · exact Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientFixedLowerGenerator_reflectFirst
        lam base gamma beta pivot x
  · exact Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientFixedLowerGenerator_reflectSecond
        lam base gamma beta pivot x
  · exact Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientFixedUpperGenerator_reflectFirst
        lam base gamma beta pivot x
  · exact Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientFixedUpperGenerator_reflectSecond
        lam base gamma beta pivot x
  · exact hu
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact hrecovery

/-- Signed version of the preceding recovery step. The hypothesis
`hquad_neg` is precisely the still-separate leading-sign
input. The algebraic recovery multiplies it by the positive endpoint unit,
so the recovered coefficient has the manuscript sign `coeffA 0 < 0`. -/
theorem
    exists_sixNodeUpperFaceCoefficient_signed_recovered_decomposition
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {quad mixed opposite u :
      SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hquad : AnalyticAt ℝ quad 0)
    (hmixed : AnalyticAt ℝ mixed 0)
    (hopposite : AnalyticAt ℝ opposite 0)
    (hfixedUnionDecomposition : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
        sixNodeUpperFaceCoefficientFixedLowerGenerator
              lam base gamma beta pivot x ^ 2 * quad x +
          sixNodeUpperFaceCoefficientFixedLowerGenerator
              lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientFixedUpperGenerator
              lam base gamma beta pivot x *
            (x.1.2 * x.2 * mixed x) +
          sixNodeUpperFaceCoefficientFixedUpperGenerator
              lam base gamma beta pivot x ^ 2 * opposite x)
    (hu : AnalyticAt ℝ u 0) (hu_pos : 0 < u 0)
    (hrecovery : ∀ᶠ x in nhds 0,
      x.1.2 ^ 2 = u x *
        sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x)
    (hquad_neg : quad 0 < 0) :
    ∃ coeffA coeffMixed f₂ :
        SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ,
      AnalyticAt ℝ coeffA 0 ∧ coeffA 0 < 0 ∧
      AnalyticAt ℝ coeffMixed 0 ∧ AnalyticAt ℝ f₂ 0 ∧
      ∀ᶠ x in nhds 0,
        sixNodeUpperFaceCoefficientRawSourceDifference
              lam base gamma beta pivot x =
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x ^ 2 * coeffA x +
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x * coeffMixed x +
          x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x ^ 2 * f₂ x := by
  let coeffA : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ :=
    fun x ↦ u x * quad x
  let coeffMixed : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ :=
    fun x ↦ u x * mixed x
  refine ⟨coeffA, coeffMixed, opposite, hu.mul hquad, ?_,
    hu.mul hmixed, hopposite, ?_⟩
  · dsimp only [coeffA]
    exact mul_neg_of_pos_of_neg hu_pos hquad_neg
  · filter_upwards [hfixedUnionDecomposition, hrecovery] with x hx hrec
    rw [hx]
    simp only [sixNodeUpperFaceCoefficientFixedLowerGenerator,
      sixNodeUpperFaceCoefficientFixedUpperGenerator]
    calc
      (x.1.2 * sixNodeUpperFaceCoefficientPhysicalA
              lam base gamma beta pivot x) ^ 2 * quad x +
            x.1.2 * sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x *
              (x.2 * sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x) *
              (x.1.2 * x.2 * mixed x) +
            (x.2 * sixNodeUpperFaceCoefficientPhysicalQ
              lam base gamma beta pivot x) ^ 2 * opposite x =
          x.1.2 ^ 2 *
                sixNodeUpperFaceCoefficientPhysicalA
                  lam base gamma beta pivot x ^ 2 * quad x +
            x.1.2 ^ 2 * x.2 ^ 2 *
                sixNodeUpperFaceCoefficientPhysicalA
                  lam base gamma beta pivot x *
                sixNodeUpperFaceCoefficientPhysicalQ
                  lam base gamma beta pivot x * mixed x +
            x.2 ^ 2 *
                sixNodeUpperFaceCoefficientPhysicalQ
                  lam base gamma beta pivot x ^ 2 * opposite x := by ring
      _ = _ := by
        rw [hrec]
        dsimp only [coeffA, coeffMixed]
        ring

/-! ## Parity-preserving selection of the recovered coefficients -/

/-- Reynolds average for the two independent signed endpoint reflections. -/
def sixNodeUpperFaceCoefficientReynolds
    {gamma beta : Fin 6}
    (g : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  (g x + g (analyticPairSquareReflectFirst x) +
      g (analyticPairSquareReflectSecond x) +
      g (analyticPairSquareReflectFirst
        (analyticPairSquareReflectSecond x))) / 4

theorem analyticAt_sixNodeUpperFaceCoefficientReynolds
    {gamma beta : Fin 6}
    {g : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (sixNodeUpperFaceCoefficientReynolds g) 0 := by
  let r₁ := analyticPairSquareReflectFirst
    (P := sixNodeSignedEndpointRetainedTangent gamma beta)
  let r₂ := analyticPairSquareReflectSecond
    (P := sixNodeSignedEndpointRetainedTangent gamma beta)
  have hr₁ : AnalyticAt ℝ r₁ 0 := analyticAt_analyticPairSquareReflectFirst
  have hr₂ : AnalyticAt ℝ r₂ 0 := analyticAt_analyticPairSquareReflectSecond
  have hr₁0 : r₁ 0 = 0 := analyticPairSquareReflectFirst_zero
  have hr₂0 : r₂ 0 = 0 := analyticPairSquareReflectSecond_zero
  have hg₁ : AnalyticAt ℝ (fun x ↦ g (r₁ x)) 0 := by
    have hout : AnalyticAt ℝ g (r₁ 0) := by simpa only [hr₁0] using hg
    exact hout.comp hr₁
  have hg₂ : AnalyticAt ℝ (fun x ↦ g (r₂ x)) 0 := by
    have hout : AnalyticAt ℝ g (r₂ 0) := by simpa only [hr₂0] using hg
    exact hout.comp hr₂
  have hr₁r₂ : AnalyticAt ℝ (fun x ↦ r₁ (r₂ x)) 0 := by
    have hout : AnalyticAt ℝ r₁ (r₂ 0) := by
      simpa only [hr₂0] using hr₁
    exact hout.comp hr₂
  have hg₁₂ : AnalyticAt ℝ (fun x ↦ g (r₁ (r₂ x))) 0 := by
    have hzero : r₁ (r₂ 0) = 0 := by rw [hr₂0, hr₁0]
    have hout : AnalyticAt ℝ g (r₁ (r₂ 0)) := by
      simpa only [hzero] using hg
    exact AnalyticAt.comp (g := g) (f := fun x ↦ r₁ (r₂ x))
      hout hr₁r₂
  change AnalyticAt ℝ
    (fun x ↦ (g x + g (r₁ x) + g (r₂ x) + g (r₁ (r₂ x))) /
      4) 0
  exact (((hg.add hg₁).add hg₂).add hg₁₂).div_const

theorem sixNodeUpperFaceCoefficientReynolds_reflectFirst
    {gamma beta : Fin 6}
    (g : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientReynolds g
        (analyticPairSquareReflectFirst x) =
      sixNodeUpperFaceCoefficientReynolds g x := by
  rcases x with ⟨⟨v, p⟩, y⟩
  simp [sixNodeUpperFaceCoefficientReynolds,
    analyticPairSquareReflectFirst, analyticPairSquareReflectSecond]
  ring

theorem sixNodeUpperFaceCoefficientReynolds_reflectSecond
    {gamma beta : Fin 6}
    (g : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    sixNodeUpperFaceCoefficientReynolds g
        (analyticPairSquareReflectSecond x) =
      sixNodeUpperFaceCoefficientReynolds g x := by
  rcases x with ⟨⟨v, p⟩, y⟩
  simp [sixNodeUpperFaceCoefficientReynolds,
    analyticPairSquareReflectFirst, analyticPairSquareReflectSecond]
  ring

theorem sixNodeUpperFaceCoefficientReynolds_zero
    {gamma beta : Fin 6}
    (g : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ) :
    sixNodeUpperFaceCoefficientReynolds g 0 = g 0 := by
  simp [sixNodeUpperFaceCoefficientReynolds]
  ring

/-- Every signed recovered decomposition can be replaced by one using the
same three selected Reynolds coefficients, each separately even in the two
signed amplitudes. The leading value is unchanged, hence its strict
negative sign is preserved. In particular the displayed `f₂` is the
coefficient later sampled by the adapted quotient. -/
theorem
    exists_sixNodeUpperFaceCoefficient_separatelyEven_signed_recovered_decomposition
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {coeffA coeffMixed f₂ :
      SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference
            lam base gamma beta pivot x =
        sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalA
              lam base gamma beta pivot x ^ 2 * coeffA x +
        sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
            sixNodeUpperFaceCoefficientPhysicalA
              lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalQ
              lam base gamma beta pivot x * coeffMixed x +
        x.2 ^ 2 *
            sixNodeUpperFaceCoefficientPhysicalQ
              lam base gamma beta pivot x ^ 2 * f₂ x) :
    ∃ coeffAEven coeffMixedEven f₂Even :
        SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ,
      AnalyticAt ℝ coeffAEven 0 ∧ coeffAEven 0 < 0 ∧
      AnalyticAt ℝ coeffMixedEven 0 ∧ AnalyticAt ℝ f₂Even 0 ∧
      (fun x ↦ coeffAEven (analyticPairSquareReflectFirst x))
          =ᶠ[nhds 0] coeffAEven ∧
      (fun x ↦ coeffAEven (analyticPairSquareReflectSecond x))
          =ᶠ[nhds 0] coeffAEven ∧
      (fun x ↦ coeffMixedEven (analyticPairSquareReflectFirst x))
          =ᶠ[nhds 0] coeffMixedEven ∧
      (fun x ↦ coeffMixedEven (analyticPairSquareReflectSecond x))
          =ᶠ[nhds 0] coeffMixedEven ∧
      (fun x ↦ f₂Even (analyticPairSquareReflectFirst x))
          =ᶠ[nhds 0] f₂Even ∧
      (fun x ↦ f₂Even (analyticPairSquareReflectSecond x))
          =ᶠ[nhds 0] f₂Even ∧
      ∀ᶠ x in nhds 0,
        sixNodeUpperFaceCoefficientRawSourceDifference
              lam base gamma beta pivot x =
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x ^ 2 * coeffAEven x +
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x * coeffMixedEven x +
          x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x ^ 2 * f₂Even x := by
  let r₁ := analyticPairSquareReflectFirst
    (P := sixNodeSignedEndpointRetainedTangent gamma beta)
  let r₂ := analyticPairSquareReflectSecond
    (P := sixNodeSignedEndpointRetainedTangent gamma beta)
  let coeffAEven := sixNodeUpperFaceCoefficientReynolds coeffA
  let coeffMixedEven := sixNodeUpperFaceCoefficientReynolds coeffMixed
  let f₂Even := sixNodeUpperFaceCoefficientReynolds f₂
  have hcoeffAEven : AnalyticAt ℝ coeffAEven 0 :=
    analyticAt_sixNodeUpperFaceCoefficientReynolds hcoeffA
  have hcoeffMixedEven : AnalyticAt ℝ coeffMixedEven 0 :=
    analyticAt_sixNodeUpperFaceCoefficientReynolds hcoeffMixed
  have hf₂Even : AnalyticAt ℝ f₂Even 0 :=
    analyticAt_sixNodeUpperFaceCoefficientReynolds hf₂
  have hcoeffAEven_neg : coeffAEven 0 < 0 := by
    rw [show coeffAEven 0 = coeffA 0 by
      exact sixNodeUpperFaceCoefficientReynolds_zero coeffA]
    exact hcoeffA_neg
  have hr₁T : Tendsto r₁ (nhds 0) (nhds 0) := by
    simpa only [r₁, analyticPairSquareReflectFirst_zero] using
      (analyticAt_analyticPairSquareReflectFirst
        (P := sixNodeSignedEndpointRetainedTangent gamma beta)).continuousAt.tendsto
  have hr₂T : Tendsto r₂ (nhds 0) (nhds 0) := by
    simpa only [r₂, analyticPairSquareReflectSecond_zero] using
      (analyticAt_analyticPairSquareReflectSecond
        (P := sixNodeSignedEndpointRetainedTangent gamma beta)).continuousAt.tendsto
  have hr₁r₂T : Tendsto (fun x ↦ r₁ (r₂ x)) (nhds 0) (nhds 0) :=
    hr₁T.comp hr₂T
  have hdecomp₁ := hr₁T.eventually hdecomp
  have hdecomp₂ := hr₂T.eventually hdecomp
  have hdecomp₁₂ := hr₁r₂T.eventually hdecomp
  refine ⟨coeffAEven, coeffMixedEven, f₂Even,
    hcoeffAEven, hcoeffAEven_neg, hcoeffMixedEven, hf₂Even,
    Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientReynolds_reflectFirst coeffA x,
    Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientReynolds_reflectSecond coeffA x,
    Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientReynolds_reflectFirst coeffMixed x,
    Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientReynolds_reflectSecond coeffMixed x,
    Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientReynolds_reflectFirst f₂ x,
    Filter.Eventually.of_forall fun x ↦
      sixNodeUpperFaceCoefficientReynolds_reflectSecond f₂ x, ?_⟩
  filter_upwards [hdecomp, hdecomp₁, hdecomp₂, hdecomp₁₂] with
      x hx hx₁ hx₂ hx₁₂
  have hx₁' : sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot x =
      sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
          sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x ^ 2 *
            coeffA (r₁ x) +
      sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
          sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x *
          sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x *
            coeffMixed (r₁ x) +
      x.2 ^ 2 * sixNodeUpperFaceCoefficientPhysicalQ
          lam base gamma beta pivot x ^ 2 * f₂ (r₁ x) := by
    dsimp only [r₁] at hx₁ ⊢
    rw [sixNodeUpperFaceCoefficientRawSourceDifference_reflectFirst,
      sixNodeUpperFaceCoefficientPivotD_reflectFirst,
      sixNodeUpperFaceCoefficientPhysicalA_reflectFirst,
      sixNodeUpperFaceCoefficientPhysicalQ_reflectFirst] at hx₁
    simpa only [analyticPairSquareReflectFirst, neg_sq] using hx₁
  have hx₂' : sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot x =
      sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
          sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x ^ 2 *
            coeffA (r₂ x) +
      sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
          sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x *
          sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x *
            coeffMixed (r₂ x) +
      x.2 ^ 2 * sixNodeUpperFaceCoefficientPhysicalQ
          lam base gamma beta pivot x ^ 2 * f₂ (r₂ x) := by
    dsimp only [r₂] at hx₂ ⊢
    rw [sixNodeUpperFaceCoefficientRawSourceDifference_reflectSecond,
      sixNodeUpperFaceCoefficientPivotD_reflectSecond,
      sixNodeUpperFaceCoefficientPhysicalA_reflectSecond,
      sixNodeUpperFaceCoefficientPhysicalQ_reflectSecond] at hx₂
    simpa only [analyticPairSquareReflectSecond, neg_sq] using hx₂
  have hx₁₂' : sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot x =
      sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
          sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x ^ 2 *
            coeffA (r₁ (r₂ x)) +
      sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
          sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x *
          sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x *
            coeffMixed (r₁ (r₂ x)) +
      x.2 ^ 2 * sixNodeUpperFaceCoefficientPhysicalQ
          lam base gamma beta pivot x ^ 2 * f₂ (r₁ (r₂ x)) := by
    dsimp only [r₁, r₂] at hx₁₂ ⊢
    rw [sixNodeUpperFaceCoefficientRawSourceDifference_reflectFirst,
      sixNodeUpperFaceCoefficientRawSourceDifference_reflectSecond,
      sixNodeUpperFaceCoefficientPivotD_reflectFirst,
      sixNodeUpperFaceCoefficientPivotD_reflectSecond,
      sixNodeUpperFaceCoefficientPhysicalA_reflectFirst,
      sixNodeUpperFaceCoefficientPhysicalA_reflectSecond,
      sixNodeUpperFaceCoefficientPhysicalQ_reflectFirst,
      sixNodeUpperFaceCoefficientPhysicalQ_reflectSecond] at hx₁₂
    simpa only [analyticPairSquareReflectFirst,
      analyticPairSquareReflectSecond, neg_sq] using hx₁₂
  dsimp only [coeffAEven, coeffMixedEven, f₂Even,
    sixNodeUpperFaceCoefficientReynolds]
  linear_combination (hx + hx₁' + hx₂' + hx₁₂') / 4

/-- Fixed-slice form of the exact selected `f₂`.  The function is not
renamed or replaced: its restriction to the common signed-amplitude fixed
set is `fixed`, and the displayed analytic square corrections recover the
same `f₂` on a full neighbourhood. -/
theorem exists_sixNodeUpperFaceCoefficient_selectedF₂_fixedSlice
    {gamma beta : Fin 6}
    {f₂ : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hf₂First : (fun x ↦ f₂ (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f₂)
    (hf₂Second : (fun x ↦ f₂ (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f₂) :
    ∃ fixed : sixNodeSignedEndpointRetainedTangent gamma beta → ℝ,
      ∃ first second : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ,
        AnalyticAt ℝ fixed 0 ∧ AnalyticAt ℝ first 0 ∧
        AnalyticAt ℝ second 0 ∧
        ∀ᶠ x in nhds (0 : SixNodeUpperFaceCoefficientConcreteChart gamma beta),
          f₂ x = fixed x.1.1 + x.1.2 ^ 2 * first x +
            x.2 ^ 2 * second x := by
  exact exists_analyticAt_fixedSlice_add_signedSquares_of_separatelyEven
    hf₂ hf₂First hf₂Second

/-- Concrete recovery corollary: once exceptional-face remainder supplies the fixed-union square, the endpoint algebra above discharges the recovery
hypothesis automatically. -/
theorem
    exists_sixNodeUpperFaceCoefficient_recovered_decomposition_of_fixedUnionSquare_and_endpoint_data
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (horder : lam gamma < lam beta)
    (hH : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hfixedUnion : AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0) :
    ∃ coeffA coeffMixed f₂ :
        SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ,
      AnalyticAt ℝ coeffA 0 ∧ AnalyticAt ℝ coeffMixed 0 ∧
      AnalyticAt ℝ f₂ 0 ∧
      ∀ᶠ x in nhds 0,
        sixNodeUpperFaceCoefficientRawSourceDifference
              lam base gamma beta pivot x =
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x ^ 2 * coeffA x +
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x * coeffMixed x +
          x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x ^ 2 * f₂ x := by
  have hu := (analyticAt_sixNodeUpperFaceCoefficientRecoveryUnit_and_pos
    (pivot := pivot)
    hord hgamma hbeta hgb hbaseGamma hbaseBeta hdet henergy horder hH hP).1
  have hrecovery :=
    eventually_sixNodeUpperFaceCoefficient_endpoint_recovery_full_neighborhood
      hord hgamma hgb hgp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext horder hP
  exact exists_sixNodeUpperFaceCoefficient_recovered_decomposition_of_fixedUnionSquare
    hfixedUnion hu hrecovery

/-- Signed concrete corollary: after exceptional-face remainder--f has selected a
parity-normalized fixed-union decomposition and square division has
identified its negative leading coefficient, every remaining endpoint
recovery and sign-preservation step in exceptional-face coefficient is automatic. -/
theorem
    exists_sixNodeUpperFaceCoefficient_signed_recovered_decomposition_of_endpoint_data
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (horder : lam gamma < lam beta)
    (hH : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    {quad mixed opposite :
      SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hquad : AnalyticAt ℝ quad 0)
    (hmixed : AnalyticAt ℝ mixed 0)
    (hopposite : AnalyticAt ℝ opposite 0)
    (hfixedUnionDecomposition : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
        sixNodeUpperFaceCoefficientFixedLowerGenerator
              lam base gamma beta pivot x ^ 2 * quad x +
          sixNodeUpperFaceCoefficientFixedLowerGenerator
              lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientFixedUpperGenerator
              lam base gamma beta pivot x *
            (x.1.2 * x.2 * mixed x) +
          sixNodeUpperFaceCoefficientFixedUpperGenerator
              lam base gamma beta pivot x ^ 2 * opposite x)
    (hquad_neg : quad 0 < 0) :
    ∃ coeffA coeffMixed f₂ :
        SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ,
      AnalyticAt ℝ coeffA 0 ∧ coeffA 0 < 0 ∧
      AnalyticAt ℝ coeffMixed 0 ∧ AnalyticAt ℝ f₂ 0 ∧
      ∀ᶠ x in nhds 0,
        sixNodeUpperFaceCoefficientRawSourceDifference
              lam base gamma beta pivot x =
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x ^ 2 * coeffA x +
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x * coeffMixed x +
          x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x ^ 2 * f₂ x := by
  obtain ⟨hu, hu_pos⟩ := analyticAt_sixNodeUpperFaceCoefficientRecoveryUnit_and_pos
    (pivot := pivot)
    hord hgamma hbeta hgb hbaseGamma hbaseBeta hdet henergy horder hH hP
  have hrecovery :=
    eventually_sixNodeUpperFaceCoefficient_endpoint_recovery_full_neighborhood
      hord hgamma hgb hgp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext horder hP
  exact exists_sixNodeUpperFaceCoefficient_signed_recovered_decomposition
    hquad hmixed hopposite hfixedUnionDecomposition hu hu_pos hrecovery
      hquad_neg

/-- The sign endpoint with the input stated as
the intrinsic half-second jet along a direction normalized for the first
fixed-union generator. This removes the last possible generator-ordering
ambiguity: the negative jet controls the coefficient of `(p*a)^2`, not the
coefficient of `(y*q)^2`. -/
theorem
    exists_sixNodeUpperFaceCoefficient_signed_recovered_decomposition_of_primary_secondOrder
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (horder : lam gamma < lam beta)
    (hH : 0 < threeStepWeightEnergy lam base)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    {quad mixed opposite :
      SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hsource : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot) 0)
    (hfixedLower : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientFixedLowerGenerator
        lam base gamma beta pivot) 0)
    (hfixedUpper : AnalyticAt ℝ
      (sixNodeUpperFaceCoefficientFixedUpperGenerator
        lam base gamma beta pivot) 0)
    (hquad : AnalyticAt ℝ quad 0)
    (hmixed : AnalyticAt ℝ mixed 0)
    (hopposite : AnalyticAt ℝ opposite 0)
    (hfixedUnionDecomposition : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
        sixNodeUpperFaceCoefficientFixedLowerGenerator
              lam base gamma beta pivot x ^ 2 * quad x +
          sixNodeUpperFaceCoefficientFixedLowerGenerator
              lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientFixedUpperGenerator
              lam base gamma beta pivot x *
            (x.1.2 * x.2 * mixed x) +
          sixNodeUpperFaceCoefficientFixedUpperGenerator
              lam base gamma beta pivot x ^ 2 * opposite x)
    (direction : SixNodeUpperFaceCoefficientConcreteChart gamma beta)
    (hprimaryDirection :
      fderiv ℝ
        (sixNodeUpperFaceCoefficientFixedLowerGenerator
          lam base gamma beta pivot) 0 direction = 1)
    (hoppositeDirection :
      fderiv ℝ
        (sixNodeUpperFaceCoefficientFixedUpperGenerator
          lam base gamma beta pivot) 0 direction = 0)
    (hnegative : secondOrderHadamardCoefficient
      (sixNodeUpperFaceCoefficientRawSourceDifference
        lam base gamma beta pivot) 0 direction 0 < 0) :
    ∃ coeffA coeffMixed f₂ :
        SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ,
      AnalyticAt ℝ coeffA 0 ∧ coeffA 0 < 0 ∧
      AnalyticAt ℝ coeffMixed 0 ∧ AnalyticAt ℝ f₂ 0 ∧
      ∀ᶠ x in nhds 0,
        sixNodeUpperFaceCoefficientRawSourceDifference
              lam base gamma beta pivot x =
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x ^ 2 * coeffA x +
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalA
                lam base gamma beta pivot x *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x * coeffMixed x +
          x.2 ^ 2 *
              sixNodeUpperFaceCoefficientPhysicalQ
                lam base gamma beta pivot x ^ 2 * f₂ x := by
  let crossCoefficient : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ :=
    fun x ↦ x.1.2 * x.2 * mixed x
  have hcrossCoefficient : AnalyticAt ℝ crossCoefficient 0 := by
    dsimp only [crossCoefficient]
    exact ((analyticAt_snd.comp analyticAt_fst).mul analyticAt_snd).mul
      hmixed
  have hfixedLower0 : sixNodeUpperFaceCoefficientFixedLowerGenerator
      lam base gamma beta pivot 0 = 0 := by
    simp [sixNodeUpperFaceCoefficientFixedLowerGenerator]
  have hfixedUpper0 : sixNodeUpperFaceCoefficientFixedUpperGenerator
      lam base gamma beta pivot 0 = 0 := by
    simp [sixNodeUpperFaceCoefficientFixedUpperGenerator]
  have hquad_neg : quad 0 < 0 := by
    apply pair_sq_primary_neg_of_secondOrderHadamardCoefficient_neg
      hfixedLower.contDiffAt hfixedUpper.contDiffAt hsource.contDiffAt
        hquad.contDiffAt hcrossCoefficient.contDiffAt hopposite.contDiffAt
        hfixedLower0 hfixedUpper0 hprimaryDirection hoppositeDirection
    · simpa only [crossCoefficient] using hfixedUnionDecomposition
    · exact hnegative
  exact
    exists_sixNodeUpperFaceCoefficient_signed_recovered_decomposition_of_endpoint_data
      hord hgamma hbeta hgb hgp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext horder hH hP hquad hmixed hopposite
          hfixedUnionDecomposition hquad_neg

namespace SixNodePseudoOrbitFactorSequenceData

/-- Upper-face selection for a sequence in the recovered chart. The sequence
eventually lies in a compact root rectangle on which the selected `f₂` quotient
has a `C¹` representative. The estimate is uniform in `rho`. -/
theorem
    exists_upperSelectedSource_of_concrete_FaceCoefficient_recovered_chart_and_rootMassBox
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam0 : iota → ℝ} (hlam0 : Function.Injective lam0)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam0 (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam0 y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam0 completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam0 completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam0 completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam0 completion hcard hord)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam0 completion hcard 4)))
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbeta : beta = 4)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (horder : orderedCompletionSpectrum hlam0 completion hcard gamma <
      orderedCompletionSpectrum hlam0 completion hcard beta)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3
      (orderedCompletionSpectrum hlam0 completion hcard) base).det ≠ 0)
    (henergy : threeStepWeightEnergy
      (orderedCompletionSpectrum hlam0 completion hcard) base ≠ 0)
    (hw : Tendsto
      (fun n ↦ orderedCompletionRetraction hlam0 completion hcard (N + n))
      atTop (nhds base))
    {coeffA coeffMixed f₂ :
      SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference
            (orderedCompletionSpectrum hlam0 completion hcard)
            base gamma beta pivot x =
        sixNodeUpperFaceCoefficientPivotD
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalA
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x ^ 2 * coeffA x +
        sixNodeUpperFaceCoefficientPivotD
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x * x.2 ^ 2 *
            sixNodeUpperFaceCoefficientPhysicalA
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalQ
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x * coeffMixed x +
        x.2 ^ 2 *
            sixNodeUpperFaceCoefficientPhysicalQ
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x ^ 2 * f₂ x)
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    (hkappa : ContDiffOn ℝ 1 kappa
      (sixNodeAdaptedQuotientRootMassBox
        (orderedCompletionSpectrum hlam0 completion hcard)))
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sixNodeUpperFaceCoefficientConcreteSample
          (orderedCompletionSpectrum hlam0 completion hcard)
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum
            (fun n ↦ orderedCompletionRetraction
              hlam0 completion hcard (N + n))
            (fun n ↦ by
              simpa [sixNodeCanonicalWeightOrbit] using
                (data.block n).weight_sum (0 : Fin 4))
            rho sigma n) /
          sixNodeUpperExceptionalDynamicEnergySlope
            hlam0 completion hcard data n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam0 completion hcard N n)) :
    ∃ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam0 completion hcard N rho sigma rhoReturn sigmaReturn data,
      Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam0 completion hcard N rho sigma rhoReturn sigmaReturn data
          source) := by
  let mu := orderedCompletionSpectrum hlam0 completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam0 completion hcard (N + n)
  have hwSum : ∀ n, ∑ i : Fin 6, w n i = 1 := by
    intro n
    simpa [w, sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_sum (0 : Fin 4)
  have hwNonneg : ∀ n i, 0 ≤ w n i := by
    intro n i
    have hp : 0 < w n i := by
      simpa [w, sixNodeCanonicalWeightOrbit] using
        (data.block n).weight_positive (0 : Fin 4) i
    exact hp.le
  let sample := sixNodeUpperFaceCoefficientConcreteSample
    mu base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      w hwSum rho sigma
  have hsample : Tendsto sample atTop (nhds 0) := by
    exact data.tendsto_sixNodeUpperFaceCoefficientConcreteSample_zero
      hord hbaseGamma hbaseBeta hgb hgp hbp horder hbaseSum hdet henergy
        hwSum hwNonneg (by simpa only [mu, w] using hw)
  have hident (n : ℕ) :=
    data.sixNodeUpperFaceCoefficientConcreteSample_physicalIdentities
      hord hbeta hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        hwSum hwNonneg n
  have hd : ∀ᶠ n in atTop,
      sixNodeUpperFaceCoefficientPivotD mu base gamma beta pivot (sample n) =
        sixNodeUpperExceptionalPivotDissipation mu rho n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).1
  have hv : ∀ᶠ n in atTop,
      (sample n).2 ^ 2 =
        sixNodeUpperExceptionalOmittedMass hlam0 completion hcard N n := by
    apply Filter.Eventually.of_forall
    intro n
    simpa only [sixNodeUpperExceptionalOmittedMass, w, hbeta] using
      (hident n).2.1
  have ha : ∀ᶠ n in atTop,
      sixNodeUpperFaceCoefficientPhysicalA mu base gamma beta pivot (sample n) =
        data.upperExceptionalPhysicalA n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).2.2.1
  have hq : ∀ᶠ n in atTop,
      sixNodeUpperFaceCoefficientPhysicalQ mu base gamma beta pivot (sample n) =
        data.upperExceptionalPhysicalQ n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).2.2.2.1
  have hraw : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalExternalPhysicalQSlice
            hlam0 completion hcard N data n 0 -
          data.upperExceptionalPhysicalQ n =
        sixNodeUpperFaceCoefficientRawSourceDifference
          mu base gamma beta pivot (sample n) := by
    apply Filter.Eventually.of_forall
    intro n
    rw [data.upperExceptionalExternalPhysicalQSlice_zero_eq_returned
      hlam0 completion hcard n]
    exact (hident n).2.2.2.2.symm
  have hstate := data.eventually_upperExceptional_rootMass_mem_AdaptedQuotientBox
    hlam0 hblock completion hcard hsigma
  exact
    data.exists_upperSelectedSource_of_sampled_recovered_and_rootMassContDiffOnKappa
      hlam0 hblock hnonzero completion hcard hord sampler hsigma
        hcoeffA hcoeffA_neg hcoeffMixed hf₂ hdecomp hsample hraw hd hv ha hq
          hkappa (sixNodeAdaptedQuotientRootMassBox_convex mu)
            (sixNodeAdaptedQuotientRootMassBox_compact mu) hstate
              (by simpa only [sample, mu, w] using hkappaRepresentation)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
