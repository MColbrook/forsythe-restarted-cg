module

public import ProofProject.SixNodeSignedSourceRootOuterPositiveJet

@[expose] public section


/-!
# Punctured normal-crossing factorization for the named analytic quotients

The declarations below identify the value and full first derivative of the
actual named root outer quotients at every nearby positive common-zero
state. They are stated in the two raw collision orderings, so they feed
both the rank-two and normal-crossing square-division routes without a
coordinate conversion.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 12000000

/-! ## Lower orientation -/

/-- Normal-crossing factorization on the punctured positive common-zero sheet, with the complete
Fréchet derivative retained. -/
theorem eventually_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_punctured_jet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
          Polynomial.C (threeStepWeightEnergy lam base)) :
    let W := fun p ↦ sixNodeSignedEndpointWeight
      base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)
    let rho := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)
    let sigma := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)
    let q := sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
    let z := sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      p.1.2 ≠ 0 → p.2 ≠ 0 →
        q p = 0 ∧
        fderiv ℝ q p =
          (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
              (sixNodeNodalPolynomial lam).eval (rho p)) /
            (sigma p - rho p)) / p.1.2 ^ 2) • fderiv ℝ z p) := by
  dsimp only
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  let outerPack : Raw → SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
    sixNodeSignedEndpointLowerRawOuterPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let delta : Raw → ℝ := fun p ↦ sixNodeSignedEndpointLowerRootIncrement
    lam base gamma beta pivot (pack p)
  let q : Raw → ℝ :=
    sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  change ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
    p.1.2 ≠ 0 → p.2 ≠ 0 → q p = 0 ∧
      fderiv ℝ q p =
        (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
            (sixNodeNodalPolynomial lam).eval (rho p)) /
          (sigma p - rho p)) / p.1.2 ^ 2) • fderiv ℝ z p)
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.1.2, p.2)))
    fun_prop
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hpack0]
    exact hpack.continuous.continuousAt.tendsto
  have houterPack : ContDiff ℝ ⊤ outerPack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ ((p.1.1, p.2), p.1.2))
    fun_prop
  have houterPack0 : outerPack 0 = 0 := by rfl
  have houterPackT : Tendsto outerPack (nhds 0) (nhds 0) := by
    rw [← houterPack0]
    exact houterPack.continuous.continuousAt.tendsto
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    exact (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp 0 hpack.contDiffAt
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : ContDiffAt ℝ ⊤ rho 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hdelta : ContDiffAt ℝ ⊤ delta 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointLowerRootIncrement
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointLowerRootIncrement
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hq : ContDiffAt ℝ ⊤ q 0 :=
    (analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder).contDiffAt
  have hz : ContDiffAt ℝ ⊤ z 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hs : ContDiffAt ℝ ⊤ s 0 :=
    contDiffAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeLowerRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeUpperRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hrootOrder : ∀ᶠ p in nhds 0, rho p < sigma p := by
    have hc := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma 0 - rho 0 := by
      rw [hsigma0, hrho0]
      exact sub_pos.mpr horder
    filter_upwards [hc (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hregular : ∀ᶠ p in nhds 0,
      (finiteMomentGram 3 lam (W p)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W p) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W p))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W p)) ≠ 0 := by
    have hraw := eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
    simpa only [W] using hpackT.eventually hraw
  have hretainedPositive : ∀ᶠ p in nhds 0,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W p i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hig : i = gamma
    · filter_upwards [] with p
      intro hne
      exact (hne hig).elim
    by_cases hib : i = beta
    · filter_upwards [] with p
      intro _ hne
      exact (hne hib).elim
    have hi : Tendsto (fun p ↦ W p i) (nhds 0) (nhds (base i)) := by
      have ht := (continuousAt_apply i (W 0)).tendsto.comp
        hW.continuousAt.tendsto
      simpa only [Function.comp_def, hW0] using ht
    have hpos := hi.eventually (eventually_gt_nhds
      (hbaseRetained i hig hib))
    filter_upwards [hpos] with p hp
    intro _ _
    exact hp
  have houterParam :=
    eventually_sixNodeSignedEndpointLowerRootIncrement_eq_sq_mul_namedAnalyticQuotient
      (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  have houter : ∀ᶠ p in nhds 0, delta p = p.1.2 ^ 2 * q p := by
    have hpull := houterPackT.eventually houterParam
    filter_upwards [hpull] with p hp
    simpa only [delta, q, pack, outerPack,
      sixNodeSignedEndpointLowerRootIncrementParameterized,
      sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient,
      sixNodeSignedEndpointLowerRawOuterQuotient,
      sixNodeSignedEndpointLowerRawOuterPack,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointLowerRootIncrementAnalyticQuotientParameterized]
      using hp
  have houterEq : delta =ᶠ[nhds 0]
      (fun p : Raw ↦ p.1.2 ^ 2 * q p) := houter
  have houterDeriv : fderiv ℝ delta =ᶠ[nhds 0]
      fderiv ℝ (fun p : Raw ↦ p.1.2 ^ 2 * q p) := houterEq.fderiv
  have hWlocal : ∀ᶠ p in nhds 0, ContDiffAt ℝ 1 W p :=
    (hW.of_le (by simp)).eventually (by simp)
  have hrhoLocal : ∀ᶠ p in nhds 0, ContDiffAt ℝ 1 rho p :=
    (hrho.of_le (by simp)).eventually (by simp)
  have hqLocal : ∀ᶠ p in nhds 0, ContDiffAt ℝ 1 q p :=
    (hq.of_le (by simp)).eventually (by simp)
  have hdeltaLocal : ∀ᶠ p in nhds 0, ContDiffAt ℝ 1 delta p :=
    (hdelta.of_le (by simp)).eventually (by simp)
  have hzLocal : ∀ᶠ p in nhds 0, ContDiffAt ℝ 1 z p :=
    (hz.of_le (by simp)).eventually (by simp)
  have hall : ∀ᶠ p in nhds 0,
      ((finiteMomentGram 3 lam (W p)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W p) ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam (W p))).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam (W p)) ≠ 0) ∧
      rho p < sigma p ∧
      (∀ i, i ≠ gamma → i ≠ beta → 0 < W p i) ∧
      delta p = p.1.2 ^ 2 * q p ∧
      fderiv ℝ delta p = fderiv ℝ (fun r : Raw ↦ r.1.2 ^ 2 * q r) p ∧
      ContDiffAt ℝ 1 W p ∧ ContDiffAt ℝ 1 rho p ∧
      ContDiffAt ℝ 1 q p ∧ ContDiffAt ℝ 1 delta p ∧
      ContDiffAt ℝ 1 z p := by
    filter_upwards [hregular, hrootOrder, hretainedPositive, houter,
      houterDeriv, hWlocal, hrhoLocal, hqLocal, hdeltaLocal, hzLocal] with
      p hreg hord hpos hout houtD hWp hrp hqp hdp hzp
    exact ⟨hreg, hord, hpos, hout, houtD, hWp, hrp, hqp, hdp, hzp⟩
  rcases mem_nhds_iff.1 hall with ⟨V, hVsub, hVopen, hzeroV⟩
  filter_upwards [hVopen.mem_nhds hzeroV] with p hpV
  intro hz0 hs0 hx hy
  obtain ⟨hreg, hrs, hretained, hfactor, hfactorD, hWp, hrp,
    hqp, hdp, hzp⟩ := hVsub hpV
  have hWgamma : W p gamma = p.1.2 ^ 2 := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (pack p) gamma = p.1.2 ^ 2
    rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp]
    rfl
  have hWbeta : W p beta = p.2 ^ 2 := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (pack p) beta = p.2 ^ 2
    rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp]
    rfl
  have hWpositive : ∀ i, 0 < W p i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hWgamma]
      exact sq_pos_of_ne_zero hx
    by_cases hib : i = beta
    · subst i
      rw [hWbeta]
      exact sq_pos_of_ne_zero hy
    exact hretained i hig hib
  let w := W p
  let rhoP := rho p
  let sigmaP := sigma p
  let U := sixNodeExplicitFactorNormal lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUrho : U.eval rhoP = 0 := by
    simpa [U, w, rhoP, z, W, rho, pack,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointCurrentLowerMovingNormal] using hz0
  have hUsigma : U.eval sigmaP = 0 := by
    simpa [U, w, sigmaP, s, W, sigma, pack,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointCurrentUpperMovingNormal] using hs0
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (ne_of_lt hrs) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (pack p)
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
      (Polynomial.X - Polynomial.C rhoP) *
        (Polynomial.X - Polynomial.C sigmaP) := by
    have hlowerDef : rhoP = sixNodeLowerRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    have hupperDef : sigmaP = sixNodeUpperRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    rw [hlowerDef, hupperDef]
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hreturn : threeStepWeightReturn lam w = w :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet
      hlam hWpositive hfixedW
  have hdeltaZero : delta p = 0 := by
    simp [delta, pack, sixNodeSignedEndpointLowerRootIncrement,
      sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients, w, W, hreturn]
  have hqZero : q p = 0 := by
    have hx2 : p.1.2 ^ 2 ≠ 0 := pow_ne_zero 2 hx
    rw [hdeltaZero] at hfactor
    exact (mul_eq_zero.mp hfactor.symm).resolve_left hx2
  refine ⟨hqZero, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hregAround : ∀ᶠ r in nhds p,
      (finiteMomentGram 3 lam (W r)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W r) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W r))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W r)) ≠ 0 := by
    filter_upwards [hVopen.mem_nhds hpV] with r hrV
    exact (hVsub hrV).1
  have hzJetRaw :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := rho) (p := p) (v := v) hlam hWp hrp rfl rfl
      hUzero hreg hregAround
  have hzJet : (fderiv ℝ z p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval
          rhoP := by
    have hzFun : z = fun x ↦
        (sixNodeExplicitFactorNormal lam (W x)).eval (rho x) := by rfl
    rw [hzFun]
    simpa only [w, rhoP] using hzJetRaw
  let deltaWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
    sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam u)) -
      sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam u)
  have hdeltaWeightDiff :=
    (differentiableAt_sixNodeWeightRootIncrements_of_positive_fixedSheet
      hlam hWpositive hfixedW hKroots hrs).1
  have hdeltaFun : delta = deltaWeight ∘ W := by rfl
  have hdeltaChain : (fderiv ℝ delta p) v =
      (fderiv ℝ deltaWeight w) ((fderiv ℝ W p) v) := by
    rw [hdeltaFun, fderiv_comp p hdeltaWeightDiff
      (hWp.differentiableAt (by norm_num))]
    rfl
  have hweightJet := fderiv_sixNodeWeightLowerRootIncrement_apply_exact
    (w := w) (z := (fderiv ℝ W p) v) (rho := rhoP) (sigma := sigmaP)
      hlam hWpositive hfixedW hKroots hrs
  have hdeltaJet : (fderiv ℝ delta p) v =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rhoP *
          (fderiv ℝ z p) v) / (sigmaP - rhoP)) := by
    rw [hdeltaChain, hweightJet, hzJet]
  have hampDiff : Differentiable ℝ (fun r : Raw ↦ r.1.2 ^ 2) := by
    fun_prop
  have hprod : fderiv ℝ (fun r : Raw ↦ r.1.2 ^ 2 * q r) p =
      p.1.2 ^ 2 • fderiv ℝ q p +
        q p • fderiv ℝ (fun r : Raw ↦ r.1.2 ^ 2) p :=
    fderiv_fun_mul (hampDiff p) (hqp.differentiableAt (by norm_num))
  have hfactorApply := congrArg
    (fun L : Raw →L[ℝ] ℝ ↦ L v) hfactorD
  rw [hprod] at hfactorApply
  have houterJet : p.1.2 ^ 2 * (fderiv ℝ q p) v =
      (fderiv ℝ delta p) v := by
    simpa [hqZero] using hfactorApply.symm
  have hx2 : p.1.2 ^ 2 ≠ 0 := pow_ne_zero 2 hx
  change (fderiv ℝ q p) v =
    (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
        (sixNodeNodalPolynomial lam).eval (rho p)) /
      (sigma p - rho p)) / p.1.2 ^ 2) * (fderiv ℝ z p) v)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hx2).2
  calc
    (fderiv ℝ q p) v * p.1.2 ^ 2 =
        p.1.2 ^ 2 * (fderiv ℝ q p) v := by ring
    _ = (fderiv ℝ delta p) v := houterJet
    _ = (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rhoP *
          (fderiv ℝ z p) v) / (sigmaP - rhoP)) := hdeltaJet
    _ = (((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
          (sixNodeNodalPolynomial lam).eval (rho p)) /
        (sigma p - rho p)) * (fderiv ℝ z p) v := by
      dsimp only [w, rhoP, sigmaP]
      ring

/-! ## Upper orientation -/

/-- Normal-crossing factorization on the punctured positive common-zero sheet, with the complete
Fréchet derivative retained. -/
theorem eventually_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_punctured_jet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
          Polynomial.C (threeStepWeightEnergy lam base)) :
    let W := fun p ↦ sixNodeSignedEndpointWeight
      base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)
    let rho := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)
    let sigma := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)
    let q := sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
    let z := sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      p.1.2 ≠ 0 → p.2 ≠ 0 →
        q p = 0 ∧
        fderiv ℝ q p =
          (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
              (sixNodeNodalPolynomial lam).eval (sigma p)) /
            (rho p - sigma p)) / p.1.2 ^ 2) • fderiv ℝ z p) := by
  dsimp only
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointUpperRawColonPack
  let outerPack : Raw → SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
    sixNodeSignedEndpointUpperRawOuterPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let delta : Raw → ℝ := fun p ↦ sixNodeSignedEndpointUpperRootIncrement
    lam base gamma beta pivot (pack p)
  let q : Raw → ℝ :=
    sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  change ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
    p.1.2 ≠ 0 → p.2 ≠ 0 → q p = 0 ∧
      fderiv ℝ q p =
        (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
            (sixNodeNodalPolynomial lam).eval (sigma p)) /
          (rho p - sigma p)) / p.1.2 ^ 2) • fderiv ℝ z p)
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.2, p.1.2)))
    fun_prop
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hpack0]
    exact hpack.continuous.continuousAt.tendsto
  have houterPack : ContDiff ℝ ⊤ outerPack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ ((p.1.1, p.2), p.1.2))
    fun_prop
  have houterPack0 : outerPack 0 = 0 := by rfl
  have houterPackT : Tendsto outerPack (nhds 0) (nhds 0) := by
    rw [← houterPack0]
    exact houterPack.continuous.continuousAt.tendsto
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    exact (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp 0 hpack.contDiffAt
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : ContDiffAt ℝ ⊤ rho 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hq : ContDiffAt ℝ ⊤ q 0 :=
    (analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder).contDiffAt
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (pack 0) = lam gamma
    rw [hpack0]
    exact sixNodeLowerRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (pack 0) = lam beta
    rw [hpack0]
    exact sixNodeUpperRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hrootOrder : ∀ᶠ p in nhds 0, rho p < sigma p := by
    have hc := hsigma.continuousAt.sub hrho.continuousAt
    have hpos : 0 < sigma 0 - rho 0 := by
      rw [hsigma0, hrho0]
      exact sub_pos.mpr horder
    filter_upwards [hc (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hregular : ∀ᶠ p in nhds 0,
      (finiteMomentGram 3 lam (W p)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W p) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W p))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W p)) ≠ 0 := by
    have hraw := eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
    simpa only [W] using hpackT.eventually hraw
  have hretainedPositive : ∀ᶠ p in nhds 0,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W p i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hig : i = gamma
    · filter_upwards [] with p
      intro hne
      exact (hne hig).elim
    by_cases hib : i = beta
    · filter_upwards [] with p
      intro _ hne
      exact (hne hib).elim
    have hi : Tendsto (fun p ↦ W p i) (nhds 0) (nhds (base i)) := by
      have ht := (continuousAt_apply i (W 0)).tendsto.comp
        hW.continuousAt.tendsto
      simpa only [Function.comp_def, hW0] using ht
    have hpos := hi.eventually (eventually_gt_nhds
      (hbaseRetained i hig hib))
    filter_upwards [hpos] with p hp
    intro _ _
    exact hp
  have houterParam :=
    eventually_sixNodeSignedEndpointUpperRootIncrement_eq_sq_mul_namedAnalyticQuotient
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  have houter : ∀ᶠ p in nhds 0, delta p = p.1.2 ^ 2 * q p := by
    have hpull := houterPackT.eventually houterParam
    filter_upwards [hpull] with p hp
    simpa only [delta, q, pack, outerPack,
      sixNodeSignedEndpointUpperRootIncrementParameterized,
      sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient,
      sixNodeSignedEndpointUpperRawOuterQuotient,
      sixNodeSignedEndpointUpperRawOuterPack,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointUpperRootIncrementAnalyticQuotientParameterized]
      using hp
  have houterEq : delta =ᶠ[nhds 0]
      (fun p : Raw ↦ p.1.2 ^ 2 * q p) := houter
  have houterDeriv : fderiv ℝ delta =ᶠ[nhds 0]
      fderiv ℝ (fun p : Raw ↦ p.1.2 ^ 2 * q p) := houterEq.fderiv
  have hWlocal : ∀ᶠ p in nhds 0, ContDiffAt ℝ 1 W p :=
    (hW.of_le (by simp)).eventually (by simp)
  have hsigmaLocal : ∀ᶠ p in nhds 0, ContDiffAt ℝ 1 sigma p :=
    (hsigma.of_le (by simp)).eventually (by simp)
  have hqLocal : ∀ᶠ p in nhds 0, ContDiffAt ℝ 1 q p :=
    (hq.of_le (by simp)).eventually (by simp)
  have hall : ∀ᶠ p in nhds 0,
      ((finiteMomentGram 3 lam (W p)).det ≠ 0 ∧
        threeStepWeightEnergy lam (W p) ≠ 0 ∧
        (finiteMomentGram 3 lam (threeStepWeightMap lam (W p))).det ≠ 0 ∧
        threeStepWeightEnergy lam (threeStepWeightMap lam (W p)) ≠ 0) ∧
      rho p < sigma p ∧
      (∀ i, i ≠ gamma → i ≠ beta → 0 < W p i) ∧
      delta p = p.1.2 ^ 2 * q p ∧
      fderiv ℝ delta p = fderiv ℝ (fun r : Raw ↦ r.1.2 ^ 2 * q r) p ∧
      ContDiffAt ℝ 1 W p ∧ ContDiffAt ℝ 1 sigma p ∧
      ContDiffAt ℝ 1 q p := by
    filter_upwards [hregular, hrootOrder, hretainedPositive, houter,
      houterDeriv, hWlocal, hsigmaLocal, hqLocal] with
      p hreg hord hpos hout houtD hWp hsp hqp
    exact ⟨hreg, hord, hpos, hout, houtD, hWp, hsp, hqp⟩
  rcases mem_nhds_iff.1 hall with ⟨V, hVsub, hVopen, hzeroV⟩
  filter_upwards [hVopen.mem_nhds hzeroV] with p hpV
  intro hz0 hs0 hx hy
  obtain ⟨hreg, hrs, hretained, hfactor, hfactorD, hWp, hsp, hqp⟩ :=
    hVsub hpV
  have hWgamma : W p gamma = p.2 ^ 2 := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (pack p) gamma = p.2 ^ 2
    rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp]
    rfl
  have hWbeta : W p beta = p.1.2 ^ 2 := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (pack p) beta = p.1.2 ^ 2
    rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp]
    rfl
  have hWpositive : ∀ i, 0 < W p i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hWgamma]
      exact sq_pos_of_ne_zero hy
    by_cases hib : i = beta
    · subst i
      rw [hWbeta]
      exact sq_pos_of_ne_zero hx
    exact hretained i hig hib
  let w := W p
  let rhoP := rho p
  let sigmaP := sigma p
  let U := sixNodeExplicitFactorNormal lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUrho : U.eval rhoP = 0 := by
    simpa [U, w, rhoP, s, W, rho, pack,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointCurrentLowerMovingNormal] using hs0
  have hUsigma : U.eval sigmaP = 0 := by
    simpa [U, w, sigmaP, z, W, sigma, pack,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointCurrentUpperMovingNormal] using hz0
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (ne_of_lt hrs) hUrho hUsigma
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (pack p)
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
      (Polynomial.X - Polynomial.C rhoP) *
        (Polynomial.X - Polynomial.C sigmaP) := by
    have hlowerDef : rhoP = sixNodeLowerRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    have hupperDef : sigmaP = sixNodeUpperRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    rw [hlowerDef, hupperDef]
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hreturn : threeStepWeightReturn lam w = w :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet
      hlam hWpositive hfixedW
  have hdeltaZero : delta p = 0 := by
    simp [delta, pack, sixNodeSignedEndpointUpperRootIncrement,
      sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients, w, W, hreturn]
  have hqZero : q p = 0 := by
    have hx2 : p.1.2 ^ 2 ≠ 0 := pow_ne_zero 2 hx
    rw [hdeltaZero] at hfactor
    exact (mul_eq_zero.mp hfactor.symm).resolve_left hx2
  refine ⟨hqZero, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hregAround : ∀ᶠ r in nhds p,
      (finiteMomentGram 3 lam (W r)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W r) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W r))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W r)) ≠ 0 := by
    filter_upwards [hVopen.mem_nhds hpV] with r hrV
    exact (hVsub hrV).1
  have hzJetRaw :=
    fderiv_sixNodeExplicitFactorNormal_eval_moving_apply_of_zero
      (W := W) (r := sigma) (p := p) (v := v) hlam hWp hsp rfl rfl
      hUzero hreg hregAround
  have hzJet : (fderiv ℝ z p) v =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w ((fderiv ℝ W p) v)).eval
          sigmaP := by
    have hzFun : z = fun x ↦
        (sixNodeExplicitFactorNormal lam (W x)).eval (sigma x) := by rfl
    rw [hzFun]
    simpa only [w, sigmaP] using hzJetRaw
  let deltaWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
    sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam u)) -
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam u)
  have hdeltaWeightDiff :=
    (differentiableAt_sixNodeWeightRootIncrements_of_positive_fixedSheet
      hlam hWpositive hfixedW hKroots hrs).2
  have hdeltaFun : delta = deltaWeight ∘ W := by rfl
  have hdeltaChain : (fderiv ℝ delta p) v =
      (fderiv ℝ deltaWeight w) ((fderiv ℝ W p) v) := by
    rw [hdeltaFun, fderiv_comp p hdeltaWeightDiff
      (hWp.differentiableAt (by norm_num))]
    rfl
  have hweightJet := fderiv_sixNodeWeightUpperRootIncrement_apply_exact
    (w := w) (z := (fderiv ℝ W p) v) (rho := rhoP) (sigma := sigmaP)
      hlam hWpositive hfixedW hKroots hrs
  have hdeltaJet : (fderiv ℝ delta p) v =
      (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigmaP *
          (fderiv ℝ z p) v) / (rhoP - sigmaP)) := by
    rw [hdeltaChain, hweightJet, hzJet]
  have hampDiff : Differentiable ℝ (fun r : Raw ↦ r.1.2 ^ 2) := by
    fun_prop
  have hprod : fderiv ℝ (fun r : Raw ↦ r.1.2 ^ 2 * q r) p =
      p.1.2 ^ 2 • fderiv ℝ q p +
        q p • fderiv ℝ (fun r : Raw ↦ r.1.2 ^ 2) p :=
    fderiv_fun_mul (hampDiff p) (hqp.differentiableAt (by norm_num))
  have hfactorApply := congrArg
    (fun L : Raw →L[ℝ] ℝ ↦ L v) hfactorD
  rw [hprod] at hfactorApply
  have houterJet : p.1.2 ^ 2 * (fderiv ℝ q p) v =
      (fderiv ℝ delta p) v := by
    simpa [hqZero] using hfactorApply.symm
  have hx2 : p.1.2 ^ 2 ≠ 0 := pow_ne_zero 2 hx
  change (fderiv ℝ q p) v =
    (((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
        (sixNodeNodalPolynomial lam).eval (sigma p)) /
      (rho p - sigma p)) / p.1.2 ^ 2) * (fderiv ℝ z p) v)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hx2).2
  calc
    (fderiv ℝ q p) v * p.1.2 ^ 2 =
        p.1.2 ^ 2 * (fderiv ℝ q p) v := by ring
    _ = (fderiv ℝ delta p) v := houterJet
    _ = (((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigmaP *
          (fderiv ℝ z p) v) / (rhoP - sigmaP)) := hdeltaJet
    _ = (((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
          (sixNodeNodalPolynomial lam).eval (sigma p)) /
        (rho p - sigma p)) * (fderiv ℝ z p) v := by
      dsimp only [w, rhoP, sigmaP]
      ring

end

end ProofProject
