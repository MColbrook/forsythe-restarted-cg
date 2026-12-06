module

public import ProofProject.SixNodeSignedSourceRootOuterPuncturedJet

@[expose] public section


/-!
# Regularized form of the root outer-quotient jet

The punctured jet formulas contain a signed-amplitude square in the
denominator. On the positive fixed sheet the endpoint recovery identities
cancel that square against the corresponding root gap. This module gives
the cancellation in a coordinate-independent smooth coefficient, namely the
regularized principal divided by the positive endpoint recovery unit.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 12000000

/-! ## Pointwise fixed-sheet recovery -/

/-- At a positive regular state, two distinct zeros of the affine factor
normal force the fixed-sheet identity.  If the displayed quadratic has the
same two roots, both endpoint recovery identities follow at once. -/
theorem sixNode_endpoint_recovery_pair_of_positive_common_factor_normal
    {lam w : Fin 6 → ℝ} {gamma beta : Fin 6} {rho sigma : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hregular :
      (finiteMomentGram 3 lam w).det ≠ 0 ∧
      threeStepWeightEnergy lam w ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hrs : rho < sigma)
    (hw : ∀ i, 0 < w i)
    (hmass : ∑ i : Fin 6, w i = 1)
    (hUrho : (sixNodeExplicitFactorNormal lam w).eval rho = 0)
    (hUsigma : (sixNodeExplicitFactorNormal lam w).eval sigma = 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma)) :
    w gamma = sixNodeLowerRootGapWeight lam rho *
        sixNodeExplicitLowerEndpointRecoveryUnit gamma lam w rho sigma ∧
      w beta = sixNodeUpperRootGapWeight lam sigma *
        sixNodeExplicitUpperEndpointRecoveryUnit beta lam w rho sigma := by
  have hdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hord.injective hregular.1 hregular.2.1 hregular.2.2.1
        hregular.2.2.2
  have hUzero : sixNodeExplicitFactorNormal lam w = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (ne_of_lt hrs) hUrho hUsigma
  have hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hord.injective hregular.1 hregular.2.1 hregular.2.2.1
        hregular.2.2.2 hmass hUzero
  have hroots := sixNode_positiveFixedSheet_namedRoots_mem_Ioo
    hord hw hfixed hrs hK
  have hcubicRaw :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hord.injective hw hfixed
  have hcubic : ∀ i,
      (sixNodeCanonicalCubic lam w).eval (lam i) ≠ 0 := by
    intro i
    simpa [sixNodeCanonicalCubic_eval] using hcubicRaw i
  exact ⟨
    weight_gamma_eq_lowerGap_mul_explicitEndpointRecoveryUnit
      hgamma hord.injective hregular.1 hregular.2.1 hK hcubic hroots.1,
    weight_beta_eq_upperGap_mul_explicitEndpointRecoveryUnit
      hbeta hord.injective hregular.1 hregular.2.1 hK hcubic hroots.2⟩

/-! ## Raw lower chart -/

/-- Endpoint recovery on every nearby punctured common-zero state in the
lower collision ordering. -/
theorem eventually_sixNodeSignedEndpointLowerRaw_endpoint_recovery
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
    (hsum : ∑ i : Fin 6, base i = 1) :
    let W := fun p ↦ sixNodeSignedEndpointWeight
      base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)
    let rho := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)
    let sigma := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)
    let z := sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      p.1.2 ≠ 0 → p.2 ≠ 0 →
        threeStepWeightEnergy lam (W p) ≠ 0 ∧
        rho p ≠ sigma p ∧
        p.1.2 ^ 2 = sixNodeLowerRootGapWeight lam (rho p) *
            sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
              (W p) (rho p) (sigma p) ∧
        p.2 ^ 2 = sixNodeUpperRootGapWeight lam (sigma p) *
            sixNodeExplicitUpperEndpointRecoveryUnit beta lam
              (W p) (rho p) (sigma p) := by
  dsimp only
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let z : Raw → ℝ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  change ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
    p.1.2 ≠ 0 → p.2 ≠ 0 →
      threeStepWeightEnergy lam (W p) ≠ 0 ∧
      rho p ≠ sigma p ∧
      p.1.2 ^ 2 = sixNodeLowerRootGapWeight lam (rho p) *
          sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
            (W p) (rho p) (sigma p) ∧
      p.2 ^ 2 = sixNodeUpperRootGapWeight lam (sigma p) *
          sixNodeExplicitUpperEndpointRecoveryUnit beta lam
            (W p) (rho p) (sigma p)
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.1.2, p.2)))
    fun_prop
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hpack0]
    exact hpack.continuous.continuousAt.tendsto
  have hW : ContDiffAt ℝ ⊤ W 0 :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp 0 hpack.contDiffAt
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : ContDiffAt ℝ ⊤ rho 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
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
    have hpos := hi.eventually
      (eventually_gt_nhds (hbaseRetained i hig hib))
    filter_upwards [hpos] with p hp
    intro _ _
    exact hp
  filter_upwards [hregular, hrootOrder, hretainedPositive] with
      p hreg hrs hretained
  intro hz0 hs0 hx hy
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
  let K := sixNodeExplicitRecoveredQuadratic lam (W p)
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hord.injective hreg.1 hreg.2.1
  have hK : K =
      (Polynomial.X - Polynomial.C (rho p)) *
        (Polynomial.X - Polynomial.C (sigma p)) := by
    have hlowerDef : rho p = sixNodeLowerRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    have hupperDef : sigma p = sixNodeUpperRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    rw [hlowerDef, hupperDef]
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hUrho : (sixNodeExplicitFactorNormal lam (W p)).eval (rho p) = 0 := by
    simpa [z, W, rho, pack,
      sixNodeSignedEndpointLowerRawPrimaryNormal,
      sixNodeSignedEndpointCurrentLowerMovingNormal] using hz0
  have hUsigma : (sixNodeExplicitFactorNormal lam (W p)).eval
      (sigma p) = 0 := by
    simpa [s, W, sigma, pack,
      sixNodeSignedEndpointLowerRawOppositeNormal,
      sixNodeSignedEndpointCurrentUpperMovingNormal] using hs0
  have hmass : ∑ i : Fin 6, W p i = 1 :=
    sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (pack p)
  have hrecover := sixNode_endpoint_recovery_pair_of_positive_common_factor_normal
    hord hgamma hbeta hreg hrs hWpositive hmass hUrho hUsigma
      (by simpa only [K] using hK)
  exact ⟨hreg.2.1, ne_of_lt hrs,
    hWgamma ▸ hrecover.1, hWbeta ▸ hrecover.2⟩

/-! ## Raw upper chart -/

/-- Endpoint recovery on every nearby punctured common-zero state in the
upper collision ordering. -/
theorem eventually_sixNodeSignedEndpointUpperRaw_endpoint_recovery
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
    (hsum : ∑ i : Fin 6, base i = 1) :
    let W := fun p ↦ sixNodeSignedEndpointWeight
      base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)
    let rho := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)
    let sigma := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)
    let z := sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      p.1.2 ≠ 0 → p.2 ≠ 0 →
        threeStepWeightEnergy lam (W p) ≠ 0 ∧
        rho p ≠ sigma p ∧
        p.2 ^ 2 = sixNodeLowerRootGapWeight lam (rho p) *
            sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
              (W p) (rho p) (sigma p) ∧
        p.1.2 ^ 2 = sixNodeUpperRootGapWeight lam (sigma p) *
            sixNodeExplicitUpperEndpointRecoveryUnit beta lam
              (W p) (rho p) (sigma p) := by
  dsimp only
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointUpperRawColonPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let z : Raw → ℝ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  change ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
    p.1.2 ≠ 0 → p.2 ≠ 0 →
      threeStepWeightEnergy lam (W p) ≠ 0 ∧
      rho p ≠ sigma p ∧
      p.2 ^ 2 = sixNodeLowerRootGapWeight lam (rho p) *
          sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
            (W p) (rho p) (sigma p) ∧
      p.1.2 ^ 2 = sixNodeUpperRootGapWeight lam (sigma p) *
          sixNodeExplicitUpperEndpointRecoveryUnit beta lam
            (W p) (rho p) (sigma p)
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.2, p.1.2)))
    fun_prop
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    rw [← hpack0]
    exact hpack.continuous.continuousAt.tendsto
  have hW : ContDiffAt ℝ ⊤ W 0 :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp 0 hpack.contDiffAt
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : ContDiffAt ℝ ⊤ rho 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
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
    have hpos := hi.eventually
      (eventually_gt_nhds (hbaseRetained i hig hib))
    filter_upwards [hpos] with p hp
    intro _ _
    exact hp
  filter_upwards [hregular, hrootOrder, hretainedPositive] with
      p hreg hrs hretained
  intro hz0 hs0 hx hy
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
  let K := sixNodeExplicitRecoveredQuadratic lam (W p)
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hord.injective hreg.1 hreg.2.1
  have hK : K =
      (Polynomial.X - Polynomial.C (rho p)) *
        (Polynomial.X - Polynomial.C (sigma p)) := by
    have hlowerDef : rho p = sixNodeLowerRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    have hupperDef : sigma p = sixNodeUpperRootOfCoefficients
        (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by rfl
    rw [hlowerDef, hupperDef]
    exact monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hUrho : (sixNodeExplicitFactorNormal lam (W p)).eval (rho p) = 0 := by
    simpa [s, W, rho, pack,
      sixNodeSignedEndpointUpperRawOppositeNormal,
      sixNodeSignedEndpointCurrentLowerMovingNormal] using hs0
  have hUsigma : (sixNodeExplicitFactorNormal lam (W p)).eval
      (sigma p) = 0 := by
    simpa [z, W, sigma, pack,
      sixNodeSignedEndpointUpperRawPrimaryNormal,
      sixNodeSignedEndpointCurrentUpperMovingNormal] using hz0
  have hmass : ∑ i : Fin 6, W p i = 1 :=
    sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (pack p)
  have hrecover := sixNode_endpoint_recovery_pair_of_positive_common_factor_normal
    hord hgamma hbeta hreg hrs hWpositive hmass hUrho hUsigma
      (by simpa only [K] using hK)
  exact ⟨hreg.2.1, ne_of_lt hrs,
    hWgamma ▸ hrecover.1, hWbeta ▸ hrecover.2⟩

/-! ## Smooth recovered primary coefficients -/

def sixNodeSignedEndpointLowerRawRecoveryUnit
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  let pack := sixNodeSignedEndpointLowerRawColonPack p
  let W := sixNodeSignedEndpointWeight base gamma beta pivot pack
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot pack
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot pack
  sixNodeExplicitLowerEndpointRecoveryUnit gamma lam W rho sigma

def sixNodeSignedEndpointUpperRawRecoveryUnit
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  let pack := sixNodeSignedEndpointUpperRawColonPack p
  let W := sixNodeSignedEndpointWeight base gamma beta pivot pack
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot pack
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot pack
  sixNodeExplicitUpperEndpointRecoveryUnit beta lam W rho sigma

def sixNodeSignedEndpointLowerRawRegularizedPrincipal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  let pack := sixNodeSignedEndpointLowerRawColonPack p
  let W := sixNodeSignedEndpointWeight base gamma beta pivot pack
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot pack
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot pack
  sixNodeLowerRootRegularizedPrincipalCoefficient lam W rho sigma

def sixNodeSignedEndpointUpperRawRegularizedPrincipal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  let pack := sixNodeSignedEndpointUpperRawColonPack p
  let W := sixNodeSignedEndpointWeight base gamma beta pivot pack
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot pack
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot pack
  sixNodeUpperRootRegularizedPrincipalCoefficient lam W rho sigma

def sixNodeSignedEndpointLowerRawRecoveredPrimary
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  sixNodeSignedEndpointLowerRawRegularizedPrincipal
      lam base gamma beta pivot p /
    sixNodeSignedEndpointLowerRawRecoveryUnit
      lam base gamma beta pivot p

def sixNodeSignedEndpointUpperRawRecoveredPrimary
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  sixNodeSignedEndpointUpperRawRegularizedPrincipal
      lam base gamma beta pivot p /
    sixNodeSignedEndpointUpperRawRecoveryUnit
      lam base gamma beta pivot p

/-- The lower recovered primary is a smooth germ, and its recovery unit is
nonzero throughout a neighbourhood of the collision base. -/
theorem contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointLowerRawRecoveredPrimary
          lam base gamma beta pivot) 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRawRecoveryUnit
          lam base gamma beta pivot p ≠ 0 := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let unit : Raw → ℝ := fun p ↦
    sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
      (W p) (rho p) (sigma p)
  let regularized : Raw → ℝ := fun p ↦
    sixNodeLowerRootRegularizedPrincipalCoefficient lam
      (W p) (rho p) (sigma p)
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.1.2, p.2)))
    fun_prop
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hW : ContDiffAt ℝ ⊤ W 0 :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp 0 hpack.contDiffAt
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : ContDiffAt ℝ ⊤ rho 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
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
  have hstateSmooth : ContDiffAt ℝ ⊤
      (fun p ↦ (W p, (rho p, sigma p))) 0 :=
    hW.prodMk (hrho.prodMk hsigma)
  have hstate0 : (W 0, (rho 0, sigma 0)) =
      (base, (lam gamma, lam beta)) := by
    rw [hW0, hrho0, hsigma0]
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hunitSmooth : ContDiffAt ℝ ⊤ unit 0 := by
    have houter := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord hgamma hdet hP (sigma := lam beta)
    rw [← hstate0] at houter
    exact houter.comp 0 hstateSmooth
  have hregularizedSmooth : ContDiffAt ℝ ⊤ regularized 0 := by
    have houter := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate0] at houter
    exact houter.comp 0 hstateSmooth
  have hunit0 : 0 < unit 0 := by
    have hpos := sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    simpa only [unit, hW0, hrho0, hsigma0] using hpos
  constructor
  · change ContDiffAt ℝ ⊤ (fun p : Raw ↦ regularized p / unit p) 0
    exact hregularizedSmooth.div hunitSmooth hunit0.ne'
  · have hpos : ∀ᶠ p in nhds 0, 0 < unit p :=
      hunitSmooth.continuousAt (eventually_gt_nhds hunit0)
    simpa only [unit, sixNodeSignedEndpointLowerRawRecoveryUnit,
      W, rho, sigma, pack] using hpos.mono (fun _ hp ↦ hp.ne')

/-- The upper recovered primary is a smooth germ, and its recovery unit is
nonzero throughout a neighbourhood of the collision base. -/
theorem contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointUpperRawRecoveredPrimary
          lam base gamma beta pivot) 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRawRecoveryUnit
          lam base gamma beta pivot p ≠ 0 := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointUpperRawColonPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let unit : Raw → ℝ := fun p ↦
    sixNodeExplicitUpperEndpointRecoveryUnit beta lam
      (W p) (rho p) (sigma p)
  let regularized : Raw → ℝ := fun p ↦
    sixNodeUpperRootRegularizedPrincipalCoefficient lam
      (W p) (rho p) (sigma p)
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.2, p.1.2)))
    fun_prop
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hW : ContDiffAt ℝ ⊤ W 0 :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp 0 hpack.contDiffAt
  have hW0 : W 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hrho : ContDiffAt ℝ ⊤ rho 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentLowerRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  have hsigma : ContDiffAt ℝ ⊤ sigma 0 := by
    have hout := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    have hout' : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointCurrentUpperRoot
          lam base gamma beta pivot) (pack 0) := by
      rw [hpack0]
      exact hout
    exact hout'.comp 0 hpack.contDiffAt
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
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
  have hstateSmooth : ContDiffAt ℝ ⊤
      (fun p ↦ (W p, (rho p, sigma p))) 0 :=
    hW.prodMk (hrho.prodMk hsigma)
  have hstate0 : (W 0, (rho 0, sigma 0)) =
      (base, (lam gamma, lam beta)) := by
    rw [hW0, hrho0, hsigma0]
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hunitSmooth : ContDiffAt ℝ ⊤ unit 0 := by
    have houter := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord hbeta hdet hP (rho := lam gamma)
    rw [← hstate0] at houter
    exact houter.comp 0 hstateSmooth
  have hregularizedSmooth : ContDiffAt ℝ ⊤ regularized 0 := by
    have houter := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hstate0] at houter
    exact houter.comp 0 hstateSmooth
  have hunit0 : 0 < unit 0 := by
    have hpos := sixNodeExplicitUpperEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    simpa only [unit, hW0, hrho0, hsigma0] using hpos
  constructor
  · change ContDiffAt ℝ ⊤ (fun p : Raw ↦ regularized p / unit p) 0
    exact hregularizedSmooth.div hunitSmooth hunit0.ne'
  · have hpos : ∀ᶠ p in nhds 0, 0 < unit p :=
      hunitSmooth.continuousAt (eventually_gt_nhds hunit0)
    simpa only [unit, sixNodeSignedEndpointUpperRawRecoveryUnit,
      W, rho, sigma, pack] using hpos.mono (fun _ hp ↦ hp.ne')

/-! ## Punctured jets with smooth coefficients -/

/-- Normal-crossing factorization in its smooth regularized form. -/
theorem eventually_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_regularized_jet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
    let q := sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
    let z := sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
    let principal := sixNodeSignedEndpointLowerRawRecoveredPrimary
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      p.1.2 ≠ 0 → p.2 ≠ 0 →
        q p = 0 ∧ fderiv ℝ q p = principal p • fderiv ℝ z p := by
  dsimp only
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let q : Raw → ℝ :=
    sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let unit : Raw → ℝ := sixNodeSignedEndpointLowerRawRecoveryUnit
    lam base gamma beta pivot
  let regularized : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRegularizedPrincipal
      lam base gamma beta pivot
  let principal : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRecoveredPrimary
      lam base gamma beta pivot
  change ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
    p.1.2 ≠ 0 → p.2 ≠ 0 →
      q p = 0 ∧ fderiv ℝ q p = principal p • fderiv ℝ z p
  have hjet :=
    eventually_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_punctured_jet
      (pivot := pivot) hord.injective hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hrecover := eventually_sixNodeSignedEndpointLowerRaw_endpoint_recovery
    (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
      hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum
  have hunit :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).2
  filter_upwards [hjet, hrecover, hunit] with p hj hr hu
  intro hz0 hs0 hx hy
  obtain ⟨hq0, hqD⟩ := hj hz0 hs0 hx hy
  obtain ⟨hH, hrs, hrecovery, _⟩ := hr hz0 hs0 hx hy
  let jet : ℝ :=
    ((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
        (sixNodeNodalPolynomial lam).eval (rho p)) /
      (sigma p - rho p)) / p.1.2 ^ 2)
  have hproduct : unit p * jet = regularized p := by
    apply lowerRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
      hH hrs hx hrecovery
    rfl
  have hscalar : jet = principal p := by
    change jet = regularized p / unit p
    exact (eq_div_iff hu).2 (by simpa only [mul_comm] using hproduct)
  refine ⟨hq0, ?_⟩
  rw [hqD]
  change jet • fderiv ℝ z p = principal p • fderiv ℝ z p
  rw [hscalar]

/-- Normal-crossing factorization in its smooth regularized form. -/
theorem eventually_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_regularized_jet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
    let q := sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
    let z := sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot
    let principal := sixNodeSignedEndpointUpperRawRecoveredPrimary
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      p.1.2 ≠ 0 → p.2 ≠ 0 →
        q p = 0 ∧ fderiv ℝ q p = principal p • fderiv ℝ z p := by
  dsimp only
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointUpperRawColonPack
  let W : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let rho : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot (pack p)
  let sigma : Raw → ℝ := fun p ↦ sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot (pack p)
  let q : Raw → ℝ :=
    sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  let unit : Raw → ℝ := sixNodeSignedEndpointUpperRawRecoveryUnit
    lam base gamma beta pivot
  let regularized : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRegularizedPrincipal
      lam base gamma beta pivot
  let principal : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRecoveredPrimary
      lam base gamma beta pivot
  change ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
    p.1.2 ≠ 0 → p.2 ≠ 0 →
      q p = 0 ∧ fderiv ℝ q p = principal p • fderiv ℝ z p
  have hjet :=
    eventually_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_punctured_jet
      (pivot := pivot) hord.injective hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hrecover := eventually_sixNodeSignedEndpointUpperRaw_endpoint_recovery
    (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
      hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum
  have hunit :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).2
  filter_upwards [hjet, hrecover, hunit] with p hj hr hu
  intro hz0 hs0 hx hy
  obtain ⟨hq0, hqD⟩ := hj hz0 hs0 hx hy
  obtain ⟨hH, hrs, _, hrecovery⟩ := hr hz0 hs0 hx hy
  let jet : ℝ :=
    ((((-(2 : ℝ) / threeStepWeightEnergy lam (W p)) *
        (sixNodeNodalPolynomial lam).eval (sigma p)) /
      (rho p - sigma p)) / p.1.2 ^ 2)
  have hproduct : unit p * jet = regularized p := by
    apply upperRecoveryUnit_mul_primaryQuotientJet_eq_regularizedPrincipal
      hH hrs hx hrecovery
    rfl
  have hscalar : jet = principal p := by
    change jet = regularized p / unit p
    exact (eq_div_iff hu).2 (by simpa only [mul_comm] using hproduct)
  refine ⟨hq0, ?_⟩
  rw [hqD]
  change jet • fderiv ℝ z p = principal p • fderiv ℝ z p
  rw [hscalar]

/-! ## Regularized first-jet remainders -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Elementary calculus step used after identifying a smooth primary
coefficient: subtracting `z * principal` kills both value and full first
derivative on the zero-primary locus. -/
theorem value_fderiv_sub_mul_eq_zero_of_primary_jet
    {q z principal : E → ℝ} {p : E}
    (hq : DifferentiableAt ℝ q p)
    (hz : DifferentiableAt ℝ z p)
    (hp : DifferentiableAt ℝ principal p)
    (hz0 : z p = 0) (hq0 : q p = 0)
    (hqD : fderiv ℝ q p = principal p • fderiv ℝ z p) :
    q p - z p * principal p = 0 ∧
      fderiv ℝ (fun x ↦ q x - z x * principal x) p = 0 := by
  constructor
  · rw [hq0, hz0]
    ring
  · change fderiv ℝ (q - z * principal) p = 0
    rw [fderiv_sub hq (hz.mul hp),
      fderiv_mul hz hp, hqD, hz0]
    simp

def sixNodeSignedEndpointLowerRawRegularizedRemainder
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot p -
    sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot p *
      sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot p

def sixNodeSignedEndpointUpperRawRegularizedRemainder
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot p -
    sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot p *
      sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot p

theorem contDiffAt_sixNodeSignedEndpointLowerRawRegularizedRemainder
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRawRegularizedRemainder
        lam base gamma beta pivot) 0 := by
  have hq : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).contDiffAt
  have hz : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
  have hp : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot) 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1
  exact hq.sub (hz.mul hp)

theorem contDiffAt_sixNodeSignedEndpointUpperRawRegularizedRemainder
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRawRegularizedRemainder
        lam base gamma beta pivot) 0 := by
  have hq : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).contDiffAt
  have hz : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
  have hp : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot) 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1
  exact hq.sub (hz.mul hp)

/-- The lower regularized remainder has zero value and zero full first jet
on the punctured common-zero locus. -/
theorem eventually_sixNodeSignedEndpointLowerRawRegularizedRemainder_punctured_jet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
    let f := sixNodeSignedEndpointLowerRawRegularizedRemainder
      lam base gamma beta pivot
    let z := sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      p.1.2 ≠ 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
  dsimp only
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let q : Raw → ℝ :=
    sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let principal : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRecoveredPrimary
      lam base gamma beta pivot
  let f : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRegularizedRemainder
      lam base gamma beta pivot
  change ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
    p.1.2 ≠ 0 → p.2 ≠ 0 →
      f p = 0 ∧ fderiv ℝ f p = 0
  have hq : ContDiffAt ℝ 1 q 0 :=
    (analyticAt_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).contDiffAt
  have hz : ContDiffAt ℝ 1 z 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
  have hp : ContDiffAt ℝ 1 principal 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.of_le (by simp)
  have hjet :=
    eventually_sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient_regularized_jet
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hlocal : ∀ᶠ p in nhds 0,
      DifferentiableAt ℝ q p ∧ DifferentiableAt ℝ z p ∧
        DifferentiableAt ℝ principal p := by
    filter_upwards [hq.eventually (by simp), hz.eventually (by simp),
      hp.eventually (by simp)] with p hqp hzp hpp
    exact ⟨hqp.differentiableAt (by norm_num),
      hzp.differentiableAt (by norm_num),
      hpp.differentiableAt (by norm_num)⟩
  filter_upwards [hjet, hlocal] with p hj hsmooth
  intro hz0 hs0 hx hy
  obtain ⟨hq0, hqD⟩ := hj hz0 hs0 hx hy
  have hout := value_fderiv_sub_mul_eq_zero_of_primary_jet
    hsmooth.1 hsmooth.2.1 hsmooth.2.2 hz0 hq0 hqD
  change q p - z p * principal p = 0 ∧
    fderiv ℝ (fun x ↦ q x - z x * principal x) p = 0
  exact hout

/-- The upper regularized remainder has zero value and zero full first jet
on the punctured common-zero locus. -/
theorem eventually_sixNodeSignedEndpointUpperRawRegularizedRemainder_punctured_jet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
    let f := sixNodeSignedEndpointUpperRawRegularizedRemainder
      lam base gamma beta pivot
    let z := sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot
    let s := sixNodeSignedEndpointUpperRawOppositeNormal
      lam base gamma beta pivot
    ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      p.1.2 ≠ 0 → p.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
  dsimp only
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let q : Raw → ℝ :=
    sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      lam base gamma beta pivot
  let z : Raw → ℝ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s : Raw → ℝ := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  let principal : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRecoveredPrimary
      lam base gamma beta pivot
  let f : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRegularizedRemainder
      lam base gamma beta pivot
  change ∀ᶠ p : Raw in nhds 0, z p = 0 → s p = 0 →
    p.1.2 ≠ 0 → p.2 ≠ 0 →
      f p = 0 ∧ fderiv ℝ f p = 0
  have hq : ContDiffAt ℝ 1 q 0 :=
    (analyticAt_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hgb hbaseGamma hbaseBeta horder).contDiffAt
  have hz : ContDiffAt ℝ 1 z 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta).contDiffAt
  have hp : ContDiffAt ℝ 1 principal 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed).1.of_le (by simp)
  have hjet :=
    eventually_sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient_regularized_jet
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hlocal : ∀ᶠ p in nhds 0,
      DifferentiableAt ℝ q p ∧ DifferentiableAt ℝ z p ∧
        DifferentiableAt ℝ principal p := by
    filter_upwards [hq.eventually (by simp), hz.eventually (by simp),
      hp.eventually (by simp)] with p hqp hzp hpp
    exact ⟨hqp.differentiableAt (by norm_num),
      hzp.differentiableAt (by norm_num),
      hpp.differentiableAt (by norm_num)⟩
  filter_upwards [hjet, hlocal] with p hj hsmooth
  intro hz0 hs0 hx hy
  obtain ⟨hq0, hqD⟩ := hj hz0 hs0 hx hy
  have hout := value_fderiv_sub_mul_eq_zero_of_primary_jet
    hsmooth.1 hsmooth.2.1 hsmooth.2.2 hz0 hq0 hqD
  change q p - z p * principal p = 0 ∧
    fderiv ℝ (fun x ↦ q x - z x * principal x) p = 0
  exact hout

/-! ## Collision-axis continuation in an actual normal-crossing chart -/

/-- The lower punctured jet extends across both collision axes in any
normal-crossing chart whose first two scalar slots are the two raw signed
amplitudes. -/
theorem eventually_sixNodeSignedEndpointLowerRawRegularizedRemainder_corner_jet_of_normalCrossingChart
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (horizontal :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ)
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) horizontal 0)
    (hfirst : ∀ᶠ p in nhds 0,
      (d.chart p).1.1.1.1 = p.1.2)
    (hsecond : ∀ᶠ p in nhds 0,
      (d.chart p).1.1.1.2 = p.2) :
    ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p = 0 →
      sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot p = 0 →
      sixNodeSignedEndpointLowerRawRegularizedRemainder
          lam base gamma beta pivot p = 0 ∧
        fderiv ℝ
          (sixNodeSignedEndpointLowerRawRegularizedRemainder
            lam base gamma beta pivot) p = 0 := by
  let f := sixNodeSignedEndpointLowerRawRegularizedRemainder
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRawRegularizedRemainder
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hfixed).of_le
          (by norm_num)
  have hpunc :=
    eventually_sixNodeSignedEndpointLowerRawRegularizedRemainder_punctured_jet
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hpuncChart : ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      (d.chart p).1.1.1.1 ≠ 0 → (d.chart p).1.1.1.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    filter_upwards [hpunc, hfirst, hsecond] with p hp hx hy
    intro hz0 hs0 hcx hcy
    rw [hx] at hcx
    rw [hy] at hcy
    exact hp hz0 hs0 hcx hcy
  exact d.eventually_corner_jet_of_punctured_amplitudes hf hpuncChart

/-- Reflected collision-axis continuation for the upper raw chart. -/
theorem eventually_sixNodeSignedEndpointUpperRawRegularizedRemainder_corner_jet_of_normalCrossingChart
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
          Polynomial.C (threeStepWeightEnergy lam base))
    (horizontal :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ)
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) horizontal 0)
    (hfirst : ∀ᶠ p in nhds 0,
      (d.chart p).1.1.1.1 = p.1.2)
    (hsecond : ∀ᶠ p in nhds 0,
      (d.chart p).1.1.1.2 = p.2) :
    ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p = 0 →
      sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot p = 0 →
      sixNodeSignedEndpointUpperRawRegularizedRemainder
          lam base gamma beta pivot p = 0 ∧
        fderiv ℝ
          (sixNodeSignedEndpointUpperRawRegularizedRemainder
            lam base gamma beta pivot) p = 0 := by
  let f := sixNodeSignedEndpointUpperRawRegularizedRemainder
    lam base gamma beta pivot
  let z := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let s := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRawRegularizedRemainder
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hfixed).of_le
          (by norm_num)
  have hpunc :=
    eventually_sixNodeSignedEndpointUpperRawRegularizedRemainder_punctured_jet
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder hbaseGamma
        hbaseBeta hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
  have hpuncChart : ∀ᶠ p in nhds 0, z p = 0 → s p = 0 →
      (d.chart p).1.1.1.1 ≠ 0 → (d.chart p).1.1.1.2 ≠ 0 →
        f p = 0 ∧ fderiv ℝ f p = 0 := by
    filter_upwards [hpunc, hfirst, hsecond] with p hp hx hy
    intro hz0 hs0 hcx hcy
    rw [hx] at hcx
    rw [hy] at hcy
    exact hp hz0 hs0 hcx hcy
  exact d.eventually_corner_jet_of_punctured_amplitudes hf hpuncChart

end

end ProofProject
