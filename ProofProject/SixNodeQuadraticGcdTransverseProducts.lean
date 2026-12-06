module

public import ProofProject.SixNodeQuadraticGcdAllocationBranches
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNeutralForwardAssembly
public import ProofProject.SixNodeSignedSourceReturnedNormalTransverseProductCoprime

@[expose] public section


/-!
# Products at a proper quadratic-gcd collision

The split allocation branch makes the two omitted endpoint weights equal to
`q²`, is regular and coprime for `q ≠ 0`, and converges exactly to the given
two-face fixed pair. This file applies the positive-sheet
identities on that branch and takes their scalar limit at `q = 0`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option maxHeartbeats 4000000

/-- A scalar identity valid on a punctured right neighborhood extends to
the base point when both sides are continuous there. -/
private theorem eq_zero_of_continuousAt_of_eventually_eq_pos
    {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (heq : ∀ᶠ q in nhds 0, 0 < q → f q = g q) :
    f 0 = g 0 := by
  let s : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hs : Tendsto s atTop (nhds 0) := by
    simpa only [s, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heqAlong : ∀ᶠ n in atTop, f (s n) = g (s n) := by
    have hpull := hs.eventually heq
    filter_upwards [hpull] with n hn
    exact hn (by dsimp only [s]; positivity)
  have hlimF : Tendsto (fun n ↦ f (s n)) atTop (nhds (f 0)) :=
    hf.tendsto.comp hs
  have hlimG : Tendsto (fun n ↦ f (s n)) atTop (nhds (g 0)) := by
    apply (hg.tendsto.comp hs).congr'
    exact heqAlong.mono fun _ h ↦ h.symm
  exact tendsto_nhds_unique hlimF hlimG

/-- The split allocation branch proves the two products
at the quadratic-gcd two-face collision. The two factor equalities only
identify the labels of the root germ at `q=0`; the path itself was built
without coprimality or a resultant denominator. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_splitAllocation
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {r₀ r₁ a b : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (split : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hPzero : sixNodeQuadraticGcdSameLeft (split.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  obtain ⟨c⟩ :=
    nonempty_sixNodeSignedEndpointCanonicalReturnedNormalPairCore_of_twoFaceReturnCoreData
      hord.injective hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta d
  let W : ℝ → Fin 6 → ℝ :=
    split.sameFixedFactorWeight lam gamma beta
  let rho : ℝ → ℝ := split.sameLowerRoot lam gamma beta
  let sigma : ℝ → ℝ := split.sameUpperRoot lam gamma beta
  have hKbase := sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
    hord.injective hdet henergy hgb hbaseGamma hbaseBeta
  have hQgamma :
      (sixNodeQuadraticGcdSameRight (split.root 0)).eval (lam gamma) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed gamma
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hQbeta :
      (sixNodeQuadraticGcdSameRight (split.root 0)).eval (lam beta) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed beta
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using split.sameFixedFactorWeight_analyticAt
      hord.injective hgb hQgamma hQbeta
  have hWzero : W 0 = base := by
    exact split.sameFixedFactorWeight_zero_of_regular
      hord.injective hgb hdet henergy hfixed hKbase hQzero
  have hrootsCont := split.sameRoots_continuousAt
    hord.injective hgb horder hQgamma hQbeta
  have hrhoCont : ContinuousAt rho 0 := by
    simpa only [rho] using hrootsCont.1
  have hsigmaCont : ContinuousAt sigma 0 := by
    simpa only [sigma] using hrootsCont.2
  have hrhoZero : rho 0 = lam gamma := by
    simpa only [rho] using split.sameLowerRoot_zero
      hord.injective hgb horder
  have hsigmaZero : sigma 0 = lam beta := by
    simpa only [sigma] using split.sameUpperRoot_zero
      hord.injective hgb horder
  have hWSum (q : ℝ) : ∑ i : Fin 6, W q i = 1 := by
    exact sum_sixNodeFixedFactorWeight_eq_one hord.injective
      (sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree lam gamma beta q
        (sixNodeQuadraticGcdSameRight (split.root q)))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (split.root q))
  have hactual := split.eventually_sameAllocationActualData
    hord.injective hgb horder hbaseGamma hbaseBeta hbaseRetained hdet
      henergy hdetNext hfixed hPzero hQzero
  let lowerSource : ℝ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun q ↦ sixNodeSignedEndpointLowerRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hsum
        (W q) (hWSum q)
  let upperSource : ℝ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun q ↦ sixNodeSignedEndpointUpperRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hsum
        (W q) (hWSum q)
  have hlowerSourceCont : ContinuousAt lowerSource 0 := by
    exact continuousAt_sixNodeSignedEndpointLowerRawSourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hsum hWanalytic.continuousAt hWSum
  have hupperSourceCont : ContinuousAt upperSource 0 := by
    exact continuousAt_sixNodeSignedEndpointUpperRawSourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hsum hWanalytic.continuousAt hWSum
  have hlowerSourceZero : lowerSource 0 = 0 := by
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        funext i
        change sixNodeSignedEndpointRetainedRaw base gamma beta pivot
            (W 0) i = 0
        rw [hWzero, sixNodeSignedEndpointRetainedRaw_self
          hbaseGamma hbaseBeta]
        rfl
      · change Real.sqrt (W 0 gamma) = 0
        rw [hWzero, hbaseGamma, Real.sqrt_zero]
    · change Real.sqrt (W 0 beta) = 0
      rw [hWzero, hbaseBeta, Real.sqrt_zero]
  have hupperSourceZero : upperSource 0 = 0 := by
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        funext i
        change sixNodeSignedEndpointRetainedRaw base gamma beta pivot
            (W 0) i = 0
        rw [hWzero, sixNodeSignedEndpointRetainedRaw_self
          hbaseGamma hbaseBeta]
        rfl
      · change Real.sqrt (W 0 beta) = 0
        rw [hWzero, hbaseBeta, Real.sqrt_zero]
    · change Real.sqrt (W 0 gamma) = 0
      rw [hWzero, hbaseGamma, Real.sqrt_zero]
  rcases mem_nhds_iff.mp c.lower_identity with
    ⟨lowerOpen, hlowerOpenSub, hlowerOpen, hzeroLowerOpen⟩
  rcases mem_nhds_iff.mp c.upper_identity with
    ⟨upperOpen, hupperOpenSub, hupperOpen, hzeroUpperOpen⟩
  have hlowerOpenEvent : ∀ᶠ q in nhds 0, lowerSource q ∈ lowerOpen := by
    have ht : Tendsto lowerSource (nhds 0) (nhds 0) := by
      simpa only [hlowerSourceZero] using hlowerSourceCont.tendsto
    exact ht.eventually (hlowerOpen.mem_nhds hzeroLowerOpen)
  have hupperOpenEvent : ∀ᶠ q in nhds 0, upperSource q ∈ upperOpen := by
    have ht : Tendsto upperSource (nhds 0) (nhds 0) := by
      simpa only [hupperSourceZero] using hupperSourceCont.tendsto
    exact ht.eventually (hupperOpen.mem_nhds hzeroUpperOpen)
  have hpairs : ∀ᶠ q in nhds 0, 0 < q →
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam (W q)
            (rho q) (sigma q) * c.lowerQ (lowerSource q) =
        sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
          lam (sixNodeCanonicalCubic lam (W q))
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)))
            (threeStepWeightEnergy lam (W q)) (rho q) (sigma q) ∧
      sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (W q)
            (rho q) (sigma q) * c.upperQ (upperSource q) =
        sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
          lam (sixNodeCanonicalCubic lam (W q))
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)))
            (threeStepWeightEnergy lam (W q)) (rho q) (sigma q) := by
    filter_upwards [hactual, hlowerOpenEvent, hupperOpenEvent] with
      q hdata hlowerIn hupperIn
    intro hq
    have hwpos : ∀ i, 0 < W q i := by
      intro i
      by_cases hig : i = gamma
      · subst i
        change 0 < split.sameFixedFactorWeight lam gamma beta q gamma
        rw [hdata.endpoint_gamma]
        exact sq_pos_of_pos hq
      by_cases hib : i = beta
      · subst i
        change 0 < split.sameFixedFactorWeight lam gamma beta q beta
        rw [hdata.endpoint_beta]
        exact sq_pos_of_pos hq
      change 0 < split.sameFixedFactorWeight lam gamma beta q i
      exact hdata.retained_pos i hig hib
    have hcoprime := hdata.coprime_of_ne hq.ne'
    have hlowerCanonical : ∀ᶠ p in nhds (lowerSource q),
        sixNodeSignedEndpointLowerRawReturnedNormal
              lam base gamma beta pivot p =
          sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * c.lowerR p +
            p.2 ^ 2 *
              sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * c.lowerQ p :=
      Filter.Eventually.mono (hlowerOpen.mem_nhds hlowerIn)
        (fun p hp ↦ hlowerOpenSub hp)
    have hupperCanonical : ∀ᶠ p in nhds (upperSource q),
        sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p =
          sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * c.upperR p +
            p.2 ^ 2 *
              sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * c.upperQ p :=
      Filter.Eventually.mono (hupperOpen.mem_nhds hupperIn)
        (fun p hp ↦ hupperOpenSub hp)
    constructor
    · exact upperRecoveryUnit_mul_lowerSquareCoefficient_eq_regularized
        hord hbeta hbaseGamma hbaseBeta hgb hgp hbp hsum hwpos
          hdata.weight_sum hdata.fixedSheet hcoprime hdata.roots.2
          hdata.roots.1 c.lowerQ_continuous
          (by simpa only [lowerSource, W, rho, sigma] using hlowerCanonical)
    · exact lowerRecoveryUnit_mul_upperSquareCoefficient_eq_regularized
        hord hgamma hbaseGamma hbaseBeta hgb hgp hbp hsum hwpos
          hdata.weight_sum hdata.fixedSheet hcoprime hdata.roots.2
          hdata.roots.1 c.upperQ_continuous
          (by simpa only [upperSource, W, rho, sigma] using hupperCanonical)
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hPgamma :
      (sixNodeCanonicalCubic lam base).eval (lam gamma) ≠ 0 := by
    rcases hgamma with rfl | rfl
    · exact hP.2.1.ne'
    · exact hP.2.2.1.ne'
  have hPbeta :
      (sixNodeCanonicalCubic lam base).eval (lam beta) ≠ 0 := by
    rcases hbeta with rfl | rfl
    · exact hP.2.2.2.1.ne
    · exact hP.2.2.2.2.1.ne
  have hQgammaBase : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam base)).eval (lam gamma) ≠ 0 := by
    simpa only [hQzero] using hQgamma
  have hQbetaBase : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam base)).eval (lam beta) ≠ 0 := by
    simpa only [hQzero] using hQbeta
  have hstateCont : ContinuousAt
      (fun q ↦ (W q, (rho q, sigma q))) 0 :=
    hWanalytic.continuousAt.prodMk (hrhoCont.prodMk hsigmaCont)
  have hstateZero : (W 0, (rho 0, sigma 0)) =
      (base, (lam gamma, lam beta)) := by
    rw [hWzero, hrhoZero, hsigmaZero]
  have hlowerUnitCont : ContinuousAt (fun q ↦
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam (W q)
        (rho q) (sigma q)) 0 := by
    have houter := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord hbeta hdet hP (rho := lam gamma)
    rw [← hstateZero] at houter
    have hc := houter.continuousAt.comp
      (f := fun q ↦ (W q, (rho q, sigma q))) hstateCont
    change ContinuousAt (fun q ↦
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam (W q)
        (rho q) (sigma q)) 0 at hc
    exact hc
  have hupperUnitCont : ContinuousAt (fun q ↦
      sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (W q)
        (rho q) (sigma q)) 0 := by
    have houter := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord hgamma hdet hP (sigma := lam beta)
    rw [← hstateZero] at houter
    have hc := houter.continuousAt.comp
      (f := fun q ↦ (W q, (rho q, sigma q))) hstateCont
    change ContinuousAt (fun q ↦
      sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (W q)
        (rho q) (sigma q)) 0 at hc
    exact hc
  have hlowerCoeffCont : ContinuousAt
      (fun q ↦ c.lowerQ (lowerSource q)) 0 :=
    c.lowerQ_continuous.continuousAt.comp hlowerSourceCont
  have hupperCoeffCont : ContinuousAt
      (fun q ↦ c.upperQ (upperSource q)) 0 :=
    c.upperQ_continuous.continuousAt.comp hupperSourceCont
  have hlowerRegularizedCont : ContinuousAt (fun q ↦
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam (W q))
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)))
          (threeStepWeightEnergy lam (W q)) (rho q) (sigma q)) 0 := by
    apply continuousAt_sixNodeLowerReturnedNormalRegularized_comp
      hWanalytic.continuousAt hrhoCont hsigmaCont
    · simpa only [hWzero] using hdet
    · simpa only [hWzero] using henergy
    · simpa only [hWzero] using hdetNext
    · simpa only [hWzero, hrhoZero] using hPgamma
    · simpa only [hWzero, hrhoZero] using hQgammaBase
    · simpa only [hrhoZero, hsigmaZero] using
        sub_ne_zero.mpr horder.ne'
  have hupperRegularizedCont : ContinuousAt (fun q ↦
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam (W q))
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)))
          (threeStepWeightEnergy lam (W q)) (rho q) (sigma q)) 0 := by
    apply continuousAt_sixNodeUpperReturnedNormalRegularized_comp
      hWanalytic.continuousAt hrhoCont hsigmaCont
    · simpa only [hWzero] using hdet
    · simpa only [hWzero] using henergy
    · simpa only [hWzero] using hdetNext
    · simpa only [hWzero, hsigmaZero] using hPbeta
    · simpa only [hWzero, hsigmaZero] using hQbetaBase
    · simpa only [hrhoZero, hsigmaZero] using
        sub_ne_zero.mpr horder.ne'
  have hlowerCorner := eq_zero_of_continuousAt_of_eventually_eq_pos
    (hlowerUnitCont.mul hlowerCoeffCont) hlowerRegularizedCont
      (hpairs.mono fun q hq hpos ↦ (hq hpos).1)
  have hupperCorner := eq_zero_of_continuousAt_of_eventually_eq_pos
    (hupperUnitCont.mul hupperCoeffCont) hupperRegularizedCont
      (hpairs.mono fun q hq hpos ↦ (hq hpos).2)
  have hlowerProduct :
      sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
            (lam gamma) (lam beta) *
          fderiv ℝ d.lowerColonAmp 0 (0, 1) =
        sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
          lam (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
            (threeStepWeightEnergy lam base) (lam gamma) (lam beta) := by
    change sixNodeExplicitUpperEndpointRecoveryUnit beta lam (W 0)
          (rho 0) (sigma 0) * c.lowerQ (lowerSource 0) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam (W 0))
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W 0)))
          (threeStepWeightEnergy lam (W 0)) (rho 0) (sigma 0)
      at hlowerCorner
    simpa only [hWzero, hrhoZero, hsigmaZero, hlowerSourceZero,
      c.lowerQ_zero] using hlowerCorner
  have hupperProduct :
      sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
            (lam gamma) (lam beta) *
          fderiv ℝ d.upperColonAmp 0 (0, 1) =
        sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
          lam (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
            (threeStepWeightEnergy lam base) (lam gamma) (lam beta) := by
    change sixNodeExplicitLowerEndpointRecoveryUnit gamma lam (W 0)
          (rho 0) (sigma 0) * c.upperQ (upperSource 0) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam (W 0))
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W 0)))
          (threeStepWeightEnergy lam (W 0)) (rho 0) (sigma 0)
      at hupperCorner
    simpa only [hWzero, hrhoZero, hsigmaZero, hupperSourceZero,
      c.upperQ_zero] using hupperCorner
  exact ⟨{
    lowerUnit := sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
      (lam gamma) (lam beta)
    upperUnit := sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
      (lam gamma) (lam beta)
    lowerUnit_pos := sixNodeExplicitUpperEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    upperUnit_pos := sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    lower_product := hlowerProduct
    upper_product := hupperProduct }⟩

/-! ## Eliminating the split-data premise -/

/-- Explicit proper-quadratic-gcd root data automatically produce the split
allocation required by the preceding continuation theorem.  Notice that no
separation of a common root from the opposite simple quotient root is
assumed: it follows from the positive Morse residual at that common root. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_explicitQuadraticGcdRoots
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ} {r₀ r₁ a b : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (hGform : G = (X - C r₀) * (X - C r₁))
    (hAform : A = X - C a) (hBform : B = X - C b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  let D := sixNodeNodalPolynomial lam
  let C₀ := threeStepWeightEnergy lam base
  have hC₀pos : 0 < C₀ := by
    exact sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hbaseFactor : D + C C₀ =
      ((X - C r₀) * (X - C r₁)) ^ 2 *
        ((X - C a) * (X - C b)) := by
    calc
      D + C C₀ = sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
        simpa only [D, C₀] using hfixed.symm
      _ = ((X - C r₀) * (X - C r₁)) ^ 2 *
          ((X - C a) * (X - C b)) := by
        rw [hPA, hQB, hGform, hAform, hBform]
        ring
  have hD₀ : D.eval r₀ = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₀) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    linarith
  have hD₁ : D.eval r₁ = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₁) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    linarith
  have hDa : D.eval a = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval a) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, mul_zero] at he
    linarith
  have hDb : D.eval b = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval b) hbaseFactor
    simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
      sub_self, zero_mul, mul_zero] at he
    linarith
  have hGr₀ : G.eval r₀ = 0 := by rw [hGform]; simp
  have hGr₁ : G.eval r₁ = 0 := by rw [hGform]; simp
  obtain ⟨H₀, s₀, hH₀factor, hH₀pos, hs₀A, hs₀zero,
      hs₀strict, hs₀slope, hs₀sq⟩ :=
    exists_sixNode_quadraticCommonFactorRoot_positiveMorseCoordinate
      hfixed hC₀pos hPA hQB hGr₀
  obtain ⟨H₁, s₁, hH₁factor, hH₁pos, hs₁A, hs₁zero,
      hs₁strict, hs₁slope, hs₁sq⟩ :=
    exists_sixNode_quadraticCommonFactorRoot_positiveMorseCoordinate
      hfixed hC₀pos hPA hQB hGr₁
  have hH₀eq : H₀ = (X - C r₁) ^ 2 *
      ((X - C a) * (X - C b)) := by
    apply mul_left_cancel₀
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r₀))
    calc
      (X - C r₀) ^ 2 * H₀ =
          D - C (D.eval r₀) := hH₀factor.symm
      _ = D + C C₀ := by rw [hD₀]; simp
      _ = ((X - C r₀) * (X - C r₁)) ^ 2 *
          ((X - C a) * (X - C b)) := hbaseFactor
      _ = (X - C r₀) ^ 2 *
          ((X - C r₁) ^ 2 * ((X - C a) * (X - C b))) := by ring
  have hH₁eq : H₁ = (X - C r₀) ^ 2 *
      ((X - C a) * (X - C b)) := by
    apply mul_left_cancel₀
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r₁))
    calc
      (X - C r₁) ^ 2 * H₁ =
          D - C (D.eval r₁) := hH₁factor.symm
      _ = D + C C₀ := by rw [hD₁]; simp
      _ = ((X - C r₀) * (X - C r₁)) ^ 2 *
          ((X - C a) * (X - C b)) := hbaseFactor
      _ = (X - C r₁) ^ 2 *
          ((X - C r₀) ^ 2 * ((X - C a) * (X - C b))) := by ring
  have hr₀b : r₀ ≠ b := by
    intro hr
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₀) hH₀eq
    rw [← hr] at he
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      mul_zero] at he
    linarith
  have hr₁b : r₁ ≠ b := by
    intro hr
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval r₁) hH₁eq
    rw [← hr] at he
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      mul_zero] at he
    linarith
  have hab : a ≠ b := by
    intro habEq
    rcases hcoprime with ⟨U, V, hbezout⟩
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval a) hbezout
    rw [hAform, hBform, ← habEq] at he
    simpa using he
  have hDdera : D.derivative.eval a ≠ 0 := by
    have hDpoly : D = (X - C a) *
        (((X - C r₀) * (X - C r₁)) ^ 2 * (X - C b)) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C a) *
            (((X - C r₀) * (X - C r₁)) ^ 2 * (X - C b)) -
              C C₀ := by rw [hbaseFactor]; ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (pow_ne_zero 2 (mul_ne_zero
        (sub_ne_zero.mpr hr₀a.symm) (sub_ne_zero.mpr hr₁a.symm)))
      (sub_ne_zero.mpr hab)
  have hDderb : D.derivative.eval b ≠ 0 := by
    have hDpoly : D = (X - C b) *
        (((X - C r₀) * (X - C r₁)) ^ 2 * (X - C a)) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C b) *
            (((X - C r₀) * (X - C r₁)) ^ 2 * (X - C a)) -
              C C₀ := by rw [hbaseFactor]; ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (pow_ne_zero 2 (mul_ne_zero
        (sub_ne_zero.mpr hr₀b.symm) (sub_ne_zero.mpr hr₁b.symm)))
      (sub_ne_zero.mpr hab.symm)
  have hs₀deriv : deriv s₀ r₀ ≠ 0 := by
    rw [hs₀strict.hasDerivAt.deriv]
    exact hs₀slope
  have hs₁deriv : deriv s₁ r₁ ≠ 0 := by
    rw [hs₁strict.hasDerivAt.deriv]
    exact hs₁slope
  obtain ⟨split⟩ := exists_sixNodeQuadraticGcdSplitRootData
    (sixNodeNodalPolynomial_isMonicOfDegree lam) hbaseFactor hD₀ hD₁
      hDa hDb hr₀r₁ hr₀a hr₀b hr₁a hr₁b hab hs₀A hs₀zero
        hs₀deriv hs₀sq hs₁A hs₁zero hs₁deriv hs₁sq hDdera hDderb
  have hPzero : sixNodeQuadraticGcdSameLeft (split.root 0) =
      sixNodeCanonicalCubic lam base := by
    rw [split.sameLeft_zero, ← hAform, ← hGform, ← hPA]
  have hQzero : sixNodeQuadraticGcdSameRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [split.sameRight_zero, ← hBform, ← hGform, ← hQB]
  exact nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_splitAllocation
    hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed split
        hPzero hQzero d

/-- ProductData at every proper quadratic-gcd two-face
collision. This is the assumption-free collision consumer: the roots and
the analytic split allocation are constructed internally from the displayed
monic gcd factorization. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_quadraticGcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  have hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  obtain ⟨x, hx, y, hy, z, hz, hPfactor, hGcase⟩ :=
    monicQuadraticFactor_of_fixedSheetCubic hord
      (sixNodeCanonicalCubic_isMonicOfDegree lam base) hPsign hG hA hPA
  have hxy : x < y := hx.2.trans (hord.2.1.trans hy.1)
  have hyz : y < z := hy.2.trans (hord.2.2.2.1.trans hz.1)
  have hxz : x < z := hxy.trans hyz
  obtain ⟨k, hBk⟩ := Polynomial.isMonicOfDegree_one_iff.mp hB
  let b := -k
  have hBform : B = X - C b := by
    rw [hBk]
    simp only [b, map_neg, sub_neg_eq_add]
  rcases hGcase with hGxy | hGxz | hGyz
  · have hAform : A = X - C z := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C z) := by rw [hGxy]
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_explicitQuadraticGcdRoots
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hPA
            hQB hcoprime hGxy hAform hBform (ne_of_lt hxy)
              (ne_of_lt hxz) (ne_of_lt hyz) d
  · have hAform : A = X - C y := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C y) := by rw [hGxz]; ring
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_explicitQuadraticGcdRoots
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hPA
            hQB hcoprime hGxz hAform hBform (ne_of_lt hxz)
              (ne_of_lt hxy) (ne_of_gt hyz) d
  · have hAform : A = X - C x := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C x) := by rw [hGyz]; ring
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_explicitQuadraticGcdRoots
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hPA
            hQB hcoprime hGyz hAform hBform (ne_of_lt hyz)
              (ne_of_gt hxy) (ne_of_gt hxz) d

/-- Direct forward-law consumer for the proper quadratic-gcd two-face
stratum. In particular, callers no longer need to supply the
products as an independent hypothesis in this branch. -/
theorem
    SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData.eventually_forward_of_regularQuadraticGcdTwoFace
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {m : ℝ} (hm : m < 1) :
    (∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p) ∧
      ∀ᶠ p in nhds 0,
        0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p →
          m * sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p ≤
            sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p := by
  obtain ⟨products⟩ :=
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_quadraticGcd
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hG hA
          hB hPA hQB hcoprime d
  have hbaseNonnegative : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hbaseGamma]
    by_cases hib : i = beta
    · subst i
      rw [hbaseBeta]
    exact (hbaseRetained i hig hib).le
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hnextNonnegative :
      ∀ i, 0 ≤ threeStepWeightMap lam base i :=
    fun i ↦ threeStepWeightMap_nonneg hbaseNonnegative i
  have hHnextNonnegative :
      0 ≤ threeStepWeightEnergy lam (threeStepWeightMap lam base) := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    exact Finset.sum_nonneg (fun i _ ↦
      mul_nonneg (hnextNonnegative i) (sq_nonneg _))
  have hHnext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base) :=
    lt_of_le_of_ne hHnextNonnegative henergyNext.symm
  have hrho : lam gamma ∈ Set.Icc (lam 1) (lam 2) := by
    rcases hgamma with rfl | rfl
    · exact ⟨le_rfl, hord.2.1.le⟩
    · exact ⟨hord.2.1.le, le_rfl⟩
  have hsigma : lam beta ∈ Set.Icc (lam 3) (lam 4) := by
    rcases hbeta with rfl | rfl
    · exact ⟨le_rfl, hord.2.2.2.1.le⟩
    · exact ⟨hord.2.2.2.1.le, le_rfl⟩
  exact d.eventually_forward_of_transverseProduct_products
    hord hbaseNonnegative hdet hH hdetNext hHnext hfixed hgb
      hbaseGamma hbaseBeta hrho hsigma products.lowerUnit_pos
        products.upperUnit_pos products.lower_product products.upper_product hm

end

end ProofProject
