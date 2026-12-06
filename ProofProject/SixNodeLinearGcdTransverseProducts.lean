module

public import ProofProject.SixNodeLinearGcdAllocationActual
public import ProofProject.SixNodeQuadraticGcdTransverseProducts
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNeutralForwardAssembly
public import ProofProject.SixNodeSignedSourceReturnedNormalTransverseProductCoprime

@[expose] public section


/-!
# Products at a proper linear-gcd collision

The analytic allocation splits the unique common root, reconstructs actual
endpoint weights with value `q²`, and is coprime for `q ≠ 0`. The positive
identities therefore extend to the collision by scalar continuity.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option maxHeartbeats 4000000

private theorem linear_eq_zero_of_continuousAt_of_eventually_eq_pos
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

/-- The second cubic has the same fixed-sheet node signs because its
nodewise product with the first cubic is the positive sheet energy. -/
theorem sixNodeFixedSheetCubicSigns_right_of_left
    {lam : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H : ℝ}
    (hH : 0 < H)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + C H)
    (hP : SixNodeFixedSheetCubicSigns lam P) :
    SixNodeFixedSheetCubicSigns lam Q := by
  have hp := sixNode_product_at_nodes_of_fixedSheet hfixed
  rcases hP with ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | nlinarith [hp 0]
    | nlinarith [hp 1]
    | nlinarith [hp 2]
    | nlinarith [hp 3]
    | nlinarith [hp 4]
    | nlinarith [hp 5]

/-- A monic linear factor of a fixed-sheet cubic is one of its three gap
roots; the monic quadratic quotient is the product of the other two. -/
theorem exists_linearFactor_root_and_quadraticRoots_of_fixedSheetCubic
    {lam : Fin 6 → ℝ} {P G A : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3)
    (hsign : SixNodeFixedSheetCubicSigns lam P)
    (hG : G.IsMonicOfDegree 1)
    (hA : A.IsMonicOfDegree 2)
    (hfac : P = G * A) :
    ∃ r a₀ a₁ : ℝ,
      G = X - C r ∧ A = (X - C a₀) * (X - C a₁) ∧
        r ≠ a₀ ∧ r ≠ a₁ ∧ a₀ ≠ a₁ := by
  obtain ⟨x, hx, y, hy, z, hz, hPfactor, hAcase⟩ :=
    monicQuadraticFactor_of_fixedSheetCubic hord hP hsign hA hG (by
      calc
        P = G * A := hfac
        _ = A * G := mul_comm _ _)
  have hxy : x < y := hx.2.trans (hord.2.1.trans hy.1)
  have hyz : y < z := hy.2.trans (hord.2.2.2.1.trans hz.1)
  have hxz : x < z := hxy.trans hyz
  rcases hAcase with hAxy | hAxz | hAyz
  · have hGform : G = X - C z := by
      apply mul_left_cancel₀ hA.monic.ne_zero
      calc
        A * G = P := by rw [hfac]; ring
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = A * (X - C z) := by rw [hAxy]
    exact ⟨z, x, y, hGform, hAxy, ne_of_gt hxz,
      ne_of_gt hyz, ne_of_lt hxy⟩
  · have hGform : G = X - C y := by
      apply mul_left_cancel₀ hA.monic.ne_zero
      calc
        A * G = P := by rw [hfac]; ring
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = A * (X - C y) := by rw [hAxz]; ring
    exact ⟨y, x, z, hGform, hAxz, ne_of_gt hxy,
      ne_of_lt hyz, ne_of_lt hxz⟩
  · have hGform : G = X - C x := by
      apply mul_left_cancel₀ hA.monic.ne_zero
      calc
        A * G = P := by rw [hfac]; ring
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = A * (X - C x) := by rw [hAyz]; ring
    exact ⟨x, y, z, hGform, hAyz, ne_of_lt hxy,
      ne_of_lt hxz, ne_of_lt hyz⟩

/-- The linear-gcd split allocation proves the products
for an arbitrary pair core at the collision point. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_linearSplitAllocation
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {r a₀ a₁ b₀ b₁ : ℝ}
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
    (split : SixNodeLinearGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r a₀ a₁ b₀ b₁)
    (hPzero : sixNodeLinearGcdLeft (split.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeLinearGcdRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  obtain ⟨c⟩ :=
    nonempty_sixNodeSignedEndpointCanonicalReturnedNormalPairCore_of_twoFaceReturnCoreData
      hord.injective hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta d
  let W : ℝ → Fin 6 → ℝ := split.fixedFactorWeight lam gamma beta
  let rho : ℝ → ℝ := split.lowerRoot lam gamma beta
  let sigma : ℝ → ℝ := split.upperRoot lam gamma beta
  have hKbase := sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
    hord.injective hdet henergy hgb hbaseGamma hbaseBeta
  have hQgamma :
      (sixNodeLinearGcdRight (split.root 0)).eval (lam gamma) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed gamma
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hQbeta :
      (sixNodeLinearGcdRight (split.root 0)).eval (lam beta) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed beta
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using split.fixedFactorWeight_analyticAt
      hord.injective hgb hQgamma hQbeta
  have hWzero : W 0 = base := by
    exact split.fixedFactorWeight_zero_of_regular
      hord.injective hgb hdet henergy hfixed hKbase hQzero
  have hrootsCont := split.roots_continuousAt
    hord.injective hgb horder hQgamma hQbeta
  have hrhoCont : ContinuousAt rho 0 := by
    simpa only [rho] using hrootsCont.1
  have hsigmaCont : ContinuousAt sigma 0 := by
    simpa only [sigma] using hrootsCont.2
  have hrhoZero : rho 0 = lam gamma := by
    simpa only [rho] using split.lowerRoot_zero
      hord.injective hgb horder
  have hsigmaZero : sigma 0 = lam beta := by
    simpa only [sigma] using split.upperRoot_zero
      hord.injective hgb horder
  have hWSum (q : ℝ) : ∑ i : Fin 6, W q i = 1 := by
    exact sum_sixNodeFixedFactorWeight_eq_one hord.injective
      (sixNodeQuadraticGcdEndpointFactor_isMonicOfDegree lam gamma beta q
        (sixNodeLinearGcdRight (split.root q)))
      (sixNodeLinearGcdRight_isMonicOfDegree (split.root q))
  have hactual := split.eventually_allocationActualData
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
        change 0 < split.fixedFactorWeight lam gamma beta q gamma
        rw [hdata.endpoint_gamma]
        exact sq_pos_of_pos hq
      by_cases hib : i = beta
      · subst i
        change 0 < split.fixedFactorWeight lam gamma beta q beta
        rw [hdata.endpoint_beta]
        exact sq_pos_of_pos hq
      change 0 < split.fixedFactorWeight lam gamma beta q i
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
  have hlowerCoeffCont : ContinuousAt (fun q ↦
      c.lowerQ (lowerSource q)) 0 :=
    c.lowerQ_continuous.continuousAt.comp hlowerSourceCont
  have hupperCoeffCont : ContinuousAt (fun q ↦
      c.upperQ (upperSource q)) 0 :=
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
  have hlowerCorner :=
    linear_eq_zero_of_continuousAt_of_eventually_eq_pos
      (hlowerUnitCont.mul hlowerCoeffCont) hlowerRegularizedCont
        (hpairs.mono fun q hq hpos ↦ (hq hpos).1)
  have hupperCorner :=
    linear_eq_zero_of_continuousAt_of_eventually_eq_pos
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

/-- Explicit linear-gcd roots produce the analytic split allocation and
hence the products. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_explicitLinearGcdRoots
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ} {r a₀ a₁ b₀ b₁ : ℝ}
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
    (hGform : G = X - C r)
    (hAform : A = (X - C a₀) * (X - C a₁))
    (hBform : B = (X - C b₀) * (X - C b₁))
    (hra₀ : r ≠ a₀) (hra₁ : r ≠ a₁)
    (hrb₀ : r ≠ b₀) (hrb₁ : r ≠ b₁)
    (ha₀a₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀)
    (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀)
    (ha₁b₁ : a₁ ≠ b₁) (hb₀b₁ : b₀ ≠ b₁)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  let D := sixNodeNodalPolynomial lam
  let C₀ := threeStepWeightEnergy lam base
  have hC₀pos : 0 < C₀ :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hbaseFactor : D + C C₀ =
      (X - C r) ^ 2 * ((X - C a₀) * (X - C a₁)) *
        ((X - C b₀) * (X - C b₁)) := by
    calc
      D + C C₀ = sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
        simpa only [D, C₀] using hfixed.symm
      _ = (X - C r) ^ 2 * ((X - C a₀) * (X - C a₁)) *
          ((X - C b₀) * (X - C b₁)) := by
        rw [hPA, hQB, hGform, hAform, hBform]
        ring
  have hrootEval (x : ℝ)
      (hx : x = r ∨ x = a₀ ∨ x = a₁ ∨ x = b₀ ∨ x = b₁) :
      D.eval x = -C₀ := by
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hbaseFactor
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
        sub_self, zero_mul, mul_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] at he <;> linarith
  have hDr : D.eval r = -C₀ := hrootEval r (Or.inl rfl)
  have hDa₀ : D.eval a₀ = -C₀ := hrootEval a₀ (Or.inr (Or.inl rfl))
  have hDa₁ : D.eval a₁ = -C₀ :=
    hrootEval a₁ (Or.inr (Or.inr (Or.inl rfl)))
  have hDb₀ : D.eval b₀ = -C₀ :=
    hrootEval b₀ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hDb₁ : D.eval b₁ = -C₀ :=
    hrootEval b₁ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hGr : G.eval r = 0 := by rw [hGform]; simp
  obtain ⟨H, s, hHfactor, hHpos, hsA, hszero,
      hsstrict, hsslope, hssq⟩ :=
    exists_sixNode_quadraticCommonFactorRoot_positiveMorseCoordinate
      hfixed hC₀pos hPA hQB hGr
  have hsderiv : deriv s r ≠ 0 := by
    rw [hsstrict.hasDerivAt.deriv]
    exact hsslope
  have hDdera₀ : D.derivative.eval a₀ ≠ 0 := by
    have hDpoly : D = (X - C a₀) *
        (((X - C r) ^ 2 * (X - C a₁)) *
          ((X - C b₀) * (X - C b₁))) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C a₀) *
            (((X - C r) ^ 2 * (X - C a₁)) *
              ((X - C b₀) * (X - C b₁))) - C C₀ := by
          rw [hbaseFactor]
          ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hra₀.symm))
        (sub_ne_zero.mpr ha₀a₁))
      (mul_ne_zero (sub_ne_zero.mpr ha₀b₀)
        (sub_ne_zero.mpr ha₀b₁))
  have hDdera₁ : D.derivative.eval a₁ ≠ 0 := by
    have hDpoly : D = (X - C a₁) *
        (((X - C r) ^ 2 * (X - C a₀)) *
          ((X - C b₀) * (X - C b₁))) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C a₁) *
            (((X - C r) ^ 2 * (X - C a₀)) *
              ((X - C b₀) * (X - C b₁))) - C C₀ := by
          rw [hbaseFactor]
          ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hra₁.symm))
        (sub_ne_zero.mpr ha₀a₁.symm))
      (mul_ne_zero (sub_ne_zero.mpr ha₁b₀)
        (sub_ne_zero.mpr ha₁b₁))
  have hDderb₀ : D.derivative.eval b₀ ≠ 0 := by
    have hDpoly : D = (X - C b₀) *
        (((X - C r) ^ 2 * ((X - C a₀) * (X - C a₁))) *
          (X - C b₁)) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C b₀) *
            (((X - C r) ^ 2 * ((X - C a₀) * (X - C a₁))) *
              (X - C b₁)) - C C₀ := by
          rw [hbaseFactor]
          ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hrb₀.symm))
        (mul_ne_zero (sub_ne_zero.mpr ha₀b₀.symm)
          (sub_ne_zero.mpr ha₁b₀.symm)))
      (sub_ne_zero.mpr hb₀b₁)
  have hDderb₁ : D.derivative.eval b₁ ≠ 0 := by
    have hDpoly : D = (X - C b₁) *
        (((X - C r) ^ 2 * ((X - C a₀) * (X - C a₁))) *
          (X - C b₀)) - C C₀ := by
      calc
        D = (D + C C₀) - C C₀ := by ring
        _ = (X - C b₁) *
            (((X - C r) ^ 2 * ((X - C a₀) * (X - C a₁))) *
              (X - C b₀)) - C C₀ := by
          rw [hbaseFactor]
          ring
    rw [hDpoly]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self,
      zero_mul, add_zero, one_mul, eval_pow]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hrb₁.symm))
        (mul_ne_zero (sub_ne_zero.mpr ha₀b₁.symm)
          (sub_ne_zero.mpr ha₁b₁.symm)))
      (sub_ne_zero.mpr hb₀b₁.symm)
  obtain ⟨split⟩ := exists_sixNodeLinearGcdSplitRootData
    (sixNodeNodalPolynomial_isMonicOfDegree lam) hbaseFactor hDr
      hDa₀ hDa₁ hDb₀ hDb₁ hra₀ hra₁ hrb₀ hrb₁ ha₀a₁
        ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀b₁ hsA hszero hsderiv
          hssq hDdera₀ hDdera₁ hDderb₀ hDderb₁
  have hPzero : sixNodeLinearGcdLeft (split.root 0) =
      sixNodeCanonicalCubic lam base := by
    rw [split.left_zero]
    calc
      (X - C r) * (X - C a₀) * (X - C a₁) = G * A := by
        rw [hGform, hAform]
        ring
      _ = sixNodeCanonicalCubic lam base := hPA.symm
  have hQzero : sixNodeLinearGcdRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [split.right_zero]
    calc
      (X - C r) * (X - C b₀) * (X - C b₁) = G * B := by
        rw [hGform, hBform]
        ring
      _ = sixNodeCanonicalCubic lam
          (threeStepWeightMap lam base) := hQB.symm
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_linearSplitAllocation
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed split
          hPzero hQzero d

/-- ProductData at every proper linear-gcd two-face
collision, with all split roots constructed internally. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_linearGcd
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
    (hG : G.IsMonicOfDegree 1) (hA : A.IsMonicOfDegree 2)
    (hB : B.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hQsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :=
    sixNodeFixedSheetCubicSigns_right_of_left hH hfixed hPsign
  obtain ⟨r, a₀, a₁, hGform, hAform, hra₀, hra₁, ha₀a₁⟩ :=
    exists_linearFactor_root_and_quadraticRoots_of_fixedSheetCubic
      hord (sixNodeCanonicalCubic_isMonicOfDegree lam base)
        hPsign hG hA hPA
  obtain ⟨r', b₀, b₁, hGform', hBform, hr'b₀, hr'b₁, hb₀b₁⟩ :=
    exists_linearFactor_root_and_quadraticRoots_of_fixedSheetCubic
      hord (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam base)) hQsign hG hB hQB
  have hGr : G.eval r = 0 := by rw [hGform]; simp
  have hrr' : r = r' := by
    rw [hGform'] at hGr
    exact sub_eq_zero.mp (by simpa using hGr)
  subst r'
  have hAroot₀ : A.eval a₀ = 0 := by rw [hAform]; simp
  have hAroot₁ : A.eval a₁ = 0 := by rw [hAform]; simp
  have hBroot₀ : B.eval b₀ = 0 := by rw [hBform]; simp
  have hBroot₁ : B.eval b₁ = 0 := by rw [hBform]; simp
  have hcross {x y : ℝ} (hx : A.eval x = 0) (hy : B.eval y = 0) :
      x ≠ y := by
    intro hxy
    subst y
    rcases hcoprime with ⟨U, V, hbezout⟩
    have he := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hbezout
    simp only [eval_add, eval_mul, hx, hy, mul_zero, add_zero,
      eval_one] at he
    norm_num at he
  have ha₀b₀ : a₀ ≠ b₀ := hcross hAroot₀ hBroot₀
  have ha₀b₁ : a₀ ≠ b₁ := hcross hAroot₀ hBroot₁
  have ha₁b₀ : a₁ ≠ b₀ := hcross hAroot₁ hBroot₀
  have ha₁b₁ : a₁ ≠ b₁ := hcross hAroot₁ hBroot₁
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_explicitLinearGcdRoots
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hPA
          hQB hGform hAform hBform hra₀ hra₁ hr'b₀ hr'b₁ ha₀a₁
            ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀b₁ d

/-- The coprime stratum packaged in the same `ProductData` interface used by
the two collision strata. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_coprime
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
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
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  obtain ⟨c⟩ :=
    nonempty_sixNodeSignedEndpointCanonicalReturnedNormalPairCore_of_twoFaceReturnCoreData
      hord.injective hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta d
  have hproducts := transverseProduct_products_of_canonicalReturnedNormalPairCore
    hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
        hcoprime c
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  exact ⟨{
    lowerUnit := sixNodeExplicitUpperEndpointRecoveryUnit beta lam base
      (lam gamma) (lam beta)
    upperUnit := sixNodeExplicitLowerEndpointRecoveryUnit gamma lam base
      (lam gamma) (lam beta)
    lowerUnit_pos := sixNodeExplicitUpperEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    upperUnit_pos := sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
    lower_product := hproducts.1
    upper_product := hproducts.2 }⟩

/-- For unequal monic fixed-sheet cubics, the gcd trichotomy now supplies
ProductData for every concrete core. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_ne
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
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
    (hne : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
      (sixNodeCanonicalCubic_isMonicOfDegree lam base)
      (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam base)) hne with
    hcoprime | hlinear | hquadratic
  · exact
      nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_coprime
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed
            hcoprime d
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hcoprime⟩ := hlinear
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_linearGcd
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed
            hG hA hB hPA hQB hcoprime d
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hcoprime⟩ := hquadratic
    exact
      nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_quadraticGcd
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed
            hG hA hB hPA hQB hcoprime d

end

end ProofProject
