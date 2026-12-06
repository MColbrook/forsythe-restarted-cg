module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnClosure

@[expose] public section


/-!
# Actual zero-normal corner jets for the signed six-node source

The collision-safe weight-space first-return theorem applies at every
nearby regular nonnegative fixed weight.  In a signed endpoint chart, the
derivative of the weight reconstruction preserves every coordinate which
is zero: retained coordinates stay positive locally, while an omitted
coordinate is a square and hence has zero derivative at its zero set.

Consequently, when both moving evaluations of the affine factor normal
vanish, the reconstructed weight is fixed and the complete first derivative
of each returned-minus-current moving normal vanishes.  This supplies the
corner-jet premise needed by smooth pair-square division without a
coprimality assumption.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

set_option maxHeartbeats 5000000

private theorem hasFDerivAt_affineMovingNormalDrift_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {g u : E → Fin 2 → ℝ} {rPlus dr : E → ℝ}
    (hg : DifferentiableAt ℝ g x) (hfg : fderiv ℝ g x = 0)
    (hu : DifferentiableAt ℝ u x)
    (hrPlus : DifferentiableAt ℝ rPlus x)
    (hdr : DifferentiableAt ℝ dr x)
    (hg0 : g x = 0) (hu0 : u x = 0) (hdr0 : dr x = 0) :
    HasFDerivAt (fun p ↦
      g p 1 * rPlus p + g p 0 + u p 1 * dr p)
      (0 : E →L[ℝ] ℝ) x := by
  have hgCoord (j : Fin 2) :
      HasFDerivAt (fun p ↦ g p j) (0 : E →L[ℝ] ℝ) x := by
    have hgj : DifferentiableAt ℝ (fun p ↦ g p j) x :=
      (differentiableAt_pi.mp hg) j
    have hgjF : fderiv ℝ (fun p ↦ g p j) x = 0 := by
      rw [fderiv_apply hg j, hfg]
      simp
    rw [← hgjF]
    exact hgj.hasFDerivAt
  have hfirst : HasFDerivAt ((fun p ↦ g p 1) * rPlus)
      (0 : E →L[ℝ] ℝ) x := by
    simpa [hg0] using (hgCoord 1).mul hrPlus.hasFDerivAt
  have hthird : HasFDerivAt ((fun p ↦ u p 1) * dr)
      (0 : E →L[ℝ] ℝ) x := by
    have hu1 : DifferentiableAt ℝ (fun p ↦ u p 1) x :=
      (differentiableAt_pi.mp hu) 1
    simpa [hu0, hdr0] using hu1.hasFDerivAt.mul hdr.hasFDerivAt
  change HasFDerivAt
    ((((fun p ↦ g p 1) * rPlus) + (fun p ↦ g p 0)) +
      ((fun p ↦ u p 1) * dr)) (0 : E →L[ℝ] ℝ) x
  simpa only [zero_add] using (hfirst.add (hgCoord 0)).add hthird

/-- In the ordinary signed weight chart, the two zero moving normals give
zero value and zero complete first jet for both returned-normal increments.
The assertion is local at the original two-face base, but the proof applies
the fixed-sheet first-return identity at each nearby zero-normal point. -/
theorem
    eventually_sixNodeSignedEndpointMovingNormalIncrement_cornerJets
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
    let lowerCurrent := sixNodeSignedEndpointCurrentLowerMovingNormal
      lam base gamma beta pivot
    let upperCurrent := sixNodeSignedEndpointCurrentUpperMovingNormal
      lam base gamma beta pivot
    let lowerIncrement :
        SixNodeSignedEndpointWeightChartSpace gamma beta → ℝ := fun p ↦
      sixNodeSignedEndpointReturnedLowerMovingNormal
            lam base gamma beta pivot p - lowerCurrent p
    let upperIncrement :
        SixNodeSignedEndpointWeightChartSpace gamma beta → ℝ := fun p ↦
      sixNodeSignedEndpointReturnedUpperMovingNormal
            lam base gamma beta pivot p - upperCurrent p
    ∀ᶠ p in nhds origin,
      lowerCurrent p = 0 → upperCurrent p = 0 →
        (lowerIncrement p = 0 ∧
            HasFDerivAt lowerIncrement
              (0 : SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ] ℝ) p) ∧
          (upperIncrement p = 0 ∧
            HasFDerivAt upperIncrement
              (0 : SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ] ℝ) p) := by
  dsimp only
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W : Chart → Fin 6 → ℝ :=
    sixNodeSignedEndpointWeight base gamma beta pivot
  let WR : Chart → Fin 6 → ℝ := fun p ↦ threeStepWeightReturn lam (W p)
  let Kc : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitRecoveredQuadraticCoefficients lam (W p)
  let KcPlus : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitRecoveredQuadraticCoefficients lam (WR p)
  let Uc : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (W p)
  let UcPlus : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (WR p)
  let G : Chart → Fin 2 → ℝ := fun p ↦ UcPlus p - Uc p
  let lower := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot
  let upper := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot
  let lowerPlus := sixNodeSignedEndpointReturnedLowerRoot
    lam base gamma beta pivot
  let upperPlus := sixNodeSignedEndpointReturnedUpperRoot
    lam base gamma beta pivot
  let dLower : Chart → ℝ := fun p ↦ lowerPlus p - lower p
  let dUpper : Chart → ℝ := fun p ↦ upperPlus p - upper p
  let lowerCurrent := sixNodeSignedEndpointCurrentLowerMovingNormal
    lam base gamma beta pivot
  let upperCurrent := sixNodeSignedEndpointCurrentUpperMovingNormal
    lam base gamma beta pivot
  let lowerIncrement : Chart → ℝ := fun p ↦
    sixNodeSignedEndpointReturnedLowerMovingNormal
          lam base gamma beta pivot p - lowerCurrent p
  let upperIncrement : Chart → ℝ := fun p ↦
    sixNodeSignedEndpointReturnedUpperMovingNormal
          lam base gamma beta pivot p - upperCurrent p
  have hWDiff : Differentiable ℝ W :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower origin :=
    contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hupperSmooth : ContDiffAt ℝ ⊤ upper origin :=
    contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  obtain ⟨hcoeff0, hcoeff1⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hlower0 : lower origin = lam gamma := by
    exact sixNodeLowerRootOfCoefficients_eq hcoeff0 hcoeff1 horder
  have hupper0 : upper origin = lam beta := by
    exact sixNodeUpperRootOfCoefficients_eq hcoeff0 hcoeff1 horder
  have hrootOrder : ∀ᶠ p in nhds origin, lower p < upper p := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper origin - lower origin := by
      rw [hupper0, hlower0]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hretainedPositive : ∀ᶠ p in nhds origin,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W p i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hig : i = gamma
    · exact Filter.Eventually.of_forall fun _ hi ↦ False.elim (hi hig)
    by_cases hib : i = beta
    · exact Filter.Eventually.of_forall fun _ _ hi ↦ False.elim (hi hib)
    have hi : ContinuousAt (fun p ↦ W p i) origin := by
      exact ((contDiff_apply ℝ (fun _ ↦ ℝ) i).comp
        (contDiff_sixNodeSignedEndpointWeight
          base gamma beta pivot)).continuous.continuousAt
    have hi0 : W origin i = base i := by
      simp [W, origin]
    have ht : Tendsto (fun p ↦ W p i) (nhds origin)
        (nhds (base i)) := by
      simpa only [hi0] using hi.tendsto
    filter_upwards [ht.eventually
      (eventually_gt_nhds (hbaseRetained i hig hib))] with p hp
    exact fun _ _ ↦ hp
  filter_upwards [hregular, hrootOrder, hretainedPositive] with p hreg hord hret
  intro hlowerNormal hupperNormal
  let w := W p
  let U := sixNodeExplicitFactorNormal lam w
  have hUdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUlower : U.eval (lower p) = 0 := by
    simpa [U, w, W, lower, lowerCurrent,
      sixNodeSignedEndpointCurrentLowerMovingNormal] using hlowerNormal
  have hUupper : U.eval (upper p) = 0 := by
    simpa [U, w, W, upper, upperCurrent,
      sixNodeSignedEndpointCurrentUpperMovingNormal] using hupperNormal
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hUdegree (ne_of_lt hord) hUlower hUupper
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hwNonneg : ∀ i, 0 ≤ w i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [show w gamma = p.2.1 ^ 2 by
        simpa [w, W] using sixNodeSignedEndpointWeight_gamma
          hbaseGamma hgb hgp p]
      exact sq_nonneg _
    by_cases hib : i = beta
    · subst i
      rw [show w beta = p.2.2 ^ 2 by
        simpa [w, W] using sixNodeSignedEndpointWeight_beta
          hbaseBeta hgb hbp p]
      exact sq_nonneg _
    exact (hret i hig hib).le
  have henergyPos : 0 < threeStepWeightEnergy lam w := by
    have hn : 0 ≤ threeStepWeightEnergy lam w := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hwNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne hn hreg.2.1.symm
  have hnextNonneg : ∀ i, 0 ≤ threeStepWeightMap lam w i :=
    fun i ↦ threeStepWeightMap_nonneg hwNonneg i
  have henergyNextPos :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam w) := by
    have hn : 0 ≤
        threeStepWeightEnergy lam (threeStepWeightMap lam w) := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hnextNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne hn hreg.2.2.2.symm
  have hWAt : DifferentiableAt ℝ W p := hWDiff p
  have hUcWeight : DifferentiableAt ℝ
      (sixNodeExplicitFactorNormalCoefficients lam) w := by
    rw [differentiableAt_pi]
    intro j
    exact (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hreg.1 hreg.2.1 hreg.2.2.1 j).differentiableAt (by simp)
  have hReturnWeight : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam hreg.1 hreg.2.1
      hreg.2.2.1 hreg.2.2.2).differentiableAt (by simp)
  let weightG : (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun v ↦
    sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam v) -
      sixNodeExplicitFactorNormalCoefficients lam v
  have hweightGDiff : DifferentiableAt ℝ weightG w := by
    have houter : DifferentiableAt ℝ
        (sixNodeExplicitFactorNormalCoefficients lam)
        (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact hUcWeight
    exact (houter.comp w hReturnWeight).sub hUcWeight
  have hGDiff : DifferentiableAt ℝ G p := by
    simpa only [G, UcPlus, Uc, WR, W, weightG, Function.comp_def] using
      hweightGDiff.comp p hWAt
  have hGDeriv : fderiv ℝ G p = 0 := by
    have hcomp := fderiv_comp p hweightGDiff hWAt
    change fderiv ℝ G p = 0
    rw [show G = weightG ∘ W by rfl, hcomp]
    apply ContinuousLinearMap.ext
    intro dp
    let z := (fderiv ℝ W p) dp
    have hzsum : ∑ i : Fin 6, z i = 0 := by
      have hcoordDiff (i : Fin 6) : DifferentiableAt ℝ
          (fun q ↦ W q i) p := by
        change DifferentiableAt ℝ
          ((fun v : Fin 6 → ℝ ↦ v i) ∘ W) p
        exact (differentiableAt_apply i _).comp p hWAt
      have hsumDerivative :
          fderiv ℝ (fun q ↦ ∑ i : Fin 6, W q i) p = 0 := by
        have heq : (fun q ↦ ∑ i : Fin 6, W q i) =
            (fun _ : Chart ↦ (1 : ℝ)) := by
          funext q
          exact sum_sixNodeSignedEndpointWeight
            hsum gamma beta pivot q
        rw [heq]
        simp
      have hsumMaps :
          (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) p) = 0 := by
        rw [← fderiv_fun_sum (u := (Finset.univ : Finset (Fin 6)))
          (fun i _ ↦ hcoordDiff i)]
        simpa only [Finset.sum_apply] using hsumDerivative
      calc
        ∑ i : Fin 6, z i =
            ∑ i : Fin 6, (fderiv ℝ (fun q ↦ W q i) p) dp := by
          apply Finset.sum_congr rfl
          intro i _
          have happ := congrArg (fun L ↦ L dp) (fderiv_apply hWAt i)
          have happ' : ((fderiv ℝ W p) dp) i =
              (fderiv ℝ (fun q ↦ W q i) p) dp := by
            simpa only [ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.proj_apply] using happ.symm
          simpa only [z] using happ'
        _ = (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) p) dp := by
          simp
        _ = 0 := by rw [hsumMaps]; simp
    have hzeroTangent : ∀ i, w i = 0 → z i = 0 := by
      intro i hi
      by_cases hig : i = gamma
      · subst i
        have hmin : IsLocalMin (fun q ↦ W q gamma) p := by
          filter_upwards [] with q
          rw [show W p gamma = 0 by simpa [w] using hi]
          rw [show W q gamma = q.2.1 ^ 2 by
            simpa [W] using sixNodeSignedEndpointWeight_gamma
              hbaseGamma hgb hgp q]
          exact sq_nonneg _
        have hscalar := hmin.fderiv_eq_zero
        have happ := congrArg (fun L ↦ L dp) (fderiv_apply hWAt gamma)
        rw [hscalar] at happ
        have happ' : ((fderiv ℝ W p) dp) gamma = 0 := by
          simpa only [ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, zero_apply] using happ.symm
        simpa only [z] using happ'
      by_cases hib : i = beta
      · subst i
        have hmin : IsLocalMin (fun q ↦ W q beta) p := by
          filter_upwards [] with q
          rw [show W p beta = 0 by simpa [w] using hi]
          rw [show W q beta = q.2.2 ^ 2 by
            simpa [W] using sixNodeSignedEndpointWeight_beta
              hbaseBeta hgb hbp q]
          exact sq_nonneg _
        have hscalar := hmin.fderiv_eq_zero
        have happ := congrArg (fun L ↦ L dp) (fderiv_apply hWAt beta)
        rw [hscalar] at happ
        have happ' : ((fderiv ℝ W p) dp) beta = 0 := by
          simpa only [ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, zero_apply] using happ.symm
        simpa only [z] using happ'
      exact False.elim ((hret i hig hib).ne' hi)
    have hz :=
      sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero_of_regular_nonnegativeFixedSheet
        (z := z) hlam hwNonneg hzeroTangent hmass hzsum hreg.1
          henergyPos hreg.2.2.1 henergyNextPos hfixedW
    simpa only [ContinuousLinearMap.comp_apply, weightG, z, zero_apply] using hz
  have hUcDiff : DifferentiableAt ℝ Uc p := by
    simpa only [Uc, W, Function.comp_def] using hUcWeight.comp p hWAt
  have hWRDiff : DifferentiableAt ℝ WR p := by
    simpa only [WR, Function.comp_def] using hReturnWeight.comp p hWAt
  have hKcWeight : DifferentiableAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [differentiableAt_pi]
    intro j
    exact (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hreg.1 hreg.2.1 j).differentiableAt (by simp)
  have hKcDiff : DifferentiableAt ℝ Kc p := by
    simpa only [Kc, W, Function.comp_def] using hKcWeight.comp p hWAt
  have hKcPlusDiff : DifferentiableAt ℝ KcPlus p := by
    have houter : DifferentiableAt ℝ
        (sixNodeExplicitRecoveredQuadraticCoefficients lam) (WR p) := by
      rw [show WR p = w by simpa [WR, w] using hreturn]
      exact hKcWeight
    simpa only [KcPlus, Function.comp_def] using houter.comp p hWRDiff
  have hdisc : sixNodeQuadraticDiscriminant (Kc p) ≠ 0 := by
    intro hzero
    change sixNodeLowerRootOfCoefficients (Kc p) <
      sixNodeUpperRootOfCoefficients (Kc p) at hord
    unfold sixNodeLowerRootOfCoefficients
      sixNodeUpperRootOfCoefficients at hord
    rw [hzero, Real.sqrt_zero] at hord
    linarith
  have hlowerDiff : DifferentiableAt ℝ lower p := by
    change DifferentiableAt ℝ (sixNodeLowerRootOfCoefficients ∘ Kc) p
    exact ((contDiffAt_sixNodeLowerRootOfCoefficients hdisc).differentiableAt
      (by simp)).comp p hKcDiff
  have hupperDiff : DifferentiableAt ℝ upper p := by
    change DifferentiableAt ℝ (sixNodeUpperRootOfCoefficients ∘ Kc) p
    exact ((contDiffAt_sixNodeUpperRootOfCoefficients hdisc).differentiableAt
      (by simp)).comp p hKcDiff
  have hlowerPlusDiff : DifferentiableAt ℝ lowerPlus p := by
    have hdiscPlus : sixNodeQuadraticDiscriminant (KcPlus p) ≠ 0 := by
      rw [show KcPlus p = Kc p by
        simp only [KcPlus, Kc, WR, w, hreturn]]
      exact hdisc
    change DifferentiableAt ℝ (sixNodeLowerRootOfCoefficients ∘ KcPlus) p
    exact ((contDiffAt_sixNodeLowerRootOfCoefficients
      hdiscPlus).differentiableAt (by simp)).comp p hKcPlusDiff
  have hupperPlusDiff : DifferentiableAt ℝ upperPlus p := by
    have hdiscPlus : sixNodeQuadraticDiscriminant (KcPlus p) ≠ 0 := by
      rw [show KcPlus p = Kc p by
        simp only [KcPlus, Kc, WR, w, hreturn]]
      exact hdisc
    change DifferentiableAt ℝ (sixNodeUpperRootOfCoefficients ∘ KcPlus) p
    exact ((contDiffAt_sixNodeUpperRootOfCoefficients
      hdiscPlus).differentiableAt (by simp)).comp p hKcPlusDiff
  have hdLowerDiff : DifferentiableAt ℝ dLower p :=
    hlowerPlusDiff.sub hlowerDiff
  have hdUpperDiff : DifferentiableAt ℝ dUpper p :=
    hupperPlusDiff.sub hupperDiff
  have hG0 : G p = 0 := by
    simp only [G, UcPlus, Uc, WR, W, w, hreturn, sub_self]
  have hUc0 : Uc p = 0 := by
    funext j
    have hc := congrArg (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ)) hUzero
    simpa [U, Uc, w, sixNodeExplicitFactorNormalCoefficients] using hc
  have hdLower0 : dLower p = 0 := by
    simp [dLower, lowerPlus, lower, KcPlus, Kc, WR, W, w, hreturn,
      sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
  have hdUpper0 : dUpper p = 0 := by
    simp [dUpper, upperPlus, upper, KcPlus, Kc, WR, W, w, hreturn,
      sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
  have hlowerAlgebra : HasFDerivAt (fun q ↦
      G q 1 * lowerPlus q + G q 0 + Uc q 1 * dLower q) 0 p :=
    hasFDerivAt_affineMovingNormalDrift_zero hGDiff hGDeriv hUcDiff
      hlowerPlusDiff hdLowerDiff hG0 hUc0 hdLower0
  have hupperAlgebra : HasFDerivAt (fun q ↦
      G q 1 * upperPlus q + G q 0 + Uc q 1 * dUpper q) 0 p :=
    hasFDerivAt_affineMovingNormalDrift_zero hGDiff hGDeriv hUcDiff
      hupperPlusDiff hdUpperDiff hG0 hUc0 hdUpper0
  have hregularAt : ∀ᶠ q in nhds p,
      (finiteMomentGram 3 lam (W q)).det ≠ 0 ∧
      threeStepWeightEnergy lam (W q) ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam (W q))).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam (W q)) ≠ 0 := by
    have hWT : Tendsto W (nhds p) (nhds w) := by
      simpa [w] using hWAt.continuousAt.tendsto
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
  have hlowerLocal : lowerIncrement =ᶠ[nhds p] (fun q ↦
      G q 1 * lowerPlus q + G q 0 + Uc q 1 * dLower q) := by
    filter_upwards [hregularAt] with q hq
    have hdegree :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    unfold lowerIncrement lowerCurrent
    unfold sixNodeSignedEndpointReturnedLowerMovingNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
      sixNodeActualWeightMovingLowerRootNormalReturn
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp only [sixNodeAffineCoefficientEval_apply]
    simp only [G, UcPlus, Uc, WR, W, lowerPlus, lower, dLower,
      Pi.sub_apply, sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients]
    norm_num
    ring
  have hupperLocal : upperIncrement =ᶠ[nhds p] (fun q ↦
      G q 1 * upperPlus q + G q 0 + Uc q 1 * dUpper q) := by
    filter_upwards [hregularAt] with q hq
    have hdegree :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    unfold upperIncrement upperCurrent
    unfold sixNodeSignedEndpointReturnedUpperMovingNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
      sixNodeActualWeightMovingUpperRootNormalReturn
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp only [sixNodeAffineCoefficientEval_apply]
    simp only [G, UcPlus, Uc, WR, W, upperPlus, upper, dUpper,
      Pi.sub_apply, sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients]
    norm_num
    ring
  have hlowerHas : HasFDerivAt lowerIncrement 0 p :=
    hlowerAlgebra.congr_of_eventuallyEq hlowerLocal
  have hupperHas : HasFDerivAt upperIncrement 0 p :=
    hupperAlgebra.congr_of_eventuallyEq hupperLocal
  have hlowerValue : lowerIncrement p = 0 := by
    rw [hlowerLocal.eq_of_nhds]
    simp [hG0, hUc0]
  have hupperValue : upperIncrement p = 0 := by
    rw [hupperLocal.eq_of_nhds]
    simp [hG0, hUc0]
  exact ⟨⟨hlowerValue, hlowerHas⟩, ⟨hupperValue, hupperHas⟩⟩

/-- The preceding collision-safe corner jets in the two reflected raw
orders. -/
theorem
    eventually_sixNodeSignedEndpointRawReturnedNormalIncrement_cornerJets
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    (∀ᶠ p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        in nhds 0,
      sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p = 0 →
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p = 0 →
          (sixNodeSignedEndpointLowerRawReturnedNormal
                lam base gamma beta pivot p -
              sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p = 0) ∧
            fderiv ℝ
              (fun q :
                  (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
                sixNodeSignedEndpointLowerRawReturnedNormal
                      lam base gamma beta pivot q -
                  sixNodeSignedEndpointLowerRawPrimaryNormal
                      lam base gamma beta pivot q) p = 0) ∧
      (∀ᶠ p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
          in nhds 0,
        sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p = 0 →
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p = 0 →
            (sixNodeSignedEndpointUpperRawReturnedNormal
                  lam base gamma beta pivot p -
                sixNodeSignedEndpointUpperRawPrimaryNormal
                  lam base gamma beta pivot p = 0) ∧
              fderiv ℝ
                (fun q :
                    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
                  sixNodeSignedEndpointUpperRawReturnedNormal
                        lam base gamma beta pivot q -
                    sixNodeSignedEndpointUpperRawPrimaryNormal
                        lam base gamma beta pivot q) p = 0) := by
  have hstandard :=
    eventually_sixNodeSignedEndpointMovingNormalIncrement_cornerJets
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext
  dsimp only at hstandard
  let lowerPack :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  let upperPack :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) →
        SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointUpperRawColonPack
  have hlowerPackDiff : Differentiable ℝ lowerPack := by
    change Differentiable ℝ (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
      (p.1.1, (p.1.2, p.2)))
    fun_prop
  have hupperPackDiff : Differentiable ℝ upperPack := by
    change Differentiable ℝ (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
      (p.1.1, (p.2, p.1.2)))
    fun_prop
  have hlowerPackT : Tendsto lowerPack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have ht := (hlowerPackDiff 0).continuousAt.tendsto
    simpa [lowerPack, sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointWeightChartOrigin] using ht
  have hupperPackT : Tendsto upperPack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have ht := (hupperPackDiff 0).continuousAt.tendsto
    simpa [upperPack, sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointWeightChartOrigin] using ht
  constructor
  · have hpull := hlowerPackT.eventually hstandard
    filter_upwards [hpull] with p hp
    intro hopposite hprimary
    have hj := hp
      (by simpa [lowerPack, sixNodeSignedEndpointLowerRawPrimaryNormal,
        sixNodeSignedEndpointLowerRawColonPack] using hprimary)
      (by simpa [lowerPack, sixNodeSignedEndpointLowerRawOppositeNormal,
        sixNodeSignedEndpointLowerRawColonPack] using hopposite)
    refine ⟨?_, ?_⟩
    · simpa [lowerPack, sixNodeSignedEndpointLowerRawReturnedNormal,
        sixNodeSignedEndpointLowerRawPrimaryNormal,
        sixNodeSignedEndpointLowerRawColonPack] using hj.1.1
    · have hcomp := hj.1.2.comp p (hlowerPackDiff p).hasFDerivAt
      exact hcomp.fderiv
  · have hpull := hupperPackT.eventually hstandard
    filter_upwards [hpull] with p hp
    intro hopposite hprimary
    have hj := hp
      (by simpa [upperPack, sixNodeSignedEndpointUpperRawOppositeNormal,
        sixNodeSignedEndpointUpperRawColonPack] using hopposite)
      (by simpa [upperPack, sixNodeSignedEndpointUpperRawPrimaryNormal,
        sixNodeSignedEndpointUpperRawColonPack] using hprimary)
    refine ⟨?_, ?_⟩
    · simpa [upperPack, sixNodeSignedEndpointUpperRawReturnedNormal,
        sixNodeSignedEndpointUpperRawPrimaryNormal,
        sixNodeSignedEndpointUpperRawColonPack] using hj.2.1
    · have hcomp := hj.2.2.comp p (hupperPackDiff p).hasFDerivAt
      exact hcomp.fderiv

end

end ProofProject
