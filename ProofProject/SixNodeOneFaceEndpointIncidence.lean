module

public import ProofProject.SixNodeOneFaceMovingNormalJets
public import ProofProject.SixNodeSignedSourceReturnedNormal
public import ProofProject.SixNodeSignedEndpointMovingNormalDeletedFace

@[expose] public section


/-!
# Deleted-root incidence in the one-face chart

On the zero-amplitude face the deleted spectral node remains a recovered
root.  Vanishing of the moving normal at the opposite root therefore fixes
the two-block return exactly.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- If the deleted node is the upper recovered root, then on the zero
amplitude face a zero lower current normal has zero lower returned normal. -/
theorem eventually_sixNodeOneFaceReturnedLowerMovingNormal_eq_zero_on_zeroAmplitude
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hsigma : sigma = lam alpha) :
    ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot (v, 0) = 0 →
        sixNodeOneFaceReturnedLowerMovingNormal
          lam base alpha pivot (v, 0) = 0 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let embed : sixNodeOneFaceRetainedTangent alpha →
      SixNodeOneFaceWeightChartSpace alpha := fun v ↦ (v, 0)
  let lower := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let upper := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  have hembed0 : embed 0 = origin := rfl
  have hembed : ContinuousAt embed 0 := by fun_prop
  have hembedT : Tendsto embed (nhds 0) (nhds origin) := by
    simpa only [hembed0] using hembed.tendsto
  have hregular := hembedT.eventually
    (eventually_sixNodeOneFaceWeight_regular_denominators
      (alpha := alpha) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  obtain ⟨hlowerSmooth, hupperSmooth⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  obtain ⟨hlower0, hupper0⟩ :=
    sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK hrs
  have hlowerAlphaRaw : ∀ᶠ q in nhds origin, lower q < lam alpha := by
    have hbase : lower origin < lam alpha := by
      rw [show lower origin = rho by simpa only [lower, origin] using hlower0,
        ← hsigma]
      exact hrs
    exact hlowerSmooth.continuousAt (eventually_lt_nhds hbase)
  have hrootOrderRaw : ∀ᶠ q in nhds origin, lower q < upper q := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper origin - lower origin := by
      rw [show lower origin = rho by simpa only [lower, origin] using hlower0,
        show upper origin = sigma by simpa only [upper, origin] using hupper0]
      exact sub_pos.mpr hrs
    filter_upwards [hcont (eventually_gt_nhds hpos)] with q hq
    exact sub_pos.mp hq
  have hlowerAlpha := hembedT.eventually hlowerAlphaRaw
  have hrootOrder := hembedT.eventually hrootOrderRaw
  filter_upwards [hregular, hlowerAlpha, hrootOrder] with v hreg hla hord
  intro hnormal
  let q := embed v
  let w := sixNodeOneFaceWeight base alpha pivot q
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hwZero : w alpha = 0 := by
    simpa [w, q, embed] using
      sixNodeOneFaceWeight_alpha hbaseAlpha hap (v, (0 : ℝ))
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (X - C (lower q)) * (X - C (upper q)) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hord
  have halphaRoot : K.eval (lam alpha) = 0 := by
    have hrec := sixNode_explicit_recovery_identity_of_regular
      (w := w) hlam hreg.1 hreg.2.1 alpha
    rw [hwZero, zero_mul] at hrec
    have hc : threeStepWeightEnergy lam w *
        sixNodeNodalWeight lam alpha ≠ 0 :=
      mul_ne_zero hreg.2.1 (sixNode_nodalWeight_ne_zero hlam alpha)
    exact (mul_eq_zero.mp
      (by simpa [K, mul_assoc] using hrec.symm)).resolve_left hc
  have hupperEq : upper q = lam alpha := by
    have heval := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam alpha))
      hKroots
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at heval
    rw [halphaRoot] at heval
    have hmul : (lam alpha - lower q) * (lam alpha - upper q) = 0 := by
      simpa using heval.symm
    have hleft : lam alpha - lower q ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt hla)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hleft)).symm
  have hmass : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeOneFaceWeight hsum alpha pivot q
  have hnormal' :
      (sixNodeExplicitFactorNormal lam w).eval (lower q) = 0 := by
    simpa [q, w, lower,
      sixNodeOneFaceCurrentLowerMovingNormal] using hnormal
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hwZero
        hupperEq.symm (by simpa [K, hupperEq] using hKroots) hnormal'
  have hUdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  rw [affinePolynomial_eval_eq_coefficients hUdegree] at hnormal'
  change sixNodeActualWeightMovingLowerRootNormalReturn lam w = 0
  unfold sixNodeActualWeightMovingLowerRootNormalReturn
  rw [hreturn]
  simpa [sixNodeAffineCoefficientEval_apply,
    sixNodeExplicitFactorCoordinates,
    sixNodeExplicitFactorNormalCoefficients, q, w, lower,
    sixNodeOneFaceCurrentLowerRoot,
    sixNodeOneFaceCurrentQuadraticCoefficients] using hnormal'

/-- If the deleted node is the lower recovered root, then on the zero
amplitude face a zero upper current normal has zero upper returned normal. -/
theorem eventually_sixNodeOneFaceReturnedUpperMovingNormal_eq_zero_on_zeroAmplitude
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) (hrho : rho = lam alpha) :
    ∀ᶠ v : sixNodeOneFaceRetainedTangent alpha in nhds 0,
      sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot (v, 0) = 0 →
        sixNodeOneFaceReturnedUpperMovingNormal
          lam base alpha pivot (v, 0) = 0 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let embed : sixNodeOneFaceRetainedTangent alpha →
      SixNodeOneFaceWeightChartSpace alpha := fun v ↦ (v, 0)
  let lower := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let upper := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  have hembed0 : embed 0 = origin := rfl
  have hembed : ContinuousAt embed 0 := by fun_prop
  have hembedT : Tendsto embed (nhds 0) (nhds origin) := by
    simpa only [hembed0] using hembed.tendsto
  have hregular := hembedT.eventually
    (eventually_sixNodeOneFaceWeight_regular_denominators
      (alpha := alpha) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  obtain ⟨hlowerSmooth, hupperSmooth⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  obtain ⟨hlower0, hupper0⟩ :=
    sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK hrs
  have halphaUpperRaw : ∀ᶠ q in nhds origin, lam alpha < upper q := by
    have hbase : lam alpha < upper origin := by
      rw [← hrho,
        show upper origin = sigma by simpa only [upper, origin] using hupper0]
      exact hrs
    exact hupperSmooth.continuousAt (eventually_gt_nhds hbase)
  have hrootOrderRaw : ∀ᶠ q in nhds origin, lower q < upper q := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper origin - lower origin := by
      rw [show lower origin = rho by simpa only [lower, origin] using hlower0,
        show upper origin = sigma by simpa only [upper, origin] using hupper0]
      exact sub_pos.mpr hrs
    filter_upwards [hcont (eventually_gt_nhds hpos)] with q hq
    exact sub_pos.mp hq
  have halphaUpper := hembedT.eventually halphaUpperRaw
  have hrootOrder := hembedT.eventually hrootOrderRaw
  filter_upwards [hregular, halphaUpper, hrootOrder] with v hreg hau hord
  intro hnormal
  let q := embed v
  let w := sixNodeOneFaceWeight base alpha pivot q
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hwZero : w alpha = 0 := by
    simpa [w, q, embed] using
      sixNodeOneFaceWeight_alpha hbaseAlpha hap (v, (0 : ℝ))
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKroots : K =
      (X - C (lower q)) * (X - C (upper q)) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hord
  have halphaRoot : K.eval (lam alpha) = 0 := by
    have hrec := sixNode_explicit_recovery_identity_of_regular
      (w := w) hlam hreg.1 hreg.2.1 alpha
    rw [hwZero, zero_mul] at hrec
    have hc : threeStepWeightEnergy lam w *
        sixNodeNodalWeight lam alpha ≠ 0 :=
      mul_ne_zero hreg.2.1 (sixNode_nodalWeight_ne_zero hlam alpha)
    exact (mul_eq_zero.mp
      (by simpa [K, mul_assoc] using hrec.symm)).resolve_left hc
  have hlowerEq : lower q = lam alpha := by
    have heval := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam alpha))
      hKroots
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at heval
    rw [halphaRoot] at heval
    have hmul : (lam alpha - lower q) * (lam alpha - upper q) = 0 := by
      simpa using heval.symm
    have hright : lam alpha - upper q ≠ 0 :=
      sub_ne_zero.mpr (ne_of_lt hau)
    exact (sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right hright)).symm
  have hmass : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeOneFaceWeight hsum alpha pivot q
  have hnormal' :
      (sixNodeExplicitFactorNormal lam w).eval (upper q) = 0 := by
    simpa [q, w, upper,
      sixNodeOneFaceCurrentUpperMovingNormal] using hnormal
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hwZero
        hlowerEq.symm (by
          change K = (X - C (upper q)) * (X - C (lower q))
          rw [hKroots]
          ring) hnormal'
  have hUdegree : (sixNodeExplicitFactorNormal lam w).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  rw [affinePolynomial_eval_eq_coefficients hUdegree] at hnormal'
  change sixNodeActualWeightMovingUpperRootNormalReturn lam w = 0
  unfold sixNodeActualWeightMovingUpperRootNormalReturn
  rw [hreturn]
  simpa [sixNodeAffineCoefficientEval_apply,
    sixNodeExplicitFactorCoordinates,
    sixNodeExplicitFactorNormalCoefficients, q, w, upper,
    sixNodeOneFaceCurrentUpperRoot,
    sixNodeOneFaceCurrentQuadraticCoefficients] using hnormal'

end

end ProofProject
