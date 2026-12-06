module

public import ProofProject.SixNodeOneFaceMovingNormalSampling

@[expose] public section


/-!
# Collision-safe jets in the one-face signed chart

The current and returned moving normals remain analytic at a regular
one-loss fixed state, independently of coprimality of the two cubic factors.
This module gives their common zero value, signed-amplitude symmetry, and
the complete zero first jet of `returned - current`. These are the analytic
inputs for the remaining one-face normal-crossing division.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

def sixNodeOneFaceReturnedQuadraticCoefficients
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : Fin 2 → ℝ :=
  sixNodeExplicitRecoveredQuadraticCoefficients lam
    (threeStepWeightReturn lam
      (sixNodeOneFaceWeight base alpha pivot p))

def sixNodeOneFaceReturnedLowerRoot
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeOneFaceReturnedQuadraticCoefficients
      lam base alpha pivot p)

def sixNodeOneFaceReturnedUpperRoot
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeOneFaceReturnedQuadraticCoefficients
      lam base alpha pivot p)

/-- First derivative of the one-face signed weight reconstruction at the
zero section.  The signed amplitude has no first-order contribution. -/
def sixNodeOneFaceWeightFDeriv (alpha : Fin 6) :
    SixNodeOneFaceWeightChartSpace alpha →L[ℝ] (Fin 6 → ℝ) :=
  (sixNodeOneFaceRetainedTangent alpha).subtypeL.comp
    (ContinuousLinearMap.fst ℝ (sixNodeOneFaceRetainedTangent alpha) ℝ)

@[simp]
theorem sixNodeOneFaceWeightFDeriv_apply
    (alpha : Fin 6) (p : SixNodeOneFaceWeightChartSpace alpha) :
    sixNodeOneFaceWeightFDeriv alpha p = p.1.1 :=
  rfl

/-- Exact first jet of the one-face signed reconstruction at the zero
section. -/
theorem hasFDerivAt_sixNodeOneFaceWeight_origin
    (base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    HasFDerivAt
      (sixNodeOneFaceWeight base alpha pivot)
      (sixNodeOneFaceWeightFDeriv alpha)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let retainedCoord : Source →L[ℝ]
      sixNodeOneFaceRetainedTangent alpha :=
    ContinuousLinearMap.fst ℝ (sixNodeOneFaceRetainedTangent alpha) ℝ
  let xCoord : Source →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (sixNodeOneFaceRetainedTangent alpha) ℝ
  have hx : HasFDerivAt (fun p : Source ↦ p.2) xCoord 0 := by
    change HasFDerivAt (xCoord : Source → ℝ) xCoord 0
    exact xCoord.hasFDerivAt
  have hx2 : HasFDerivAt (fun p : Source ↦ p.2 ^ 2)
      (0 : Source →L[ℝ] ℝ) 0 := by
    simpa using hx.pow 2
  have hsingleAlpha : HasFDerivAt
      (fun p : Source ↦ Pi.single alpha (p.2 ^ 2))
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) 0 := by
    simpa using
      (ContinuousLinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ) alpha).hasFDerivAt.comp
        0 hx2
  have hsinglePivot : HasFDerivAt
      (fun p : Source ↦ Pi.single pivot (p.2 ^ 2))
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) 0 := by
    simpa using
      (ContinuousLinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ) pivot).hasFDerivAt.comp
        0 hx2
  have hbase : HasFDerivAt (fun _ : Source ↦ base)
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) 0 :=
    hasFDerivAt_const (E := Source) base 0
  have hv : HasFDerivAt
      (fun p : Source ↦ (p.1 : Fin 6 → ℝ))
      (sixNodeOneFaceWeightFDeriv alpha) 0 := by
    exact (sixNodeOneFaceRetainedTangent alpha).subtypeL.hasFDerivAt.comp
      0 retainedCoord.hasFDerivAt
  change HasFDerivAt
    (fun p : Source ↦ base + (p.1 : Fin 6 → ℝ) +
      Pi.single alpha (p.2 ^ 2) - Pi.single pivot (p.2 ^ 2))
    (sixNodeOneFaceWeightFDeriv alpha) 0
  simpa [sixNodeOneFaceWeightChartOrigin] using
    ((hbase.add hv).add hsingleAlpha).sub hsinglePivot

/-- The complete first derivative of returned-minus-current affine-normal
coefficients vanishes after pullback to the one-face signed chart.  This is
the collision-safe ambient first jet; it does not use a factor-chart
inverse. -/
theorem fderiv_sixNodeOneFaceFactorNormalReturnIncrement_eq_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    fderiv ℝ (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam
            (sixNodeOneFaceWeight base alpha pivot p)) -
        sixNodeExplicitFactorNormalCoefficients lam
          (sixNodeOneFaceWeight base alpha pivot p))
      (sixNodeOneFaceWeightChartOrigin alpha) = 0 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  let R := threeStepWeightReturn lam
  let UC := sixNodeExplicitFactorNormalCoefficients lam
  let G : (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun w ↦
    UC (R w) - UC w
  have hbaseNonneg : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hi : i = alpha
    · simpa [hi, hbaseAlpha]
    · exact (hbaseRetained i hi).le
  have henergyPos : 0 < threeStepWeightEnergy lam base := by
    have henergyNonneg : 0 ≤ threeStepWeightEnergy lam base := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hbaseNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne henergyNonneg henergy.symm
  have hnextNonneg : ∀ i, 0 ≤ threeStepWeightMap lam base i :=
    fun i ↦ threeStepWeightMap_nonneg hbaseNonneg i
  have henergyNextPos :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base) := by
    have henergyNextNonneg :
        0 ≤ threeStepWeightEnergy lam (threeStepWeightMap lam base) := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hnextNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne henergyNextNonneg henergyNext.symm
  have hreturn : R base = base := by
    simpa only [R] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have hW : HasFDerivAt W (sixNodeOneFaceWeightFDeriv alpha) origin := by
    simpa only [W, origin] using
      hasFDerivAt_sixNodeOneFaceWeight_origin base alpha pivot
  have hR : DifferentiableAt ℝ R base :=
    (contDiffAt_threeStepWeightReturn lam hdet henergy hdetNext
      henergyNext).differentiableAt (by simp [R])
  have hUC : DifferentiableAt ℝ UC base := by
    rw [differentiableAt_pi]
    intro j
    exact (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j).differentiableAt (by simp [UC])
  have hUCR : DifferentiableAt ℝ (UC ∘ R) base := by
    have houter : DifferentiableAt ℝ UC (R base) := by
      rw [hreturn]
      exact hUC
    exact houter.comp base hR
  have hG : DifferentiableAt ℝ G base := hUCR.sub hUC
  have hGAt : DifferentiableAt ℝ G (W origin) := by
    simpa [W, origin] using hG
  have hcomp := fderiv_comp origin hGAt hW.differentiableAt
  change fderiv ℝ (G ∘ W) origin = 0
  rw [hcomp, hW.fderiv]
  apply ContinuousLinearMap.ext
  intro dp
  have hzsum : ∑ i : Fin 6, dp.1.1 i = 0 := dp.1.2.1
  have hzzero : dp.1.1 alpha = 0 := dp.1.2.2
  have hzero :=
    sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero_of_regular_oneZeroFixedSheet
      (z := dp.1.1) hlam hbaseAlpha hbaseRetained hzzero hsum hzsum
        hdet henergyPos hdetNext henergyNextPos hfixed
  simp only [ContinuousLinearMap.comp_apply,
    sixNodeOneFaceWeightFDeriv_apply, zero_apply]
  rw [show W origin = base by simp [W, origin]]
  simpa only [G, R, UC] using hzero

theorem sixNodeOneFace_currentRoots_origin_eq
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
          (sixNodeOneFaceWeightChartOrigin alpha) = rho ∧
      sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
          (sixNodeOneFaceWeightChartOrigin alpha) = sigma := by
  have hcoeff0 : sixNodeOneFaceCurrentQuadraticCoefficients
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) 0 =
        rho * sigma := by
    simp only [sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients,
      sixNodeOneFaceWeight_origin]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hcoeff1 : sixNodeOneFaceCurrentQuadraticCoefficients
      lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) 1 =
        -(rho + sigma) := by
    simp only [sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients,
      sixNodeOneFaceWeight_origin]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  exact ⟨sixNodeLowerRootOfCoefficients_eq hcoeff0 hcoeff1 hrs,
    sixNodeUpperRootOfCoefficients_eq hcoeff0 hcoeff1 hrs⟩

theorem analyticAt_sixNodeOneFaceCurrentQuadraticCoefficients
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    AnalyticAt ℝ
      (sixNodeOneFaceCurrentQuadraticCoefficients
        lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  have houter := analyticAt_sixNodeExplicitRecoveredQuadraticCoefficients
    hlam hdet henergy
  have houterAt : AnalyticAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) (W origin) := by
    simpa [W, origin] using houter
  change AnalyticAt ℝ
    (fun p ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam (W p))
      origin
  exact houterAt.comp hW

theorem analyticAt_sixNodeOneFaceCurrentRoots
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    AnalyticAt ℝ
        (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      AnalyticAt ℝ
        (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let coeff := sixNodeOneFaceCurrentQuadraticCoefficients
    lam base alpha pivot
  have hcoeff : AnalyticAt ℝ coeff origin :=
    analyticAt_sixNodeOneFaceCurrentQuadraticCoefficients
      hlam hdet henergy
  have hroots := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK hrs
  have hcoeff0 : coeff origin 0 = rho * sigma := by
    dsimp only [coeff, sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_origin]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hcoeff1 : coeff origin 1 = -(rho + sigma) := by
    dsimp only [coeff, sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_origin]
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : 0 < sixNodeQuadraticDiscriminant (coeff origin) := by
    rw [sixNodeQuadraticDiscriminant, hcoeff0, hcoeff1]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hrs)]
  exact ⟨(analyticAt_sixNodeLowerRootOfCoefficients hdisc).comp hcoeff,
    (analyticAt_sixNodeUpperRootOfCoefficients hdisc).comp hcoeff⟩

theorem analyticAt_sixNodeOneFaceReturnedQuadraticCoefficients
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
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
          C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (sixNodeOneFaceReturnedQuadraticCoefficients
        lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  let R := fun p ↦ threeStepWeightReturn lam (W p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  have hreturnWeight : AnalyticAt ℝ R origin := by
    have houter := analyticAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext
    have houterAt : AnalyticAt ℝ (threeStepWeightReturn lam)
        (W origin) := by
      simpa [W, origin] using houter
    exact houterAt.comp hW
  have hreturn0 : R origin = base := by
    simpa [R, W, origin] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have houter := analyticAt_sixNodeExplicitRecoveredQuadraticCoefficients
    hlam hdet henergy
  have houterAt : AnalyticAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) (R origin) := by
    rw [hreturn0]
    exact houter
  change AnalyticAt ℝ
    (fun p ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam (R p))
      origin
  exact houterAt.comp hreturnWeight

theorem analyticAt_sixNodeOneFaceReturnedRoots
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
    (hrs : rho < sigma) :
    AnalyticAt ℝ
        (sixNodeOneFaceReturnedLowerRoot lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      AnalyticAt ℝ
        (sixNodeOneFaceReturnedUpperRoot lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let coeff := sixNodeOneFaceReturnedQuadraticCoefficients
    lam base alpha pivot
  have hcoeff : AnalyticAt ℝ coeff origin :=
    analyticAt_sixNodeOneFaceReturnedQuadraticCoefficients
      hlam hdet henergy hdetNext henergyNext hfixed
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hcoeff0 : coeff origin 0 = rho * sigma := by
    dsimp only [coeff, sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_origin]
    rw [hreturn, hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hcoeff1 : coeff origin 1 = -(rho + sigma) := by
    dsimp only [coeff, sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    rw [sixNodeOneFaceWeight_origin]
    rw [hreturn, hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : 0 < sixNodeQuadraticDiscriminant (coeff origin) := by
    rw [sixNodeQuadraticDiscriminant, hcoeff0, hcoeff1]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hrs)]
  exact ⟨(analyticAt_sixNodeLowerRootOfCoefficients hdisc).comp hcoeff,
    (analyticAt_sixNodeUpperRootOfCoefficients hdisc).comp hcoeff⟩

theorem analyticAt_sixNodeOneFaceCurrentMovingNormals
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    AnalyticAt ℝ
        (sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      AnalyticAt ℝ
        (sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  let U := fun p ↦ sixNodeExplicitFactorNormal lam (W p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  have hW0 : W origin = base := by simp [W, origin]
  have hcoeff (j : Fin 2) : AnalyticAt ℝ
      (fun p ↦ (U p).coeff (j : ℕ)) origin := by
    have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houterAt : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp hW
  obtain ⟨hlowerRoot, hupperRoot⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      hlam hdet henergy hK hrs
  let lowerExplicit := fun p ↦
    (U p).coeff 1 *
        sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p +
      (U p).coeff 0
  let upperExplicit := fun p ↦
    (U p).coeff 1 *
        sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p +
      (U p).coeff 0
  have hlowerExplicit : AnalyticAt ℝ lowerExplicit origin :=
    ((hcoeff 1).mul hlowerRoot).add (hcoeff 0)
  have hupperExplicit : AnalyticAt ℝ upperExplicit origin :=
    ((hcoeff 1).mul hupperRoot).add (hcoeff 0)
  have hregular :=
    eventually_sixNodeOneFaceWeight_regular_denominators
      (alpha := alpha) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hlowerEq : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot =ᶠ[nhds origin] lowerExplicit := by
    filter_upwards [hregular] with p hp
    have hdegree : (U p).natDegree ≤ 1 :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    exact affinePolynomial_eval_eq_coefficients hdegree _
  have hupperEq : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot =ᶠ[nhds origin] upperExplicit := by
    filter_upwards [hregular] with p hp
    have hdegree : (U p).natDegree ≤ 1 :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    exact affinePolynomial_eval_eq_coefficients hdegree _
  exact ⟨hlowerExplicit.congr hlowerEq.symm,
    hupperExplicit.congr hupperEq.symm⟩

theorem analyticAt_sixNodeOneFaceReturnedMovingNormals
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
    (hrs : rho < sigma) :
    AnalyticAt ℝ
        (sixNodeOneFaceReturnedLowerMovingNormal
          lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      AnalyticAt ℝ
        (sixNodeOneFaceReturnedUpperMovingNormal
          lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  let R := fun p ↦ threeStepWeightReturn lam (W p)
  let UC := fun p ↦ sixNodeExplicitFactorNormalCoefficients lam (R p)
  have hW : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  have hR : AnalyticAt ℝ R origin := by
    have houter := analyticAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext
    have houterAt : AnalyticAt ℝ (threeStepWeightReturn lam)
        (W origin) := by
      simpa [W, origin] using houter
    exact houterAt.comp hW
  have hreturn0 : R origin = base := by
    simpa [R, W, origin] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet henergy hdetNext henergyNext hfixed
  have hcoeff (j : Fin 2) : AnalyticAt ℝ (fun p ↦ UC p j) origin := by
    have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houterAt : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (R origin) := by
      rw [hreturn0]
      exact houter
    simpa [UC, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houterAt.comp hR
  obtain ⟨hlowerRoot, hupperRoot⟩ :=
    analyticAt_sixNodeOneFaceReturnedRoots
      hlam hdet henergy hdetNext henergyNext hfixed hK hrs
  constructor
  · change AnalyticAt ℝ (fun p ↦
      UC p 1 * sixNodeOneFaceReturnedLowerRoot
          lam base alpha pivot p + UC p 0) origin
    exact ((hcoeff 1).mul hlowerRoot).add (hcoeff 0)
  · change AnalyticAt ℝ (fun p ↦
      UC p 1 * sixNodeOneFaceReturnedUpperRoot
          lam base alpha pivot p + UC p 0) origin
    exact ((hcoeff 1).mul hupperRoot).add (hcoeff 0)

/-- At a fixed one-face base all four moving normals vanish. -/
theorem sixNodeOneFace_movingNormals_origin_eq_zero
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
    (hrs : rho < sigma) :
    let origin := sixNodeOneFaceWeightChartOrigin alpha
    sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot origin = 0 ∧
      sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot origin = 0 ∧
      sixNodeOneFaceReturnedLowerMovingNormal
          lam base alpha pivot origin = 0 ∧
      sixNodeOneFaceReturnedUpperMovingNormal
          lam base alpha pivot origin = 0 := by
  dsimp only
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  have hroots := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK hrs
  have hU : sixNodeExplicitFactorNormal lam base = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair hfixed hK
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hcurrentLower : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot origin = 0 := by
    simp [sixNodeOneFaceCurrentLowerMovingNormal,
      sixNodeOneFaceCurrentLowerRoot, origin, hU]
  have hcurrentUpper : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot origin = 0 := by
    simp [sixNodeOneFaceCurrentUpperMovingNormal,
      sixNodeOneFaceCurrentUpperRoot, origin, hU]
  have hreturnedLower : sixNodeOneFaceReturnedLowerMovingNormal
      lam base alpha pivot origin = 0 := by
    simp [sixNodeOneFaceReturnedLowerMovingNormal,
      sixNodeActualWeightMovingLowerRootNormalReturn,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, origin, hreturn, hU]
  have hreturnedUpper : sixNodeOneFaceReturnedUpperMovingNormal
      lam base alpha pivot origin = 0 := by
    simp [sixNodeOneFaceReturnedUpperMovingNormal,
      sixNodeActualWeightMovingUpperRootNormalReturn,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, origin, hreturn, hU]
  exact ⟨hcurrentLower, hcurrentUpper, hreturnedLower, hreturnedUpper⟩

/-- All four one-face moving normals are even in the signed amplitude. -/
theorem sixNodeOneFace_movingNormals_neg
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (v : sixNodeOneFaceRetainedTangent alpha) (x : ℝ) :
    sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot (v, -x) =
        sixNodeOneFaceCurrentLowerMovingNormal
          lam base alpha pivot (v, x) ∧
      sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot (v, -x) =
        sixNodeOneFaceCurrentUpperMovingNormal
          lam base alpha pivot (v, x) ∧
      sixNodeOneFaceReturnedLowerMovingNormal
          lam base alpha pivot (v, -x) =
        sixNodeOneFaceReturnedLowerMovingNormal
          lam base alpha pivot (v, x) ∧
      sixNodeOneFaceReturnedUpperMovingNormal
          lam base alpha pivot (v, -x) =
        sixNodeOneFaceReturnedUpperMovingNormal
          lam base alpha pivot (v, x) := by
  have hweight := sixNodeOneFaceWeight_neg base alpha pivot v x
  constructor
  · simp only [sixNodeOneFaceCurrentLowerMovingNormal,
      sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients]
    rw [hweight]
  constructor
  · simp only [sixNodeOneFaceCurrentUpperMovingNormal,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients]
    rw [hweight]
  constructor
  · simp only [sixNodeOneFaceReturnedLowerMovingNormal]
    rw [hweight]
  · simp only [sixNodeOneFaceReturnedUpperMovingNormal]
    rw [hweight]

/-! ## Complete collision-safe first jet -/

/-- Elementary calculus for an affine normal evaluated at a moving root. -/
private theorem oneFace_fderiv_affineMovingNormalDrift_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {g u : E → Fin 2 → ℝ} {rPlus dr : E → ℝ}
    (hg : DifferentiableAt ℝ g x) (hfg : fderiv ℝ g x = 0)
    (hu : DifferentiableAt ℝ u x)
    (hrPlus : DifferentiableAt ℝ rPlus x)
    (hdr : DifferentiableAt ℝ dr x)
    (hg0 : g x = 0) (hu0 : u x = 0) (hdr0 : dr x = 0) :
    fderiv ℝ (fun p ↦
      g p 1 * rPlus p + g p 0 + u p 1 * dr p) x = 0 := by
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
  have hsum := (hfirst.add (hgCoord 0)).add hthird
  change fderiv ℝ
    ((((fun p ↦ g p 1) * rPlus) + (fun p ↦ g p 0)) +
      ((fun p ↦ u p 1) * dr)) x = 0
  simpa using hsum.fderiv

/-- Both returned moving normals minus their current counterparts
have zero complete first derivative in the one-face signed chart. The
statement is valid at common-factor collisions. -/
theorem fderiv_sixNodeOneFaceReturnedMovingNormalIncrements_eq_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hrs : rho < sigma) :
    fderiv ℝ (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
          sixNodeOneFaceReturnedLowerMovingNormal
              lam base alpha pivot p -
            sixNodeOneFaceCurrentLowerMovingNormal
              lam base alpha pivot p)
        (sixNodeOneFaceWeightChartOrigin alpha) = 0 ∧
      fderiv ℝ (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
          sixNodeOneFaceReturnedUpperMovingNormal
              lam base alpha pivot p -
            sixNodeOneFaceCurrentUpperMovingNormal
              lam base alpha pivot p)
        (sixNodeOneFaceWeightChartOrigin alpha) = 0 := by
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let R : Source → Fin 6 → ℝ := fun p ↦
    threeStepWeightReturn lam (W p)
  let U : Source → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (W p)
  let UPlus : Source → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (R p)
  let G : Source → Fin 2 → ℝ := fun p ↦ UPlus p - U p
  let rLower : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let rLowerPlus : Source → ℝ :=
    sixNodeOneFaceReturnedLowerRoot lam base alpha pivot
  let rUpper : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let rUpperPlus : Source → ℝ :=
    sixNodeOneFaceReturnedUpperRoot lam base alpha pivot
  let dLower : Source → ℝ := fun p ↦ rLowerPlus p - rLower p
  let dUpper : Source → ℝ := fun p ↦ rUpperPlus p - rUpper p
  have hW0 : W origin = base := by simp [W, origin]
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hR0 : R origin = base := by simp [R, hW0, hreturn]
  have hWAnalytic : AnalyticAt ℝ W origin :=
    analyticAt_sixNodeOneFaceWeight base alpha pivot origin
  have hRAnalytic : AnalyticAt ℝ R origin := by
    have houter := analyticAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext
    have houterAt : AnalyticAt ℝ (threeStepWeightReturn lam) (W origin) := by
      rw [hW0]
      exact houter
    exact houterAt.comp hWAnalytic
  have hUCoord (j : Fin 2) : AnalyticAt ℝ (fun p ↦ U p j) origin := by
    have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houterAt : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (W origin) := by
      rw [hW0]
      exact houter
    simpa [U, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houterAt.comp hWAnalytic
  have hUPlusCoord (j : Fin 2) :
      AnalyticAt ℝ (fun p ↦ UPlus p j) origin := by
    have houter := analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houterAt : AnalyticAt ℝ
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (R origin) := by
      rw [hR0]
      exact houter
    simpa [UPlus, sixNodeExplicitFactorNormalCoefficients,
      Function.comp_def] using houterAt.comp hRAnalytic
  have hUDiff : DifferentiableAt ℝ U origin := by
    rw [differentiableAt_pi]
    exact fun j ↦ (hUCoord j).differentiableAt
  have hUPlusDiff : DifferentiableAt ℝ UPlus origin := by
    rw [differentiableAt_pi]
    exact fun j ↦ (hUPlusCoord j).differentiableAt
  have hGDiff : DifferentiableAt ℝ G origin := hUPlusDiff.sub hUDiff
  have hGDeriv : fderiv ℝ G origin = 0 := by
    simpa only [G, UPlus, U, R, W, origin] using
      fderiv_sixNodeOneFaceFactorNormalReturnIncrement_eq_zero
        (pivot := pivot) hlam hbaseAlpha hbaseRetained hsum hdet henergy
          hdetNext henergyNext hfixed
  have hnormal : sixNodeExplicitFactorNormal lam base = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair hfixed hK
  have hU0 : U origin = 0 := by
    funext j
    simp [U, hW0, sixNodeExplicitFactorNormalCoefficients, hnormal]
  have hUPlus0 : UPlus origin = 0 := by
    funext j
    simp [UPlus, hR0, sixNodeExplicitFactorNormalCoefficients, hnormal]
  have hG0 : G origin = 0 := by simp [G, hU0, hUPlus0]
  obtain ⟨hrLowerA, hrUpperA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  obtain ⟨hrLowerPlusA, hrUpperPlusA⟩ :=
    analyticAt_sixNodeOneFaceReturnedRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
        henergyNext hfixed hK hrs
  have hrLower : DifferentiableAt ℝ rLower origin := by
    simpa only [rLower] using hrLowerA.differentiableAt
  have hrUpper : DifferentiableAt ℝ rUpper origin := by
    simpa only [rUpper] using hrUpperA.differentiableAt
  have hrLowerPlus : DifferentiableAt ℝ rLowerPlus origin := by
    simpa only [rLowerPlus] using hrLowerPlusA.differentiableAt
  have hrUpperPlus : DifferentiableAt ℝ rUpperPlus origin := by
    simpa only [rUpperPlus] using hrUpperPlusA.differentiableAt
  have hdLower : DifferentiableAt ℝ dLower origin :=
    hrLowerPlus.sub hrLower
  have hdUpper : DifferentiableAt ℝ dUpper origin :=
    hrUpperPlus.sub hrUpper
  have hquadratic0 :
      sixNodeOneFaceReturnedQuadraticCoefficients
          lam base alpha pivot origin =
        sixNodeOneFaceCurrentQuadraticCoefficients
          lam base alpha pivot origin := by
    change sixNodeExplicitRecoveredQuadraticCoefficients lam (R origin) =
      sixNodeExplicitRecoveredQuadraticCoefficients lam (W origin)
    rw [hR0, hW0]
  have hdLower0 : dLower origin = 0 := by
    dsimp only [dLower, rLowerPlus, rLower,
      sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceCurrentLowerRoot]
    rw [hquadratic0]
    ring
  have hdUpper0 : dUpper origin = 0 := by
    dsimp only [dUpper, rUpperPlus, rUpper,
      sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceCurrentUpperRoot]
    rw [hquadratic0]
    ring
  have hlowerAlgebra : fderiv ℝ (fun p ↦
      G p 1 * rLowerPlus p + G p 0 + U p 1 * dLower p) origin = 0 :=
    oneFace_fderiv_affineMovingNormalDrift_eq_zero
      hGDiff hGDeriv hUDiff hrLowerPlus hdLower hG0 hU0 hdLower0
  have hupperAlgebra : fderiv ℝ (fun p ↦
      G p 1 * rUpperPlus p + G p 0 + U p 1 * dUpper p) origin = 0 :=
    oneFace_fderiv_affineMovingNormalDrift_eq_zero
      hGDiff hGDeriv hUDiff hrUpperPlus hdUpper hG0 hU0 hdUpper0
  have hregular := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hlowerLocal :
      (fun p : Source ↦
        sixNodeOneFaceReturnedLowerMovingNormal
            lam base alpha pivot p -
          sixNodeOneFaceCurrentLowerMovingNormal
            lam base alpha pivot p) =ᶠ[nhds origin]
        (fun p ↦
          G p 1 * rLowerPlus p + G p 0 + U p 1 * dLower p) := by
    filter_upwards [hregular] with p hp
    have hdegree :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    unfold sixNodeOneFaceReturnedLowerMovingNormal
      sixNodeOneFaceCurrentLowerMovingNormal
      sixNodeActualWeightMovingLowerRootNormalReturn
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp only [sixNodeAffineCoefficientEval_apply]
    simp only [G, UPlus, U, rLowerPlus, rLower, dLower, R, W,
      Pi.sub_apply, sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients]
    norm_num
    ring
  have hupperLocal :
      (fun p : Source ↦
        sixNodeOneFaceReturnedUpperMovingNormal
            lam base alpha pivot p -
          sixNodeOneFaceCurrentUpperMovingNormal
            lam base alpha pivot p) =ᶠ[nhds origin]
        (fun p ↦
          G p 1 * rUpperPlus p + G p 0 + U p 1 * dUpper p) := by
    filter_upwards [hregular] with p hp
    have hdegree :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    unfold sixNodeOneFaceReturnedUpperMovingNormal
      sixNodeOneFaceCurrentUpperMovingNormal
      sixNodeActualWeightMovingUpperRootNormalReturn
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp only [sixNodeAffineCoefficientEval_apply]
    simp only [G, UPlus, U, rUpperPlus, rUpper, dUpper, R, W,
      Pi.sub_apply, sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients]
    norm_num
    ring
  constructor
  · exact hlowerLocal.fderiv_eq.trans hlowerAlgebra
  · exact hupperLocal.fderiv_eq.trans hupperAlgebra

/-! ## Pointwise corner jets on the nearby fixed locus -/

/-- In the one-face signed chart, two zero current moving normals give zero
value and zero complete first jet for both returned-normal increments.  The
assertion is local at the original unique-zero base, but the fixed-sheet
identity is reconstructed separately at every nearby zero-normal point. -/
theorem eventually_sixNodeOneFaceMovingNormalIncrement_cornerJets
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    let origin := sixNodeOneFaceWeightChartOrigin alpha
    let lowerCurrent := sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot
    let upperCurrent := sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot
    let lowerIncrement : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
      sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p -
        lowerCurrent p
    let upperIncrement : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
      sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p -
        upperCurrent p
    ∀ᶠ p in nhds origin,
      lowerCurrent p = 0 → upperCurrent p = 0 →
        (lowerIncrement p = 0 ∧
            HasFDerivAt lowerIncrement
              (0 : SixNodeOneFaceWeightChartSpace alpha →L[ℝ] ℝ) p) ∧
          (upperIncrement p = 0 ∧
            HasFDerivAt upperIncrement
              (0 : SixNodeOneFaceWeightChartSpace alpha →L[ℝ] ℝ) p) := by
  dsimp only
  let Chart := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Chart → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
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
  let lower := sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let upper := sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  let lowerPlus := sixNodeOneFaceReturnedLowerRoot lam base alpha pivot
  let upperPlus := sixNodeOneFaceReturnedUpperRoot lam base alpha pivot
  let dLower : Chart → ℝ := fun p ↦ lowerPlus p - lower p
  let dUpper : Chart → ℝ := fun p ↦ upperPlus p - upper p
  let lowerCurrent := sixNodeOneFaceCurrentLowerMovingNormal
    lam base alpha pivot
  let upperCurrent := sixNodeOneFaceCurrentUpperMovingNormal
    lam base alpha pivot
  let lowerIncrement : Chart → ℝ := fun p ↦
    sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p -
      lowerCurrent p
  let upperIncrement : Chart → ℝ := fun p ↦
    sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p -
      upperCurrent p
  have hWDiff : Differentiable ℝ W :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).differentiable (by simp)
  have hregular := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot) hdet henergy hdetNext henergyNext
  obtain ⟨hlowerAnalytic, hupperAnalytic⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  have hrootOrder : ∀ᶠ p in nhds origin, lower p < upper p := by
    have hroots0 := sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK hrs
    have hcont := hupperAnalytic.continuousAt.sub hlowerAnalytic.continuousAt
    have hpos : 0 < upper origin - lower origin := by
      change 0 <
        sixNodeOneFaceCurrentUpperRoot lam base alpha pivot origin -
          sixNodeOneFaceCurrentLowerRoot lam base alpha pivot origin
      rw [hroots0.1, hroots0.2]
      exact sub_pos.mpr hrs
    filter_upwards [hcont (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hretainedPositive : ∀ᶠ p in nhds origin,
      ∀ i, i ≠ alpha → 0 < W p i := by
    simpa only [W, origin] using
      eventually_sixNodeOneFaceWeight_retained_positive
        (alpha := alpha) (pivot := pivot) hbaseRetained
  filter_upwards [hregular, hrootOrder, hretainedPositive] with p hreg hord hret
  intro hlowerNormal hupperNormal
  let w := W p
  let U := sixNodeExplicitFactorNormal lam w
  have hUdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have hUlower : U.eval (lower p) = 0 := by
    simpa [U, w, W, lower, lowerCurrent,
      sixNodeOneFaceCurrentLowerMovingNormal] using hlowerNormal
  have hUupper : U.eval (upper p) = 0 := by
    simpa [U, w, W, upper, upperCurrent,
      sixNodeOneFaceCurrentUpperMovingNormal] using hupperNormal
  have hUzero : U = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hUdegree (ne_of_lt hord) hUlower hUupper
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeOneFaceWeight hsum alpha pivot p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hwNonneg : ∀ i, 0 ≤ w i := by
    intro i
    by_cases hia : i = alpha
    · subst i
      rw [show w alpha = p.2 ^ 2 by
        simpa [w, W] using sixNodeOneFaceWeight_alpha
          hbaseAlpha hap p]
      exact sq_nonneg _
    exact (hret i hia).le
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
        change DifferentiableAt ℝ ((fun v : Fin 6 → ℝ ↦ v i) ∘ W) p
        exact (differentiableAt_apply i _).comp p hWAt
      have hsumDerivative :
          fderiv ℝ (fun q ↦ ∑ i : Fin 6, W q i) p = 0 := by
        have heq : (fun q ↦ ∑ i : Fin 6, W q i) =
            (fun _ : Chart ↦ (1 : ℝ)) := by
          funext q
          exact sum_sixNodeOneFaceWeight hsum alpha pivot q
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
        _ = (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) p) dp := by simp
        _ = 0 := by rw [hsumMaps]; simp
    have hzeroTangent : ∀ i, w i = 0 → z i = 0 := by
      intro i hi
      by_cases hia : i = alpha
      · subst i
        have hmin : IsLocalMin (fun q ↦ W q alpha) p := by
          filter_upwards [] with q
          rw [show W p alpha = 0 by simpa [w] using hi]
          rw [show W q alpha = q.2 ^ 2 by
            simpa [W] using sixNodeOneFaceWeight_alpha
              hbaseAlpha hap q]
          exact sq_nonneg _
        have hscalar := hmin.fderiv_eq_zero
        have happ := congrArg (fun L ↦ L dp) (fderiv_apply hWAt alpha)
        rw [hscalar] at happ
        have happ' : ((fderiv ℝ W p) dp) alpha = 0 := by
          simpa only [ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, zero_apply] using happ.symm
        simpa only [z] using happ'
      exact False.elim ((hret i hia).ne' hi)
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
      sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients]
  have hdUpper0 : dUpper p = 0 := by
    simp [dUpper, upperPlus, upper, KcPlus, Kc, WR, W, w, hreturn,
      sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients]
  have hlowerAlgebraDeriv : fderiv ℝ (fun q ↦
      G q 1 * lowerPlus q + G q 0 + Uc q 1 * dLower q) p = 0 :=
    oneFace_fderiv_affineMovingNormalDrift_eq_zero hGDiff hGDeriv hUcDiff
      hlowerPlusDiff hdLowerDiff hG0 hUc0 hdLower0
  have hupperAlgebraDeriv : fderiv ℝ (fun q ↦
      G q 1 * upperPlus q + G q 0 + Uc q 1 * dUpper q) p = 0 :=
    oneFace_fderiv_affineMovingNormalDrift_eq_zero hGDiff hGDeriv hUcDiff
      hupperPlusDiff hdUpperDiff hG0 hUc0 hdUpper0
  have hlowerAlgebraDiff : DifferentiableAt ℝ (fun q ↦
      G q 1 * lowerPlus q + G q 0 + Uc q 1 * dLower q) p := by
    fun_prop
  have hupperAlgebraDiff : DifferentiableAt ℝ (fun q ↦
      G q 1 * upperPlus q + G q 0 + Uc q 1 * dUpper q) p := by
    fun_prop
  have hlowerAlgebra : HasFDerivAt (fun q ↦
      G q 1 * lowerPlus q + G q 0 + Uc q 1 * dLower q)
      (0 : Chart →L[ℝ] ℝ) p := by
    rw [← hlowerAlgebraDeriv]
    exact hlowerAlgebraDiff.hasFDerivAt
  have hupperAlgebra : HasFDerivAt (fun q ↦
      G q 1 * upperPlus q + G q 0 + Uc q 1 * dUpper q)
      (0 : Chart →L[ℝ] ℝ) p := by
    rw [← hupperAlgebraDeriv]
    exact hupperAlgebraDiff.hasFDerivAt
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
    unfold sixNodeOneFaceReturnedLowerMovingNormal
      sixNodeOneFaceCurrentLowerMovingNormal
      sixNodeActualWeightMovingLowerRootNormalReturn
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp only [sixNodeAffineCoefficientEval_apply]
    simp only [G, UcPlus, Uc, WR, W, lowerPlus, lower, dLower,
      Pi.sub_apply, sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients,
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
    unfold sixNodeOneFaceReturnedUpperMovingNormal
      sixNodeOneFaceCurrentUpperMovingNormal
      sixNodeActualWeightMovingUpperRootNormalReturn
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp only [sixNodeAffineCoefficientEval_apply]
    simp only [G, UcPlus, Uc, WR, W, upperPlus, upper, dUpper,
      Pi.sub_apply, sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceCurrentQuadraticCoefficients,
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

end

end ProofProject
