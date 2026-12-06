module

public import ProofProject.SixNodeOneFaceMovingNormalJets
public import ProofProject.NormalizedReturnZeroJet

@[expose] public section


/-!
# The normalized exact return in a one-face chart

Both sources use the root gap of the corresponding state, including the
returned gap in the returned term.  At a common zero of the two current
normals the exact weight return is the identity.  Its gap therefore agrees
with the current gap, and the checked unnormalized zero jet descends to
the normalized sources without a coprimality assumption.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

def sixNodeOneFaceCurrentGap
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p -
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p

def sixNodeOneFaceReturnedGap
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  sixNodeOneFaceReturnedUpperRoot lam base alpha pivot p -
    sixNodeOneFaceReturnedLowerRoot lam base alpha pivot p

def sixNodeOneFaceUpperFaceCoefficientRawSource
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  -sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p /
      sixNodeOneFaceReturnedGap lam base alpha pivot p +
    sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p /
      sixNodeOneFaceCurrentGap lam base alpha pivot p

def sixNodeOneFaceLowerFaceCoefficientRawSource
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  -sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p /
      sixNodeOneFaceReturnedGap lam base alpha pivot p +
    sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p /
      sixNodeOneFaceCurrentGap lam base alpha pivot p

section RegularBase

variable {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)

include hK hrs in
theorem sixNodeOneFaceCurrentGap_origin :
    sixNodeOneFaceCurrentGap lam base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) = sigma - rho := by
  obtain ⟨hl, hu⟩ := sixNodeOneFace_currentRoots_origin_eq
    (alpha := alpha) (pivot := pivot) hK hrs
  exact congrArg₂ (· - ·) hu hl

include hlam hdet henergy hK hrs in
theorem analyticAt_sixNodeOneFaceCurrentGap :
    AnalyticAt ℝ (sixNodeOneFaceCurrentGap lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  obtain ⟨hl, hu⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  exact hu.sub hl

include hlam hdet henergy hdetNext henergyNext hK hrs in
/-- Zero current moving normals reconstruct the exact fixed equation at
each nearby point, not just at the base of the chart. -/
theorem eventually_sixNodeOneFace_return_eq_self_on_normal_zero
    (hsum : ∑ i : Fin 6, base i = 1) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p = 0 →
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p = 0 →
      threeStepWeightReturn lam (sixNodeOneFaceWeight base alpha pivot p) =
        sixNodeOneFaceWeight base alpha pivot p := by
  have hreg := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot) hdet henergy hdetNext henergyNext
  have hgap := analyticAt_sixNodeOneFaceCurrentGap
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  have hgap0 : 0 < sixNodeOneFaceCurrentGap lam base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) := by
    rw [sixNodeOneFaceCurrentGap_origin hK hrs]
    exact sub_pos.mpr hrs
  have hord := hgap.continuousAt (eventually_gt_nhds hgap0)
  filter_upwards [hreg, hord] with p hp hpos
  intro hl hu
  have hdeg := sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
    hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hne : sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p ≠
      sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p :=
    ne_of_lt (sub_pos.mp hpos)
  have hzero : sixNodeExplicitFactorNormal lam
      (sixNodeOneFaceWeight base alpha pivot p) = 0 :=
    polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero hdeg hne hl hu
  have hfixed := sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
    hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      (sum_sixNodeOneFaceWeight hsum alpha pivot p) hzero
  exact threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hfixed

variable (hfixed : sixNodeCanonicalCubic lam base *
    sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))

include hlam hdet henergy hdetNext henergyNext hK hrs hfixed

theorem sixNodeOneFaceReturnedGap_origin :
    sixNodeOneFaceReturnedGap lam base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) = sigma - rho := by
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have heq : sixNodeOneFaceReturnedGap lam base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) =
      sixNodeOneFaceCurrentGap lam base alpha pivot
        (sixNodeOneFaceWeightChartOrigin alpha) := by
    simp only [sixNodeOneFaceReturnedGap, sixNodeOneFaceCurrentGap,
      sixNodeOneFaceReturnedLowerRoot, sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceCurrentLowerRoot, sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients,
      sixNodeOneFaceWeight_origin, hreturn]
  exact heq.trans (sixNodeOneFaceCurrentGap_origin hK hrs)

theorem analyticAt_sixNodeOneFaceReturnedGap :
    AnalyticAt ℝ (sixNodeOneFaceReturnedGap lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  obtain ⟨hl, hu⟩ := analyticAt_sixNodeOneFaceReturnedRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs
  exact hu.sub hl

theorem analyticAt_sixNodeOneFaceCoefficientRawSources :
    AnalyticAt ℝ (sixNodeOneFaceLowerFaceCoefficientRawSource lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ∧
      AnalyticAt ℝ (sixNodeOneFaceUpperFaceCoefficientRawSource lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) := by
  obtain ⟨hcl, hcu⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext hK hrs
  obtain ⟨hrl, hru⟩ := analyticAt_sixNodeOneFaceReturnedMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext
      hfixed hK hrs
  have hgc := analyticAt_sixNodeOneFaceCurrentGap
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  have hgr := analyticAt_sixNodeOneFaceReturnedGap
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext
      hK hrs hfixed
  have hgcNe : sixNodeOneFaceCurrentGap lam base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) ≠ 0 := by
    rw [sixNodeOneFaceCurrentGap_origin hK hrs]
    exact sub_ne_zero.mpr hrs.ne'
  have hgrNe : sixNodeOneFaceReturnedGap lam base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) ≠ 0 := by
    rw [sixNodeOneFaceReturnedGap_origin hlam hdet henergy hdetNext henergyNext
      hK hrs hfixed]
    exact sub_ne_zero.mpr hrs.ne'
  exact ⟨(hrl.neg.div hgr hgrNe).add (hcl.div hgc hgcNe),
    (hru.neg.div hgr hgrNe).add (hcu.div hgc hgcNe)⟩

/-- The complete common-zero first jet of each exact normalized source.
This includes proper common-factor collisions. -/
theorem eventually_sixNodeOneFaceCoefficientRawSources_zeroJets
    (hap : alpha ≠ pivot) (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p = 0 →
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p = 0 →
      (sixNodeOneFaceLowerFaceCoefficientRawSource lam base alpha pivot p = 0 ∧
        HasFDerivAt (sixNodeOneFaceLowerFaceCoefficientRawSource lam base alpha pivot)
          (0 : SixNodeOneFaceWeightChartSpace alpha →L[ℝ] ℝ) p) ∧
      (sixNodeOneFaceUpperFaceCoefficientRawSource lam base alpha pivot p = 0 ∧
        HasFDerivAt (sixNodeOneFaceUpperFaceCoefficientRawSource lam base alpha pivot)
          (0 : SixNodeOneFaceWeightChartSpace alpha →L[ℝ] ℝ) p) := by
  obtain ⟨hcl, hcu⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext hK hrs
  obtain ⟨hrl, hru⟩ := analyticAt_sixNodeOneFaceReturnedMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext
      hfixed hK hrs
  have hgc := analyticAt_sixNodeOneFaceCurrentGap
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  have hgr := analyticAt_sixNodeOneFaceReturnedGap
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext
      hK hrs hfixed
  have hgcNe : sixNodeOneFaceCurrentGap lam base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) ≠ 0 := by
    rw [sixNodeOneFaceCurrentGap_origin hK hrs]
    exact sub_ne_zero.mpr hrs.ne'
  have hjets := eventually_sixNodeOneFaceMovingNormalIncrement_cornerJets
    hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext henergyNext hK hrs
  have hreturn := eventually_sixNodeOneFace_return_eq_self_on_normal_zero
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext henergyNext
      hK hrs hsum
  have hgapEq : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p = 0 →
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p = 0 →
      sixNodeOneFaceReturnedGap lam base alpha pivot p =
        sixNodeOneFaceCurrentGap lam base alpha pivot p := by
    filter_upwards [hreturn] with p hp
    intro hl hu
    simp only [sixNodeOneFaceReturnedGap, sixNodeOneFaceCurrentGap,
      sixNodeOneFaceReturnedLowerRoot, sixNodeOneFaceReturnedUpperRoot,
      sixNodeOneFaceCurrentLowerRoot, sixNodeOneFaceCurrentUpperRoot,
      sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients, hp hl hu]
  have hl := eventually_normalizedReturn_zeroJet_on_common_zero
    hrl hcl hgr hgc hgcNe
    (hjets.mono fun p hp hl hu ↦ ⟨(hp hl hu).1.1, (hp hl hu).1.2.fderiv⟩)
    hgapEq
  have hu := eventually_normalizedReturn_zeroJet_on_common_zero
    hru hcu hgr hgc hgcNe
    (hjets.mono fun p hp hu hl ↦ ⟨(hp hl hu).2.1, (hp hl hu).2.2.fderiv⟩)
    (hgapEq.mono fun p hp hu hl ↦ hp hl hu)
  filter_upwards [hl, hu] with p hlp hup
  intro hpl hpu
  exact ⟨hlp hpl hpu, hup hpu hpl⟩

end RegularBase

end

end ProofProject
