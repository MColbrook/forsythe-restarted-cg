module

public import ProofProject.SixNodeTwoFaceNearbyActualPrimaryColonSampling

@[expose] public section


/-!
# Locally uniform two-face actual-primary samplers

This module promotes raw two-face colons at a corner into an open ambient
weight neighbourhood carrying one subsequence-independent transverse bound.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

/-- The two raw orderings have continuous endpoint-recovery units and
regularized primary coefficients on one common neighbourhood of the corner.
Both primary recovery units remain nonzero there. -/
theorem eventually_twoFace_raw_chartRegularity
    {lam center : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (horder : lam gamma < lam beta)
    (hcenterGamma : center gamma = 0)
    (hcenterBeta : center beta = 0)
    (hcenterRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < center i)
    (hdet : (finiteMomentGram 3 lam center).det ≠ 0)
    (henergy : threeStepWeightEnergy lam center ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam center *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam center) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam center)) :
    (∀ᶠ p in nhds (0 :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ),
      ContinuousAt
        (sixNodeSignedEndpointLowerRawRecoveryUnit
          lam center gamma beta pivot) p) ∧
    (∀ᶠ p in nhds (0 :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ),
      ContinuousAt
        (sixNodeSignedEndpointLowerRawOppositeRecoveryUnit
          lam center gamma beta pivot) p) ∧
    (∀ᶠ p in nhds (0 :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ),
      ContinuousAt
        (sixNodeSignedEndpointLowerRawRegularizedPrincipal
          lam center gamma beta pivot) p) ∧
    (∀ᶠ p in nhds (0 :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ),
      ContinuousAt
        (sixNodeSignedEndpointUpperRawRecoveryUnit
          lam center gamma beta pivot) p) ∧
    (∀ᶠ p in nhds (0 :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ),
      ContinuousAt
        (sixNodeSignedEndpointUpperRawOppositeRecoveryUnit
          lam center gamma beta pivot) p) ∧
    (∀ᶠ p in nhds (0 :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ),
      ContinuousAt
        (sixNodeSignedEndpointUpperRawRegularizedPrincipal
          lam center gamma beta pivot) p) ∧
    (∀ᶠ p in nhds (0 :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ),
      sixNodeSignedEndpointLowerRawRecoveryUnit
        lam center gamma beta pivot p ≠ 0) ∧
    ∀ᶠ p in nhds (0 :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ),
      sixNodeSignedEndpointUpperRawRecoveryUnit
        lam center gamma beta pivot p ≠ 0 := by
  let Raw := (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let lowerPack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  let upperPack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointUpperRawColonPack
  have hlowerPack : ContDiff ℝ ⊤ lowerPack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.1.2, p.2)))
    fun_prop
  have hupperPack : ContDiff ℝ ⊤ upperPack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.2, p.1.2)))
    fun_prop
  have hlowerPack0 : lowerPack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hupperPack0 : upperPack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  let lowerW : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight center gamma beta pivot (lowerPack p)
  let lowerRho : Raw → ℝ := fun p ↦
    sixNodeSignedEndpointCurrentLowerRoot
      lam center gamma beta pivot (lowerPack p)
  let lowerSigma : Raw → ℝ := fun p ↦
    sixNodeSignedEndpointCurrentUpperRoot
      lam center gamma beta pivot (lowerPack p)
  let upperW : Raw → Fin 6 → ℝ := fun p ↦
    sixNodeSignedEndpointWeight center gamma beta pivot (upperPack p)
  let upperRho : Raw → ℝ := fun p ↦
    sixNodeSignedEndpointCurrentLowerRoot
      lam center gamma beta pivot (upperPack p)
  let upperSigma : Raw → ℝ := fun p ↦
    sixNodeSignedEndpointCurrentUpperRoot
      lam center gamma beta pivot (upperPack p)
  have hlowerW : ContDiffAt ℝ ⊤ lowerW 0 :=
    (contDiff_sixNodeSignedEndpointWeight center gamma beta pivot).contDiffAt.comp
      0 hlowerPack.contDiffAt
  have hupperW : ContDiffAt ℝ ⊤ upperW 0 :=
    (contDiff_sixNodeSignedEndpointWeight center gamma beta pivot).contDiffAt.comp
      0 hupperPack.contDiffAt
  have hrootLower := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
    (pivot := pivot) hord.injective hdet henergy hgb hcenterGamma hcenterBeta
  have hrootUpper := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
    (pivot := pivot) hord.injective hdet henergy hgb hcenterGamma hcenterBeta
  have hlowerRho : ContDiffAt ℝ ⊤ lowerRho 0 := by
    have h := hrootLower
    rw [← hlowerPack0] at h
    exact h.comp 0 hlowerPack.contDiffAt
  have hlowerSigma : ContDiffAt ℝ ⊤ lowerSigma 0 := by
    have h := hrootUpper
    rw [← hlowerPack0] at h
    exact h.comp 0 hlowerPack.contDiffAt
  have hupperRho : ContDiffAt ℝ ⊤ upperRho 0 := by
    have h := hrootLower
    rw [← hupperPack0] at h
    exact h.comp 0 hupperPack.contDiffAt
  have hupperSigma : ContDiffAt ℝ ⊤ upperSigma 0 := by
    have h := hrootUpper
    rw [← hupperPack0] at h
    exact h.comp 0 hupperPack.contDiffAt
  have hW0 : lowerW 0 = center ∧ upperW 0 = center := by
    constructor
    · change sixNodeSignedEndpointWeight center gamma beta pivot
        (lowerPack 0) = center
      rw [hlowerPack0]
      exact sixNodeSignedEndpointWeight_origin center gamma beta pivot
    · change sixNodeSignedEndpointWeight center gamma beta pivot
        (upperPack 0) = center
      rw [hupperPack0]
      exact sixNodeSignedEndpointWeight_origin center gamma beta pivot
  have hrho0 := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hcenterGamma hcenterBeta
      horder
  have hsigma0 := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hcenterGamma hcenterBeta
      horder
  have hlowerState : ContDiffAt ℝ ⊤
      (fun p ↦ (lowerW p, (lowerRho p, lowerSigma p))) 0 :=
    hlowerW.prodMk (hlowerRho.prodMk hlowerSigma)
  have hupperState : ContDiffAt ℝ ⊤
      (fun p ↦ (upperW p, (upperRho p, upperSigma p))) 0 :=
    hupperW.prodMk (hupperRho.prodMk hupperSigma)
  have hlowerState0 :
      (lowerW 0, (lowerRho 0, lowerSigma 0)) =
        (center, (lam gamma, lam beta)) := by
    rw [hW0.1]
    change (center,
      (sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
          (lowerPack 0),
        sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
          (lowerPack 0))) = _
    rw [hlowerPack0, hrho0, hsigma0]
  have hupperState0 :
      (upperW 0, (upperRho 0, upperSigma 0)) =
        (center, (lam gamma, lam beta)) := by
    rw [hW0.2]
    change (center,
      (sixNodeSignedEndpointCurrentLowerRoot lam center gamma beta pivot
          (upperPack 0),
        sixNodeSignedEndpointCurrentUpperRoot lam center gamma beta pivot
          (upperPack 0))) = _
    rw [hupperPack0, hrho0, hsigma0]
  have hH : 0 < threeStepWeightEnergy lam center :=
    sixNode_twoFace_base_energy_pos hcenterGamma hcenterBeta
      hcenterRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam center) :=
    sixNode_twoFace_base_cubicSigns hord hcenterGamma hcenterBeta
      hcenterRetained hdet henergy hfixed
  have hlowerOwn : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRawRecoveryUnit
        lam center gamma beta pivot) 0 := by
    have hout := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord hgamma hdet hP (sigma := lam beta)
    rw [← hlowerState0] at hout
    change ContDiffAt ℝ ⊤
      (fun p : Raw ↦ sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
        (lowerW p) (lowerRho p) (lowerSigma p)) 0
    exact hout.comp 0 hlowerState
  have hlowerOpp : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRawOppositeRecoveryUnit
        lam center gamma beta pivot) 0 := by
    have hout := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord hbeta hdet hP (rho := lam gamma)
    rw [← hlowerState0] at hout
    change ContDiffAt ℝ ⊤
      (fun p : Raw ↦ sixNodeExplicitUpperEndpointRecoveryUnit beta lam
        (lowerW p) (lowerRho p) (lowerSigma p)) 0
    exact hout.comp 0 hlowerState
  have hlowerReg : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRawRegularizedPrincipal
        lam center gamma beta pivot) 0 := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hlowerState0] at hout
    change ContDiffAt ℝ ⊤
      (fun p : Raw ↦ sixNodeLowerRootRegularizedPrincipalCoefficient lam
        (lowerW p) (lowerRho p) (lowerSigma p)) 0
    exact hout.comp 0 hlowerState
  have hupperOwn : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRawRecoveryUnit
        lam center gamma beta pivot) 0 := by
    have hout := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord hbeta hdet hP (rho := lam gamma)
    rw [← hupperState0] at hout
    change ContDiffAt ℝ ⊤
      (fun p : Raw ↦ sixNodeExplicitUpperEndpointRecoveryUnit beta lam
        (upperW p) (upperRho p) (upperSigma p)) 0
    exact hout.comp 0 hupperState
  have hupperOpp : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRawOppositeRecoveryUnit
        lam center gamma beta pivot) 0 := by
    have hout := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord hgamma hdet hP (sigma := lam beta)
    rw [← hupperState0] at hout
    change ContDiffAt ℝ ⊤
      (fun p : Raw ↦ sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
        (upperW p) (upperRho p) (upperSigma p)) 0
    exact hout.comp 0 hupperState
  have hupperReg : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRawRegularizedPrincipal
        lam center gamma beta pivot) 0 := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne
    rw [← hupperState0] at hout
    change ContDiffAt ℝ ⊤
      (fun p : Raw ↦ sixNodeUpperRootRegularizedPrincipalCoefficient lam
        (upperW p) (upperRho p) (upperSigma p)) 0
    exact hout.comp 0 hupperState
  have hlowerNe := (contDiffAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
    (pivot := pivot) hord hgamma hbeta hgb horder hcenterGamma hcenterBeta
      hcenterRetained hdet henergy hfixed).2
  have hupperNe := (contDiffAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
    (pivot := pivot) hord hgamma hbeta hgb horder hcenterGamma hcenterBeta
      hcenterRetained hdet henergy hfixed).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hlowerNe, hupperNe⟩
  · filter_upwards [hlowerOwn.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hlowerOpp.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hlowerReg.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hupperOwn.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hupperOpp.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hupperReg.eventually (by norm_num)] with p hp
    exact hp.continuousAt

namespace SixNodePseudoOrbitFactorSequenceData

structure TwoFaceLowerLocalColonGood
    (lam center : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (lowerA lowerB :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ)
    (crossBound : ℝ)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) : Prop where
  A_continuous : ContinuousAt lowerA p
  B_continuous : ContinuousAt lowerB p
  unit_continuous : ContinuousAt
    (sixNodeSignedEndpointLowerRawRecoveryUnit
      lam center gamma beta pivot) p
  opposite_unit_continuous : ContinuousAt
    (sixNodeSignedEndpointLowerRawOppositeRecoveryUnit
      lam center gamma beta pivot) p
  regularized_continuous : ContinuousAt
    (sixNodeSignedEndpointLowerRawRegularizedPrincipal
      lam center gamma beta pivot) p
  unit_ne : sixNodeSignedEndpointLowerRawRecoveryUnit
    lam center gamma beta pivot p ≠ 0
  fixed :
    sixNodeSignedEndpointLowerRawPrimaryNormal
          lam center gamma beta pivot p = 0 →
      sixNodeSignedEndpointLowerRawOppositeNormal
          lam center gamma beta pivot p = 0 →
      lowerA p = sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam center gamma beta pivot p
  colon :
    sixNodeSignedEndpointLowerRootIncrement lam center gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack p) =
      p.1.2 ^ 2 *
        (sixNodeSignedEndpointLowerRawPrimaryNormal
              lam center gamma beta pivot p * lowerA p +
          p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam center gamma beta pivot p ^ 2 * lowerB p)
  transverse_bound :
    |sixNodeSignedEndpointLowerRawRecoveryUnit
          lam center gamma beta pivot p *
        sixNodeSignedEndpointLowerRawOppositeRecoveryUnit
          lam center gamma beta pivot p * lowerB p| ≤ crossBound

structure TwoFaceUpperLocalColonGood
    (lam center : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (upperA upperB :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ)
    (crossBound : ℝ)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) : Prop where
  A_continuous : ContinuousAt upperA p
  B_continuous : ContinuousAt upperB p
  unit_continuous : ContinuousAt
    (sixNodeSignedEndpointUpperRawRecoveryUnit
      lam center gamma beta pivot) p
  opposite_unit_continuous : ContinuousAt
    (sixNodeSignedEndpointUpperRawOppositeRecoveryUnit
      lam center gamma beta pivot) p
  regularized_continuous : ContinuousAt
    (sixNodeSignedEndpointUpperRawRegularizedPrincipal
      lam center gamma beta pivot) p
  unit_ne : sixNodeSignedEndpointUpperRawRecoveryUnit
    lam center gamma beta pivot p ≠ 0
  fixed :
    sixNodeSignedEndpointUpperRawPrimaryNormal
          lam center gamma beta pivot p = 0 →
      sixNodeSignedEndpointUpperRawOppositeNormal
          lam center gamma beta pivot p = 0 →
      upperA p = sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam center gamma beta pivot p
  colon :
    sixNodeSignedEndpointUpperRootIncrement lam center gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack p) =
      p.1.2 ^ 2 *
        (sixNodeSignedEndpointUpperRawPrimaryNormal
              lam center gamma beta pivot p * upperA p +
          p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam center gamma beta pivot p ^ 2 * upperB p)
  transverse_bound :
    |sixNodeSignedEndpointUpperRawRecoveryUnit
          lam center gamma beta pivot p *
        sixNodeSignedEndpointUpperRawOppositeRecoveryUnit
          lam center gamma beta pivot p * upperB p| ≤ crossBound

/-- Promote locally continuous two-face raw colons to one ambient weight
neighbourhood and one bound valid for every nearby fixed cluster target. -/
theorem exists_twoFace_localUniform_actualPrimary_neighborhood_of_localColons
    {lam center : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hcenterGamma : center gamma = 0)
    (hcenterBeta : center beta = 0)
    (hcenterRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < center i)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (hdet : (finiteMomentGram 3 lam center).det ≠ 0)
    (henergy : threeStepWeightEnergy lam center ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam center *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam center) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam center))
    (lowerA lowerB upperA upperB :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ)
    (hlowerAContinuous : ∀ᶠ p in nhds 0, ContinuousAt lowerA p)
    (hlowerBContinuous : ∀ᶠ p in nhds 0, ContinuousAt lowerB p)
    (hupperAContinuous : ∀ᶠ p in nhds 0, ContinuousAt upperA p)
    (hupperBContinuous : ∀ᶠ p in nhds 0, ContinuousAt upperB p)
    (hlowerFixed : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam center gamma beta pivot p = 0 →
        sixNodeSignedEndpointLowerRawOppositeNormal
            lam center gamma beta pivot p = 0 →
        lowerA p = sixNodeSignedEndpointLowerRawRecoveredPrimary
          lam center gamma beta pivot p)
    (hupperFixed : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam center gamma beta pivot p = 0 →
        sixNodeSignedEndpointUpperRawOppositeNormal
            lam center gamma beta pivot p = 0 →
        upperA p = sixNodeSignedEndpointUpperRawRecoveredPrimary
          lam center gamma beta pivot p)
    (hlowerColon : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRootIncrement lam center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) =
        p.1.2 ^ 2 *
          (sixNodeSignedEndpointLowerRawPrimaryNormal
                lam center gamma beta pivot p * lowerA p +
            p.2 ^ 2 *
              sixNodeSignedEndpointLowerRawOppositeNormal
                lam center gamma beta pivot p ^ 2 * lowerB p))
    (hupperColon : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRootIncrement lam center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) =
        p.1.2 ^ 2 *
          (sixNodeSignedEndpointUpperRawPrimaryNormal
                lam center gamma beta pivot p * upperA p +
            p.2 ^ 2 *
              sixNodeSignedEndpointUpperRawOppositeNormal
                lam center gamma beta pivot p ^ 2 * upperB p)) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (∑ i : Fin 6, target i = 1) →
          (∀ i, 0 ≤ target i) →
          ((finiteMomentGram 3 lam target).det ≠ 0) →
          (threeStepWeightEnergy lam target ≠ 0) →
          ((finiteMomentGram 3 lam
              (threeStepWeightMap lam target)).det ≠ 0) →
          (threeStepWeightEnergy lam (threeStepWeightMap lam target) ≠ 0) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  obtain ⟨hlowerUnitContinuous, hlowerOppContinuous,
      hlowerRegularizedContinuous, hupperUnitContinuous,
      hupperOppContinuous, hupperRegularizedContinuous,
      hlowerUnitNe, hupperUnitNe⟩ :=
    eventually_twoFace_raw_chartRegularity hord hgamma hbeta hgb horder
      hcenterGamma hcenterBeta hcenterRetained hdet henergy hfixed
  let lowerCross := fun p ↦
    sixNodeSignedEndpointLowerRawRecoveryUnit
          lam center gamma beta pivot p *
      sixNodeSignedEndpointLowerRawOppositeRecoveryUnit
          lam center gamma beta pivot p * lowerB p
  let upperCross := fun p ↦
    sixNodeSignedEndpointUpperRawRecoveryUnit
          lam center gamma beta pivot p *
      sixNodeSignedEndpointUpperRawOppositeRecoveryUnit
          lam center gamma beta pivot p * upperB p
  have hlowerCrossContinuous : ContinuousAt lowerCross 0 :=
    (hlowerUnitContinuous.self_of_nhds.mul
      hlowerOppContinuous.self_of_nhds).mul
        hlowerBContinuous.self_of_nhds
  have hupperCrossContinuous : ContinuousAt upperCross 0 :=
    (hupperUnitContinuous.self_of_nhds.mul
      hupperOppContinuous.self_of_nhds).mul
        hupperBContinuous.self_of_nhds
  let crossBound := max (|lowerCross 0| + 1) (|upperCross 0| + 1)
  have hcrossBound : 0 ≤ crossBound :=
    (by positivity : 0 ≤ |lowerCross 0| + 1).trans (le_max_left _ _)
  have hlowerAbs := (continuous_abs.tendsto (lowerCross 0)).comp
    hlowerCrossContinuous.tendsto
  have hupperAbs := (continuous_abs.tendsto (upperCross 0)).comp
    hupperCrossContinuous.tendsto
  have hlowerBound : ∀ᶠ p in nhds 0,
      |lowerCross p| ≤ crossBound := by
    have hlt : ∀ᶠ p in nhds 0,
        |lowerCross p| < |lowerCross 0| + 1 :=
      (tendsto_order.1 hlowerAbs).2 _ (by linarith)
    exact hlt.mono fun _ hp ↦ hp.le.trans (le_max_left _ _)
  have hupperBound : ∀ᶠ p in nhds 0,
      |upperCross p| ≤ crossBound := by
    have hlt : ∀ᶠ p in nhds 0,
        |upperCross p| < |upperCross 0| + 1 :=
      (tendsto_order.1 hupperAbs).2 _ (by linarith)
    exact hlt.mono fun _ hp ↦ hp.le.trans (le_max_right _ _)
  have hlowerGood : ∀ᶠ p in nhds 0,
      TwoFaceLowerLocalColonGood lam center gamma beta pivot
        lowerA lowerB crossBound p := by
    filter_upwards [hlowerAContinuous, hlowerBContinuous,
      hlowerUnitContinuous, hlowerOppContinuous,
      hlowerRegularizedContinuous, hlowerUnitNe, hlowerFixed,
      hlowerColon, hlowerBound] with p hA hB hunit hopp hreg hne hfix
        hcolon hbound
    exact {
      A_continuous := hA
      B_continuous := hB
      unit_continuous := hunit
      opposite_unit_continuous := hopp
      regularized_continuous := hreg
      unit_ne := hne
      fixed := hfix
      colon := hcolon
      transverse_bound := by simpa only [lowerCross] using hbound }
  have hupperGood : ∀ᶠ p in nhds 0,
      TwoFaceUpperLocalColonGood lam center gamma beta pivot
        upperA upperB crossBound p := by
    filter_upwards [hupperAContinuous, hupperBContinuous,
      hupperUnitContinuous, hupperOppContinuous,
      hupperRegularizedContinuous, hupperUnitNe, hupperFixed,
      hupperColon, hupperBound] with p hA hB hunit hopp hreg hne hfix
        hcolon hbound
    exact {
      A_continuous := hA
      B_continuous := hB
      unit_continuous := hunit
      opposite_unit_continuous := hopp
      regularized_continuous := hreg
      unit_ne := hne
      fixed := hfix
      colon := hcolon
      transverse_bound := by simpa only [upperCross] using hbound }
  obtain ⟨VLower, hVLowerSub, hVLowerOpen, hzeroLower⟩ :=
    mem_nhds_iff.mp hlowerGood
  obtain ⟨VUpper, hVUpperSub, hVUpperOpen, hzeroUpper⟩ :=
    mem_nhds_iff.mp hupperGood
  let lowerSource := sixNodeSignedEndpointLowerRawAmbientSource
    center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
  let upperSource := sixNodeSignedEndpointUpperRawAmbientSource
    center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
  let U : Set (Fin 6 → ℝ) :=
    lowerSource ⁻¹' VLower ∩ upperSource ⁻¹' VUpper
  have hUopen : IsOpen U :=
    (hVLowerOpen.preimage
      (continuous_sixNodeSignedEndpointLowerRawAmbientSource
        center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp
          hcenterSum)).inter
      (hVUpperOpen.preimage
        (continuous_sixNodeSignedEndpointUpperRawAmbientSource
          center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp
            hcenterSum))
  have hcenterU : center ∈ U := by
    constructor
    · change lowerSource center ∈ VLower
      simpa only [lowerSource,
        sixNodeSignedEndpointLowerRawAmbientSource_self] using hzeroLower
    · change upperSource center ∈ VUpper
      simpa only [upperSource,
        sixNodeSignedEndpointUpperRawAmbientSource_self] using hzeroUpper
  refine ⟨U, hUopen, hcenterU, crossBound, hcrossBound, ?_⟩
  intro phi target htargetSum htargetNonneg htargetDet htargetEnergy
    htargetDetNext htargetEnergyNext htargetFixed hwSum hwNonneg hw htargetU
  let pLower := sixNodeSignedEndpointLowerRawSourceOfWeight
    center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
      target htargetSum
  let pUpper := sixNodeSignedEndpointUpperRawSourceOfWeight
    center gamma beta pivot hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
      target htargetSum
  have hpLowerV : pLower ∈ VLower := by
    have heq : lowerSource target = pLower := by
      simpa only [lowerSource, pLower] using
        sixNodeSignedEndpointLowerRawAmbientSource_eq_sourceOfWeight
          hcenterGamma hcenterBeta hgb hgp hbp hcenterSum htargetSum
    rw [← heq]
    exact htargetU.1
  have hpUpperV : pUpper ∈ VUpper := by
    have heq : upperSource target = pUpper := by
      simpa only [upperSource, pUpper] using
        sixNodeSignedEndpointUpperRawAmbientSource_eq_sourceOfWeight
          hcenterGamma hcenterBeta hgb hgp hbp hcenterSum htargetSum
    rw [← heq]
    exact htargetU.2
  have hlowerAt : ∀ᶠ p in nhds pLower,
      TwoFaceLowerLocalColonGood lam center gamma beta pivot
        lowerA lowerB crossBound p :=
    Filter.mem_of_superset (hVLowerOpen.mem_nhds hpLowerV) hVLowerSub
  have hupperAt : ∀ᶠ p in nhds pUpper,
      TwoFaceUpperLocalColonGood lam center gamma beta pivot
        upperA upperB crossBound p :=
    Filter.mem_of_superset (hVUpperOpen.mem_nhds hpUpperV) hVUpperSub
  have hlowerTarget := hlowerAt.self_of_nhds
  have hupperTarget := hupperAt.self_of_nhds
  have hweightLower :
      sixNodeSignedEndpointWeight center gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack pLower) = target := by
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hcenterGamma hcenterBeta hgb hgp hbp hcenterSum htargetSum
        (htargetNonneg gamma) (htargetNonneg beta)
    simpa only [pLower, sixNodeSignedEndpointLowerRawSourceOfWeight,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hweightUpper :
      sixNodeSignedEndpointWeight center gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack pUpper) = target := by
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hcenterGamma hcenterBeta hgb hgp hbp hcenterSum htargetSum
        (htargetNonneg gamma) (htargetNonneg beta)
    simpa only [pUpper, sixNodeSignedEndpointUpperRawSourceOfWeight,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hnormal : sixNodeExplicitFactorNormal lam target = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hord.injective htargetDet htargetEnergy htargetDetNext
        htargetEnergyNext htargetFixed).2.2
  have hlowerPrimaryNormal :
      sixNodeSignedEndpointLowerRawPrimaryNormal
        lam center gamma beta pivot pLower = 0 := by
    unfold sixNodeSignedEndpointLowerRawPrimaryNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [hweightLower, hnormal]
    simp
  have hlowerOppositeNormal :
      sixNodeSignedEndpointLowerRawOppositeNormal
        lam center gamma beta pivot pLower = 0 := by
    unfold sixNodeSignedEndpointLowerRawOppositeNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [hweightLower, hnormal]
    simp
  have hupperPrimaryNormal :
      sixNodeSignedEndpointUpperRawPrimaryNormal
        lam center gamma beta pivot pUpper = 0 := by
    unfold sixNodeSignedEndpointUpperRawPrimaryNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [hweightUpper, hnormal]
    simp
  have hupperOppositeNormal :
      sixNodeSignedEndpointUpperRawOppositeNormal
        lam center gamma beta pivot pUpper = 0 := by
    unfold sixNodeSignedEndpointUpperRawOppositeNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [hweightUpper, hnormal]
    simp
  have hlowerAeq :
      sixNodeSignedEndpointLowerRawRecoveryUnit
            lam center gamma beta pivot pLower * lowerA pLower =
        sixNodeSignedEndpointLowerRawRegularizedPrincipal
          lam center gamma beta pivot pLower := by
    rw [hlowerTarget.fixed hlowerPrimaryNormal hlowerOppositeNormal]
    unfold sixNodeSignedEndpointLowerRawRecoveredPrimary
    field_simp [hlowerTarget.unit_ne]
  have hupperAeq :
      sixNodeSignedEndpointUpperRawRecoveryUnit
            lam center gamma beta pivot pUpper * upperA pUpper =
        sixNodeSignedEndpointUpperRawRegularizedPrincipal
          lam center gamma beta pivot pUpper := by
    rw [hupperTarget.fixed hupperPrimaryNormal hupperOppositeNormal]
    unfold sixNodeSignedEndpointUpperRawRecoveredPrimary
    field_simp [hupperTarget.unit_ne]
  exact data.nonempty_actualPrimarySubsequenceWitnessData_of_twoFace_localRawColons_at
    phi hord hgamma hbeta hcenterGamma hcenterBeta hgb hgp hbp hcenterSum
      htargetSum hwSum hwNonneg hw lowerA lowerB upperA upperB crossBound
      hcrossBound hlowerTarget.A_continuous hupperTarget.A_continuous
      hlowerTarget.unit_continuous hupperTarget.unit_continuous
      hlowerTarget.regularized_continuous
      hupperTarget.regularized_continuous hlowerAeq hupperAeq
      (hlowerAt.mono fun _ hp ↦ hp.colon)
      (hupperAt.mono fun _ hp ↦ hp.colon)
      (hlowerAt.mono fun _ hp ↦ hp.transverse_bound)
      (hupperAt.mono fun _ hp ↦ hp.transverse_bound)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
