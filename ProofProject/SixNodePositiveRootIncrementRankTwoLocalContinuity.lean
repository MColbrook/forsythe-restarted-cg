module

public import ProofProject.SixNodeOneFaceRetainedRootRankTwoLocalContinuity
public import ProofProject.SixNodePositiveLinearGcdRegularSquare

@[expose] public section


/-!
# Actual-primary root colons on a positive rank-two cluster

This file works in the affine probability tangent at a positive fixed-sheet
weight. It uses the current and exact-return recovered roots. After
division by the nonvanishing labelled spectral gap, the exact first root jet
is the regularized primary coefficient. The common-zero corner jet
and rank two of the two current moving normals therefore give locally
continuous primary/transverse colons for both roots.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 14000000

def sixNodePositiveTangentCurrentLowerRoot
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeExplicitRecoveredQuadraticCoefficients lam
      (sixNodeProbabilityAffineChart base z))

def sixNodePositiveTangentCurrentUpperRoot
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeExplicitRecoveredQuadraticCoefficients lam
      (sixNodeProbabilityAffineChart base z))

def sixNodePositiveTangentReturnedLowerRoot
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeExplicitRecoveredQuadraticCoefficients lam
      (threeStepWeightReturn lam (sixNodeProbabilityAffineChart base z)))

def sixNodePositiveTangentReturnedUpperRoot
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeExplicitRecoveredQuadraticCoefficients lam
      (threeStepWeightReturn lam (sixNodeProbabilityAffineChart base z)))

def sixNodePositiveTangentLowerRootIncrement
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodePositiveTangentReturnedLowerRoot lam base z -
    sixNodePositiveTangentCurrentLowerRoot lam base z

def sixNodePositiveTangentUpperRootIncrement
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodePositiveTangentReturnedUpperRoot lam base z -
    sixNodePositiveTangentCurrentUpperRoot lam base z

def sixNodePositiveTangentLowerRootGapNormalizedIncrement
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodePositiveTangentLowerRootIncrement lam base z /
    sixNodeLowerRootGapWeight lam
      (sixNodePositiveTangentCurrentLowerRoot lam base z)

def sixNodePositiveTangentUpperRootGapNormalizedIncrement
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodePositiveTangentUpperRootIncrement lam base z /
    sixNodeUpperRootGapWeight lam
      (sixNodePositiveTangentCurrentUpperRoot lam base z)

def sixNodePositiveTangentLowerRootRegularizedPrincipal
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeLowerRootRegularizedPrincipalCoefficient lam
    (sixNodeProbabilityAffineChart base z)
    (sixNodePositiveTangentCurrentLowerRoot lam base z)
    (sixNodePositiveTangentCurrentUpperRoot lam base z)

def sixNodePositiveTangentUpperRootRegularizedPrincipal
    (lam base : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : ℝ :=
  sixNodeUpperRootRegularizedPrincipalCoefficient lam
    (sixNodeProbabilityAffineChart base z)
    (sixNodePositiveTangentCurrentLowerRoot lam base z)
    (sixNodePositiveTangentCurrentUpperRoot lam base z)

theorem positiveTangent_currentRoots_origin_eq
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    sixNodePositiveTangentCurrentLowerRoot lam base 0 = rho ∧
      sixNodePositiveTangentCurrentUpperRoot lam base 0 = sigma := by
  have hk0 : sixNodeExplicitRecoveredQuadraticCoefficients lam base 0 =
      rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam base).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : sixNodeExplicitRecoveredQuadraticCoefficients lam base 1 =
      -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  constructor
  · simpa [sixNodePositiveTangentCurrentLowerRoot] using
      sixNodeLowerRootOfCoefficients_eq hk0 hk1 hrs
  · simpa [sixNodePositiveTangentCurrentUpperRoot] using
      sixNodeUpperRootOfCoefficients_eq hk0 hk1 hrs

theorem positiveTangent_discriminant_base_ne
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam base) ≠ 0 := by
  have hk0 : sixNodeExplicitRecoveredQuadraticCoefficients lam base 0 =
      rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam base).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : sixNodeExplicitRecoveredQuadraticCoefficients lam base 1 =
      -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  rw [sixNodeQuadraticDiscriminant, hk0, hk1]
  have : (-(rho + sigma)) ^ 2 - 4 * (rho * sigma) =
      (sigma - rho) ^ 2 := by ring
  rw [this]
  exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')

/-- Smoothness of the two current roots, both exact root increments, both
gap-normalized increments, and both regularized primary coefficients at a
positive regular fixed-sheet base. -/
theorem contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma ≠ 0) :
    ContDiffAt ℝ ⊤
        (sixNodePositiveTangentCurrentLowerRoot lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentCurrentUpperRoot lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentLowerRootIncrement lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentUpperRootIncrement lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentLowerRootRegularizedPrincipal lam base) 0 ∧
      ContDiffAt ℝ ⊤
        (sixNodePositiveTangentUpperRootRegularizedPrincipal lam base) 0 := by
  let W : SixNodeProbabilityTangent → Fin 6 → ℝ :=
    sixNodeProbabilityAffineChart base
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : SixNodeProbabilityTangent ↦ base) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun z : SixNodeProbabilityTangent ↦ base + z.1) 0
    simpa using hconst.add hsub
  have hcoeff : ContDiffAt ℝ ⊤
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) base := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy j
  have hcoeffW : ContDiffAt ℝ ⊤
      (fun z ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam (W z)) 0 :=
    (by
      have hcoeffAt : ContDiffAt ℝ ⊤
          (sixNodeExplicitRecoveredQuadraticCoefficients lam) (W 0) := by
        simpa [W] using hcoeff
      exact hcoeffAt.comp 0 hW)
  have hdisc := positiveTangent_discriminant_base_ne hK hrs
  have hlowerRoot : ContDiffAt ℝ ⊤
      (sixNodePositiveTangentCurrentLowerRoot lam base) 0 := by
    change ContDiffAt ℝ ⊤
      (sixNodeLowerRootOfCoefficients ∘
        fun z ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam (W z)) 0
    have hout : ContDiffAt ℝ ⊤ sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (W 0)) := by
      simpa [W] using contDiffAt_sixNodeLowerRootOfCoefficients hdisc
    exact hout.comp 0 hcoeffW
  have hupperRoot : ContDiffAt ℝ ⊤
      (sixNodePositiveTangentCurrentUpperRoot lam base) 0 := by
    change ContDiffAt ℝ ⊤
      (sixNodeUpperRootOfCoefficients ∘
        fun z ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam (W z)) 0
    have hout : ContDiffAt ℝ ⊤ sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (W 0)) := by
      simpa [W] using contDiffAt_sixNodeUpperRootOfCoefficients hdisc
    exact hout.comp 0 hcoeffW
  obtain ⟨hlowerDeltaWeight, hupperDeltaWeight⟩ :=
    contDiffAt_sixNodeWeightRootIncrements_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed hK hrs
  have hlowerDelta : ContDiffAt ℝ ⊤
      (sixNodePositiveTangentLowerRootIncrement lam base) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun v : Fin 6 → ℝ ↦
        sixNodeLowerRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam
              (threeStepWeightReturn lam v)) -
          sixNodeLowerRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) ∘ W) 0
    have hout : ContDiffAt ℝ ⊤
        (fun v : Fin 6 → ℝ ↦
          sixNodeLowerRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam
                (threeStepWeightReturn lam v)) -
            sixNodeLowerRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam v))
        (W 0) := by simpa [W] using hlowerDeltaWeight
    exact hout.comp 0 hW
  have hupperDelta : ContDiffAt ℝ ⊤
      (sixNodePositiveTangentUpperRootIncrement lam base) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun v : Fin 6 → ℝ ↦
        sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam
              (threeStepWeightReturn lam v)) -
          sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) ∘ W) 0
    have hout : ContDiffAt ℝ ⊤
        (fun v : Fin 6 → ℝ ↦
          sixNodeUpperRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam
                (threeStepWeightReturn lam v)) -
            sixNodeUpperRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam v))
        (W 0) := by simpa [W] using hupperDeltaWeight
    exact hout.comp 0 hW
  obtain ⟨hrho0, hsigma0⟩ := positiveTangent_currentRoots_origin_eq hK hrs
  have hlowerGapSmooth : ContDiffAt ℝ ⊤
      (fun z ↦ sixNodeLowerRootGapWeight lam
        (sixNodePositiveTangentCurrentLowerRoot lam base z)) 0 := by
    dsimp only [sixNodeLowerRootGapWeight]
    fun_prop
  have hupperGapSmooth : ContDiffAt ℝ ⊤
      (fun z ↦ sixNodeUpperRootGapWeight lam
        (sixNodePositiveTangentCurrentUpperRoot lam base z)) 0 := by
    dsimp only [sixNodeUpperRootGapWeight]
    fun_prop
  have hlowerNorm : ContDiffAt ℝ ⊤
      (sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base) 0 := by
    change ContDiffAt ℝ ⊤ (fun z ↦
      sixNodePositiveTangentLowerRootIncrement lam base z /
        sixNodeLowerRootGapWeight lam
          (sixNodePositiveTangentCurrentLowerRoot lam base z)) 0
    apply hlowerDelta.div hlowerGapSmooth
    simpa only [hrho0] using hlowerGap
  have hupperNorm : ContDiffAt ℝ ⊤
      (sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base) 0 := by
    change ContDiffAt ℝ ⊤ (fun z ↦
      sixNodePositiveTangentUpperRootIncrement lam base z /
        sixNodeUpperRootGapWeight lam
          (sixNodePositiveTangentCurrentUpperRoot lam base z)) 0
    apply hupperDelta.div hupperGapSmooth
    simpa only [hsigma0] using hupperGap
  have hstate : ContDiffAt ℝ ⊤ (fun z ↦
      (W z, (sixNodePositiveTangentCurrentLowerRoot lam base z,
        sixNodePositiveTangentCurrentUpperRoot lam base z))) 0 :=
    hW.prodMk (hlowerRoot.prodMk hupperRoot)
  have hstate0 :
      (W 0, (sixNodePositiveTangentCurrentLowerRoot lam base 0,
        sixNodePositiveTangentCurrentUpperRoot lam base 0)) =
      (base, (rho, sigma)) := by simp [W, hrho0, hsigma0]
  have hlowerPrincipal : ContDiffAt ℝ ⊤
      (sixNodePositiveTangentLowerRootRegularizedPrincipal lam base) 0 := by
    have hout := contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy hrs.ne
    rw [← hstate0] at hout
    exact hout.comp 0 hstate
  have hupperPrincipal : ContDiffAt ℝ ⊤
      (sixNodePositiveTangentUpperRootRegularizedPrincipal lam base) 0 := by
    have hout := contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy hrs.ne
    rw [← hstate0] at hout
    exact hout.comp 0 hstate
  exact ⟨hlowerRoot, hupperRoot, hlowerDelta, hupperDelta,
    hlowerNorm, hupperNorm, hlowerPrincipal, hupperPrincipal⟩

end

end ProofProject
