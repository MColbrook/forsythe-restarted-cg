module

public import ProofProject.SixNodeOrbitBoundaryDividedRootIncrement
public import ProofProject.SixNodeOrbitMovingBaseChartConstructor
public import ProofProject.SixNodeJointFactorChart

@[expose] public section


/-!
# Joint-chart boundary control for the six-node orbit

The fibrewise moving-base inverse is not needed to represent an actual orbit
point. A compact family of clean fixed bases is covered by finitely many
ordinary joint charts, and one of those charts reconstructs each sufficiently
small base/tangent pair exactly. These charts give a
chart-free version of the divided root-increment estimates.

Signed boundary division and the two cross-gap remainder estimates are separate hypotheses of the root-increment bounds.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

/-- The phase-zero weight sequence of a shifted exact orbit. -/
def sixNodeEvenOrbitWeight (y : ℕ → Fin 6 → ℝ) (shift n : ℕ) :
    Fin 6 → ℝ :=
  spectralWeight (y (2 * (shift + n)))

theorem sixNodeEvenOrbitWeight_sum
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (n : ℕ) :
    ∑ i : Fin 6, sixNodeEvenOrbitWeight y shift n i = 1 := by
  exact sixNode_evenOrbitWeight_sum hblock (shift + n)

/-- Clean fixed-base realizations of the fixed part of a sequence of factor
coordinates.  This depends only on the weights seen by the
joint chart, rather than on a fibrewise moving-source package. -/
def SixNodeIsCoordinateFixedBase
    (lam : Fin 6 → ℝ) (b : SixNodeCleanFixedSheetWeight lam)
    (v : Fin 6 → ℝ) : Prop :=
  sixNodeExplicitFactorCoordinates lam (b : Fin 6 → ℝ) =
    sixNodeFactorCoordinateFixedBase
      (sixNodeExplicitFactorCoordinates lam v)

def SixNodeOrbitJointBaseData
    (lam : Fin 6 → ℝ) (v : ℕ → Fin 6 → ℝ)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam) : Prop :=
  ∀ n, SixNodeIsCoordinateFixedBase lam (base n) (v n)

namespace SixNodeOrbitJointBaseData

theorem base_coordinates_eq
    {lam : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}
    {base : ℕ → SixNodeCleanFixedSheetWeight lam}
    (baseData : SixNodeOrbitJointBaseData lam v base) (n : ℕ) :
    sixNodeExplicitFactorCoordinates lam
        (base n : Fin 6 → ℝ) =
      sixNodeFactorCoordinateFixedBase
        (sixNodeExplicitFactorCoordinates lam (v n)) := by
  exact baseData n

/-- The actual probability tangent from the moving clean base to the orbit
point. -/
def tangent
    {lam : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}
    (hSum : ∀ n, ∑ i : Fin 6, v n i = 1)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam) (n : ℕ) :
    SixNodeProbabilityTangent :=
  sixNodeProbabilityTangentBetween
    (v n)
    (base n : Fin 6 → ℝ)
    (hSum n)
    (base n).property.2.1

/-- The retained quadratic of every clean moving base is exactly the
labelled orbit quadratic. -/
theorem base_quadratic
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam
      (sixNodeEvenOrbitWeight y shift) base) (n : ℕ) :
    sixNodeExplicitRecoveredQuadratic lam
        (base n : Fin 6 → ℝ) =
      (Polynomial.X - Polynomial.C (rho n)) *
        (Polynomial.X - Polynomial.C (sigma n)) := by
  let v := sixNodeEvenOrbitWeight y shift n
  let x := sixNodeExplicitFactorCoordinates lam v
  have hbase := sixNodeExplicitRecoveredQuadratic_eq_factorCoordinateQuadratic
    hord.injective (base n).property.1 x
      (baseData.base_coordinates_eq n)
  have hphase : IsSixNodeCanonicalFactorPhase lam v (data.phase0 n) := by
    simpa only [v, sixNodeEvenOrbitWeight,
      show 2 * (shift + n) = 2 * shift + 2 * n by omega] using
        data.phase0_canonical n
  have hmonic : Polynomial.IsMonicOfDegree
      (sixNodeExplicitRecoveredQuadratic lam v) 2 := by
    rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind
      hord.injective hphase]
    exact (data.phase0 n).secondKind_monic
  have hx := sixNodeFactorCoordinateQuadratic_explicitFactorCoordinates hmonic
  rw [hbase, hx]
  simpa only [v, sixNodeEvenOrbitWeight,
    show 2 * (shift + n) = 2 * shift + 2 * n by omega] using
      data.explicitRecoveredQuadratic_factorization hord n

end SixNodeOrbitJointBaseData

/-- A finite-cover joint-chart selection for every orbit point.  The center
may depend on `n`, but each selected inverse is an ordinary joint inverse,
not the unavailable fibrewise moving-base inverse. -/
def SixNodeJointChartSource
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (center : SixNodeCleanFixedSheetWeight lam)
    (movingBase : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) : Prop :=
  (movingBase, z) ∈
    (sixNodeCleanFixedSheetJointFactorChart hlam center).source

def SixNodeOrbitJointChartData
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {v : ℕ → Fin 6 → ℝ} (hSum : ∀ n, ∑ i : Fin 6, v n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam) : Prop :=
  ∀ n,
    SixNodeJointChartSource hlam (center n)
      (base n : Fin 6 → ℝ)
        (SixNodeOrbitJointBaseData.tangent hSum base n)

/-- Compact finite-cover construction of the joint chart selection.  This
is the source-selection conclusion unavailable for the fibrewise charts. -/
theorem exists_sixNodeOrbitJointChartData_of_compact
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {v : ℕ → Fin 6 → ℝ} (hSum : ∀ n, ∑ i : Fin 6, v n i = 1)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    {K : Set (SixNodeCleanFixedSheetWeight lam)}
    (hK : IsCompact K) (hbaseK : ∀ n, base n ∈ K) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∀ n, ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < ε) →
        ∃ center, SixNodeOrbitJointChartData
          hlam hSum base center) := by
  obtain ⟨ε, hε, hsource⟩ :=
    exists_uniform_sixNodeJointFactorChart_source_radius_of_compact
      hlam hK
  refine ⟨ε, hε, ?_⟩
  intro hsmall
  have hcenter (n : ℕ) : ∃ c ∈ K,
      ∀ z : SixNodeProbabilityTangent, ‖z‖ < ε →
        (((base n : SixNodeCleanFixedSheetWeight lam) :
            Fin 6 → ℝ), z) ∈
            (sixNodeCleanFixedSheetJointFactorChart hlam c).source :=
    hsource (base n) (hbaseK n)
  choose center hcenterK hcenterSource using hcenter
  refine ⟨center, ?_⟩
  intro n
  exact hcenterSource n
    (SixNodeOrbitJointBaseData.tangent hSum base n) (hsmall n)

namespace SixNodeOrbitJointChartData

/-- Exact reconstruction through a selected joint inverse and the root-value
normal fibre. -/
theorem reconstruct_rootValue
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {v : ℕ → Fin 6 → ℝ} (hSum : ∀ n, ∑ i : Fin 6, v n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam v base)
    (joint : SixNodeOrbitJointChartData hlam hSum base center)
    (n : ℕ) {rho sigma : ℝ} (hrs : rho < sigma) :
    sixNodeJointCoordinateWeight hlam
        (center n).property.1
        (center n).property.2.1
        (center n).property.2.2.1
        (center n).property.2.2.2
        (base n : Fin 6 → ℝ)
        (sixNodeRootValueNormalFibre lam
          (base n : Fin 6 → ℝ) rho sigma
          ![(sixNodeFactorCoordinateNormal
              (sixNodeExplicitFactorCoordinates lam (v n))).eval rho,
            (sixNodeFactorCoordinateNormal
              (sixNodeExplicitFactorCoordinates lam (v n))).eval sigma]) =
      v n := by
  have h := sixNodeJointCoordinateWeight_rootValue_recenter_eq_of_source
    hlam
    (center n).property.1
    (center n).property.2.1
    (center n).property.2.2.1
    (center n).property.2.2.2
    (hSum n) (base n).property.2.1
    (sixNodeExplicitFactorCoordinates lam (v n)) rfl
    (baseData.base_coordinates_eq n) hrs (joint n)
  exact h

/-- Actual-orbit specialization of `reconstruct_rootValue`. -/
theorem reconstruct
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam
      (sixNodeEvenOrbitWeight y shift) base)
    (joint : SixNodeOrbitJointChartData hord.injective
      (sixNodeEvenOrbitWeight_sum (shift := shift) hblock) base center)
    (n : ℕ) :
    sixNodeJointCoordinateWeight hord.injective
        (center n).property.1
        (center n).property.2.1
        (center n).property.2.2.1
        (center n).property.2.2.2
        (base n : Fin 6 → ℝ)
        (sixNodeRootValueNormalFibre lam
          (base n : Fin 6 → ℝ) (rho n) (sigma n)
          ![data.lowerIncomingNormal n, data.upperIncomingNormal n]) =
      sixNodeEvenOrbitWeight y shift n := by
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have h := reconstruct_rootValue hord.injective
    (sixNodeEvenOrbitWeight_sum (shift := shift) hblock)
      base center baseData joint n hrs
  have hnormal : sixNodeFactorCoordinateNormal
      (sixNodeExplicitFactorCoordinates lam
        (sixNodeEvenOrbitWeight y shift n)) = data.normal0 n := by
    simpa only [sixNodeEvenOrbitWeight,
      show 2 * (shift + n) = 2 * shift + 2 * n by omega] using
      data.factorCoordinateNormal_eq_normal0 hord.injective hblock n
  rw [hnormal] at h
  simpa [SixNodeOrbitNormalSequenceData.lowerIncomingNormal,
    SixNodeOrbitNormalSequenceData.upperIncomingNormal] using h

end SixNodeOrbitJointChartData

/-- Boundary estimates used in the convergence argument. -/
structure SixNodeActualOrbitDividedRootIncrementEstimates
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma) where
  coefficientRho : ℕ → ℝ
  coefficientSigma : ℕ → ℝ
  lowerRate : ℝ
  upperRate : ℝ
  crossBound : ℝ
  lowerRate_pos : 0 < lowerRate
  upperRate_pos : 0 < upperRate
  crossBound_nonneg : 0 ≤ crossBound
  coefficientRho_le : ∀ n, coefficientRho n ≤ -lowerRate
  coefficientSigma_ge : ∀ n, upperRate ≤ coefficientSigma n
  lower_remainder_bound : ∀ n,
    |data.lowerCombinedNormalContribution n -
        sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
          data.lowerIncomingNormal n| ≤
      crossBound * sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2
  upper_remainder_bound : ∀ n,
    |data.upperCombinedNormalContribution n -
        sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
          data.upperIncomingNormal n| ≤
      crossBound * sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2

/-- Minimal joint-chart analytic control.  Joint reconstruction is available from `joint`; the remaining fields are only coefficient proximity
and the two boundary-divided remainder estimates. -/
def SixNodeJointActualBoundaryDividedRootIncrementControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam) : Type :=
  Σ coefficientRho : ℕ → ℝ, Σ coefficientSigma : ℕ → ℝ,
    { crossBound : ℝ //
    0 ≤ crossBound ∧
    (∀ n,
      |coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2) ∧
    (∀ n,
      |coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) ∧
    (∀ n,
      |data.lowerCombinedNormalContribution n -
          sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
            data.lowerIncomingNormal n| ≤
        crossBound * sixNodeLowerRootGapWeight lam (rho n) *
          sixNodeUpperRootGapWeight lam (sigma n) *
            data.upperIncomingNormal n ^ 2) ∧
    (∀ n,
      |data.upperCombinedNormalContribution n -
          sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
            data.upperIncomingNormal n| ≤
        crossBound * sixNodeUpperRootGapWeight lam (sigma n) *
          sixNodeLowerRootGapWeight lam (rho n) *
            data.lowerIncomingNormal n ^ 2) }

/-- The joint analytic control gives the full chart-free divided estimates
with explicit half-rates. -/
def sixNodeActualOrbitDividedRootIncrementEstimates_of_jointControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (control : SixNodeJointActualBoundaryDividedRootIncrementControl
      hord data base) :
    SixNodeActualOrbitDividedRootIncrementEstimates hord data := by
  rcases control with
    ⟨coefficientRho, coefficientSigma,
      ⟨crossBound, hcross, hRhoClose, hSigmaClose, hLower, hUpper⟩⟩
  refine {
    coefficientRho := coefficientRho
    coefficientSigma := coefficientSigma
    lowerRate := sixNodeLowerRootPrincipalRate lam / 2
    upperRate := sixNodeUpperRootPrincipalRate lam / 2
    crossBound := crossBound
    lowerRate_pos := div_pos (sixNodeLowerRootPrincipalRate_pos hord)
      (by norm_num)
    upperRate_pos := div_pos (sixNodeUpperRootPrincipalRate_pos hord)
      (by norm_num)
    crossBound_nonneg := hcross
    coefficientRho_le := ?_
    coefficientSigma_ge := ?_
    lower_remainder_bound := hLower
    upper_remainder_bound := hUpper }
  · intro n
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord
        (base n).property.1 (base n).property.2.1
        (data.root0 n).2.1 (data.root0 n).2.2).1
    have hclose := (abs_le.mp (hRhoClose n)).2
    linarith
  · intro n
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord
        (base n).property.1 (base n).property.2.1
        (data.root0 n).2.1 (data.root0 n).2.2).2
    have hclose := (abs_le.mp (hSigmaClose n)).1
    linarith

/-- Exact minimal proposition still absent after replacing fibrewise charts
by the finite-cover joint charts. -/
def HasSixNodeJointActualBoundaryDividedRootIncrementControl
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam
      (sixNodeEvenOrbitWeight y shift) base)
    (joint : SixNodeOrbitJointChartData hord.injective
      (sixNodeEvenOrbitWeight_sum (shift := shift) hblock)
        base center) : Prop :=
  Nonempty (SixNodeJointActualBoundaryDividedRootIncrementControl
    hord data base)

end

end ProofProject
