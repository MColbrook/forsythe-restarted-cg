module

public import ProofProject.SixNodeOrbitCombinedRootNormalForm
public import ProofProject.SixNodeMovingSheetOpenness

@[expose] public section


/-!
# Pointwise construction of the six-node moving-base chart

The orbit normal-sequence package already determines the actual factor
coordinate point `(H,K,U)` at every even phase.  If the fixed-base point
`(H,K,0)` is realized by a positive clean weight and the actual weight lies
in that moving base's local-chart source, all fields of
`SixNodeOrbitMovingBaseChartData` follow formally.

This module performs that construction and isolates the exact remaining
pointwise API gap.  No uniform source radius is requested: the missing datum
is only source membership at each individual orbit point.
-/

namespace ProofProject

noncomputable section

open Set Polynomial
open scoped BigOperators

/-- The purely algebraic part of recentering one factor-coordinate point:
the normal-deleted coordinate `(H,K,0)` is realized by a positive,
normalized, coprime fixed-sheet weight. -/
structure SixNodeOrbitPointCleanFixedBase
    (lam : Fin 6 → ℝ) (v : Fin 6 → ℝ) where
  baseWeight : Fin 6 → ℝ
  base_positive : ∀ i, 0 < baseWeight i
  base_sum : ∑ i : Fin 6, baseWeight i = 1
  base_fixed : sixNodeCanonicalCubic lam baseWeight *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam baseWeight)
  base_coprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight))
  base_coordinates :
    sixNodeExplicitFactorCoordinates lam baseWeight =
      sixNodeFactorCoordinateFixedBase
        (sixNodeExplicitFactorCoordinates lam v)

/-- A clean realization of the fixed-base coordinates at one actual orbit
weight, together with the one pointwise local-inverse source membership
needed to reconstruct that weight. -/
structure SixNodeOrbitPointCleanRecenter
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    (v : Fin 6 → ℝ) where
  baseWeight : Fin 6 → ℝ
  point_sum : ∑ i : Fin 6, v i = 1
  base_positive : ∀ i, 0 < baseWeight i
  base_sum : ∑ i : Fin 6, baseWeight i = 1
  base_fixed : sixNodeCanonicalCubic lam baseWeight *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam baseWeight)
  base_coprime : IsCoprime (sixNodeCanonicalCubic lam baseWeight)
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam baseWeight))
  base_coordinates :
    sixNodeExplicitFactorCoordinates lam baseWeight =
      sixNodeFactorCoordinateFixedBase
        (sixNodeExplicitFactorCoordinates lam v)
  overlap : sixNodeProbabilityTangentBetween
      v baseWeight point_sum base_sum ∈
    (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
      hlam base_positive base_sum base_fixed base_coprime).source

/-- Forget the source-membership datum and retain the algebraic clean fixed
base. -/
def SixNodeOrbitPointCleanRecenter.toCleanFixedBase
    {lam : Fin 6 → ℝ} {hlam : Function.Injective lam}
    {v : Fin 6 → ℝ}
    (recenter : SixNodeOrbitPointCleanRecenter lam hlam v) :
    SixNodeOrbitPointCleanFixedBase lam v :=
  { baseWeight := recenter.baseWeight
    base_positive := recenter.base_positive
    base_sum := recenter.base_sum
    base_fixed := recenter.base_fixed
    base_coprime := recenter.base_coprime
    base_coordinates := recenter.base_coordinates }

/-- Adding one pointwise source-membership proof to a clean fixed-base
realization gives the exact witness consumed by the orbit constructor. -/
def SixNodeOrbitPointCleanFixedBase.withOverlap
    {lam : Fin 6 → ℝ} {hlam : Function.Injective lam}
    {v : Fin 6 → ℝ}
    (base : SixNodeOrbitPointCleanFixedBase lam v)
    (hvSum : ∑ i : Fin 6, v i = 1)
    (hoverlap : sixNodeProbabilityTangentBetween
        v base.baseWeight hvSum base.base_sum ∈
      (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
        hlam base.base_positive base.base_sum base.base_fixed
          base.base_coprime).source) :
    SixNodeOrbitPointCleanRecenter lam hlam v :=
  { baseWeight := base.baseWeight
    point_sum := hvSum
    base_positive := base.base_positive
    base_sum := base.base_sum
    base_fixed := base.base_fixed
    base_coprime := base.base_coprime
    base_coordinates := base.base_coordinates
    overlap := hoverlap }

/-- Probability normalization of every even orbit weight is already
unconditional from the spectral-block relation. -/
theorem sixNode_evenOrbitWeight_sum
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) :
    ∑ i : Fin 6, spectralWeight (y (2 * k)) i = 1 := by
  simpa [spectralWeight] using
    isThreeStepSpectralBlock_source_unit (hblock (2 * k))

/-- The recovered quadratic stored in the actual factor-coordinate point is
the actual explicit recovered quadratic. -/
theorem sixNodeFactorCoordinateQuadratic_explicitFactorCoordinates
    {lam v : Fin 6 → ℝ}
    (hK : Polynomial.IsMonicOfDegree
      (sixNodeExplicitRecoveredQuadratic lam v) 2) :
    sixNodeFactorCoordinateQuadratic
        (sixNodeExplicitFactorCoordinates lam v) =
      sixNodeExplicitRecoveredQuadratic lam v := by
  unfold sixNodeFactorCoordinateQuadratic
  apply Polynomial.funext
  intro t
  rw [monicQuadratic_eval_eq_coefficients
      (sixNodeRecoveredQuadratic_isMonicOfDegree
        (sixNodeExplicitFactorCoordinates lam v).2.1),
    monicQuadratic_eval_eq_coefficients hK]
  simp [sixNodeExplicitFactorCoordinates,
    sixNodeExplicitRecoveredQuadraticCoefficients,
    sixNodeRecoveredQuadratic]

/-- The affine normal stored in the actual factor-coordinate point is the
actual explicit affine factor normal, provided the latter has degree at most
one. -/
theorem sixNodeFactorCoordinateNormal_explicitFactorCoordinates
    {lam v : Fin 6 → ℝ}
    (hU : (sixNodeExplicitFactorNormal lam v).natDegree ≤ 1) :
    sixNodeFactorCoordinateNormal
        (sixNodeExplicitFactorCoordinates lam v) =
      sixNodeExplicitFactorNormal lam v := by
  apply Polynomial.ext
  intro k
  by_cases hk0 : k = 0
  · subst k
    simp [sixNodeFactorCoordinateNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients,
      sixNodeAffinePolynomialOfCoefficients]
  by_cases hk1 : k = 1
  · subst k
    simp [sixNodeFactorCoordinateNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients,
      sixNodeAffinePolynomialOfCoefficients]
  · have hk : 1 < k := by omega
    have hk1' : 1 ≠ k := Ne.symm hk1
    have hright : (sixNodeExplicitFactorNormal lam v).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hU.trans_lt hk)
    rw [hright]
    simp [sixNodeFactorCoordinateNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients,
      sixNodeAffinePolynomialOfCoefficients, Polynomial.coeff_X,
      Polynomial.coeff_C, hk0, hk1']

namespace SixNodeOrbitNormalSequenceData

/-- At an actual even orbit phase, the explicit affine factor normal is the
phase-zero normal selected by the canonical factor chain. -/
theorem explicitFactorNormal_eq_normal0
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hlam : Function.Injective lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) :
    sixNodeExplicitFactorNormal lam
        (spectralWeight (y (2 * (shift + n)))) = data.normal0 n := by
  have hphase0 := data.phase0_canonical n
  have hphase1 := data.phase1_canonical n
  change IsSixNodeCanonicalFactorPhase lam
      (spectralWeight (y (2 * shift + 2 * n))) (data.phase0 n) at hphase0
  change IsSixNodeCanonicalFactorPhase lam
      (spectralWeight (y (2 * shift + (2 * n + 1)))) (data.phase1 n) at hphase1
  rw [show 2 * shift + 2 * n = 2 * (shift + n) by omega] at hphase0
  rw [show 2 * shift + (2 * n + 1) = 2 * (shift + n) + 1 by omega,
    spectralWeight_eq_threeStepWeightMap
      (hblock (2 * (shift + n)))] at hphase1
  exact sixNodeExplicitFactorNormal_eq
    hlam hphase0 hphase1 (data.chain n).1

/-- Consequently, the affine polynomial read from the actual factor
coordinate point is exactly `normal0`. -/
theorem factorCoordinateNormal_eq_normal0
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hlam : Function.Injective lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) :
    sixNodeFactorCoordinateNormal
        (sixNodeExplicitFactorCoordinates lam
          (spectralWeight (y (2 * (shift + n))))) = data.normal0 n := by
  have hdegree : (sixNodeExplicitFactorNormal lam
      (spectralWeight (y (2 * (shift + n))))).natDegree ≤ 1 := by
    rw [data.explicitFactorNormal_eq_normal0 hlam hblock n]
    exact (data.chain n).1.1
  exact (sixNodeFactorCoordinateNormal_explicitFactorCoordinates hdegree).trans
    (data.explicitFactorNormal_eq_normal0 hlam hblock n)

end SixNodeOrbitNormalSequenceData

/-- All algebraic fields and the exact reconstruction field of the moving
base chart are constructed from pointwise clean recenter witnesses.  The
choice is entirely pointwise; no common chart radius or endpoint-uniform
extension is used. -/
noncomputable def sixNodeOrbitMovingBaseChartData_of_pointwiseCleanRecenters
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (hrecenter : ∀ n, Nonempty
      (SixNodeOrbitPointCleanRecenter lam hord.injective
        (spectralWeight (y (2 * (shift + n)))))) :
    SixNodeOrbitMovingBaseChartData lam hord data := by
  let recenter (n : ℕ) : SixNodeOrbitPointCleanRecenter
      lam hord.injective (spectralWeight (y (2 * (shift + n))) ) :=
    Classical.choice (hrecenter n)
  let v (n : ℕ) : Fin 6 → ℝ :=
    spectralWeight (y (2 * (shift + n)))
  let x (n : ℕ) : SixNodeFactorCoordinateSpace :=
    sixNodeExplicitFactorCoordinates lam (v n)
  have hKactual (n : ℕ) :
      sixNodeFactorCoordinateQuadratic (x n) =
        (Polynomial.X - Polynomial.C (rho n)) *
          (Polynomial.X - Polynomial.C (sigma n)) := by
    have hphase := data.phase0_canonical n
    change IsSixNodeCanonicalFactorPhase lam
      (spectralWeight (y (2 * shift + 2 * n))) (data.phase0 n) at hphase
    rw [show 2 * shift + 2 * n = 2 * (shift + n) by omega] at hphase
    have hmonic : Polynomial.IsMonicOfDegree
        (sixNodeExplicitRecoveredQuadratic lam (v n)) 2 := by
      rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind
        hord.injective hphase]
      exact (data.phase0 n).secondKind_monic
    rw [sixNodeFactorCoordinateQuadratic_explicitFactorCoordinates hmonic]
    simpa only [v] using data.explicitRecoveredQuadratic_factorization hord n
  have hreconstruct (n : ℕ) :
      sixNodeActualCoordinateWeight hord.injective
          (recenter n).base_positive (recenter n).base_sum
          (recenter n).base_fixed (recenter n).base_coprime
          (sixNodeRootValueNormalFibre lam (recenter n).baseWeight
            (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n]) =
        v n := by
    have hrs : rho n < sigma n :=
      (data.root0 n).2.1.2.trans
        (hord.2.2.1.trans (data.root0 n).2.2.1)
    have hnormal : sixNodeFactorCoordinateNormal (x n) = data.normal0 n := by
      simpa only [x, v] using
        data.factorCoordinateNormal_eq_normal0 hord.injective hblock n
    have hfibre : sixNodeRootValueNormalFibre lam (recenter n).baseWeight
        (rho n) (sigma n)
        ![data.lowerIncomingNormal n, data.upperIncomingNormal n] = x n := by
      have h := sixNodeRootValueNormalFibre_recenter_coordinates
        lam (recenter n).baseWeight (x n) hrs
          (recenter n).base_coordinates
      dsimp only at h
      rw [hnormal] at h
      simpa [SixNodeOrbitNormalSequenceData.lowerIncomingNormal,
        SixNodeOrbitNormalSequenceData.upperIncomingNormal] using h
    rw [hfibre]
    exact sixNodeActualCoordinateWeight_eq_of_recenter_source
      hord.injective (recenter n).base_positive (recenter n).base_sum
      (recenter n).base_fixed (recenter n).base_coprime
      (recenter n).point_sum (x n) rfl (recenter n).overlap
  exact {
    baseWeight := fun n ↦ (recenter n).baseWeight
    base_positive := fun n ↦ (recenter n).base_positive
    base_sum := fun n ↦ (recenter n).base_sum
    base_fixed := fun n ↦ (recenter n).base_fixed
    base_coprime := fun n ↦ (recenter n).base_coprime
    base_quadratic := by
      intro n
      have hbase := sixNodeExplicitRecoveredQuadratic_eq_factorCoordinateQuadratic
        hord.injective (recenter n).base_positive (x n)
          (recenter n).base_coordinates
      exact hbase.trans (hKactual n)
    reconstruct := by
      intro n
      simpa only [v] using hreconstruct n }

/-- The exact pointwise proposition needed for an unconditional
constructor from the current orbit package. It asks neither for a uniform
radius nor for a boundary extension: at each finite positive orbit point it
only asks that `(H,K,0)` have a clean realization whose own local inverse
contains the tangent back to the actual point. -/
def HasSixNodeOrbitPointwiseCleanRecenters
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ} : Prop :=
  ∀ n, Nonempty
    (SixNodeOrbitPointCleanRecenter lam hord.injective
      (spectralWeight (y (2 * (shift + n)))))

/-- Existential wrapper exposing that this one pointwise proposition is
sufficient for the original moving-base chart structure. -/
theorem nonempty_sixNodeOrbitMovingBaseChartData_of_pointwiseCleanRecenters
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (hrecenter : HasSixNodeOrbitPointwiseCleanRecenters
      (y := y) (shift := shift) hord) :
    Nonempty (SixNodeOrbitMovingBaseChartData lam hord data) :=
  ⟨sixNodeOrbitMovingBaseChartData_of_pointwiseCleanRecenters
    hord hblock data hrecenter⟩

end

end ProofProject
