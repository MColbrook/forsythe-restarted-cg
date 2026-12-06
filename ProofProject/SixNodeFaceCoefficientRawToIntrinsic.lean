module

public import ProofProject.SixNodeFaceCoefficientRawBound
public import ProofProject.SixNodeCompletionFaceCoefficientAndQuotientParallelBoundary

@[expose] public section


/-! # A constant dominating coefficient in the intrinsic source -/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

set_option maxHeartbeats 4000000

theorem faceCoefficientIntrinsic_bounds_of_raw
    {raw a q d v E c M F K : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hE : 0 ≤ E) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (hraw : raw ≤ -c * (d * a ^ 2) + M * (v * d * |a * q|) + F * (v * q ^ 2))
    (habs : |raw| ≤ K * (d * a ^ 2 + v * q ^ 2)) :
    (raw - v * q ^ 2 * F ≤ -c * (d * a ^ 2) + M * (v * d * |a * q|)) ∧
      |raw - v * q ^ 2 * F| ≤ (K + F) * (d * a ^ 2 + v * q ^ 2 + E) := by
  constructor
  · nlinarith
  · calc
      |raw - v * q ^ 2 * F| ≤ |raw| + |v * q ^ 2 * F| := abs_sub _ _
      _ ≤ K * (d * a ^ 2 + v * q ^ 2) + v * q ^ 2 * F := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hv (sq_nonneg _)) hF)]
        exact add_le_add habs le_rfl
      _ ≤ (K + F) * (d * a ^ 2 + v * q ^ 2 + E) := by
        nlinarith [mul_nonneg hF (mul_nonneg hd (sq_nonneg a)),
          mul_nonneg (add_nonneg hK hF) hE]

namespace SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]
  {lam : iota → ℝ} {y : ℕ → iota → ℝ}

theorem upperFaceCoefficientIntrinsicData_of_uniform_raw_bounds
    (hlam : Function.Injective lam) (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {c M F K : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (hraw : ∀ᶠ n in atTop, data.faceCoefficientRawBoundAt true c M F K n) :
    Nonempty (SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn data) := by
  have hbounds : ∀ᶠ n in atTop,
      (sixNodeUpperExceptionalFaceCoefficientIntrinsicSource hlam completion hcard N data (fun _ ↦ F) n ≤
        -c * (sixNodeUpperExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) rho n * data.upperExceptionalPhysicalA n ^ 2) +
          M * (sixNodeUpperExceptionalOmittedMass hlam completion hcard N n *
            sixNodeUpperExceptionalPivotDissipation (orderedCompletionSpectrum hlam completion hcard) rho n *
            |data.upperExceptionalPhysicalA n * data.upperExceptionalPhysicalQ n|)) ∧
      |sixNodeUpperExceptionalFaceCoefficientIntrinsicSource hlam completion hcard N data (fun _ ↦ F) n| ≤
        (K + F) * sixNodeUpperExceptionalTailEnergy hlam completion hcard N data n := by
    filter_upwards [hraw] with n hn
    have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass hlam completion hcard N n := by
      have hp := (data.block n).weight_positive (0 : Fin 4) 4
      simpa [sixNodeUpperExceptionalOmittedMass, sixNodeCanonicalWeightOrbit] using hp.le
    have hE : 0 ≤ weightOutsideMass completion.completion (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hbound := faceCoefficientIntrinsic_bounds_of_raw
      (data.upperExceptionalPivotDissipation_nonnegative n) hv hE hF hK hn.1 hn.2
    unfold sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
    rw [data.upperExceptionalExternalPhysicalQSlice_zero_eq_returned hlam completion hcard n]
    exact hbound
  exact ⟨{
    f₂ := fun _ ↦ F
    f₂_bounded := ⟨F, hF, Filter.Eventually.of_forall fun _ ↦ (abs_of_nonneg hF).le⟩
    cIntrinsic := c
    sourceCoeff := M
    intrinsicAbsCoeff := K + F
    cIntrinsic_pos := hc
    sourceCoeff_nonnegative := hM
    intrinsicAbsCoeff_nonnegative := add_nonneg hK hF
    intrinsic := hbounds.mono fun _ h ↦ h.1
    intrinsic_abs := hbounds.mono fun _ h ↦ h.2
  }⟩

theorem lowerFaceCoefficientIntrinsicData_of_uniform_raw_bounds
    (hlam : Function.Injective lam) (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {c M F K : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (hraw : ∀ᶠ n in atTop, data.faceCoefficientRawBoundAt false c M F K n) :
    Nonempty (SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn data) := by
  have hbounds : ∀ᶠ n in atTop,
      (sixNodeLowerExceptionalFaceCoefficientIntrinsicSource hlam completion hcard N data (fun _ ↦ F) n ≤
        -c * (sixNodeLowerExceptionalPivotDissipation
          (orderedCompletionSpectrum hlam completion hcard) sigma n * data.lowerExceptionalPhysicalA n ^ 2) +
          M * (sixNodeLowerExceptionalOmittedMass hlam completion hcard N n *
            sixNodeLowerExceptionalPivotDissipation (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |data.lowerExceptionalPhysicalA n * data.lowerExceptionalPhysicalQ n|)) ∧
      |sixNodeLowerExceptionalFaceCoefficientIntrinsicSource hlam completion hcard N data (fun _ ↦ F) n| ≤
        (K + F) * sixNodeLowerExceptionalTailEnergy hlam completion hcard N data n := by
    filter_upwards [hraw] with n hn
    have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass hlam completion hcard N n := by
      have hp := (data.block n).weight_positive (0 : Fin 4) 1
      simpa [sixNodeLowerExceptionalOmittedMass, sixNodeCanonicalWeightOrbit] using hp.le
    have hE : 0 ≤ weightOutsideMass completion.completion (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hbound := faceCoefficientIntrinsic_bounds_of_raw
      (data.lowerExceptionalPivotDissipation_nonnegative n) hv hE hF hK hn.1 hn.2
    unfold sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
    rw [data.lowerExceptionalExternalPhysicalQSlice_zero_eq_returned hlam completion hcard n]
    exact hbound
  exact ⟨{
    f₂ := fun _ ↦ F
    f₂_bounded := ⟨F, hF, Filter.Eventually.of_forall fun _ ↦ (abs_of_nonneg hF).le⟩
    cIntrinsic := c
    sourceCoeff := M
    intrinsicAbsCoeff := K + F
    cIntrinsic_pos := hc
    sourceCoeff_nonnegative := hM
    intrinsicAbsCoeff_nonnegative := add_nonneg hK hF
    intrinsic := hbounds.mono fun _ h ↦ h.1
    intrinsic_abs := hbounds.mono fun _ h ↦ h.2
  }⟩

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
