module

public import ProofProject.SixNodeCompletionIncomingNormalErrors
public import ProofProject.SixNodeCompletionRootRecovery
public import ProofProject.SixNodeRegularPseudoOrbitRoots

@[expose] public section


/-!
# Geometric labelled-root and incoming-normal errors

The completion retraction is geometrically close to its exact face return
when no neutral external mode survives.  Uniform regular-compact Lipschitz
bounds transfer that estimate first to the separated labelled roots and then
to the two incoming affine normals.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

private theorem explicitReturnedQuadratic_factorization
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (hlam : Function.Injective lam)
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) :
    sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam (w n)) =
      (X - C (rhoReturn n)) * (X - C (sigmaReturn n)) := by
  have hphase2 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightReturn lam (w n)) (data.block n).phase2 := by
    simpa [threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase2_canonical
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hphase2]
  exact monicQuadratic_eq_of_returnedRootPair
    (data.block n).phase2.secondKind_monic (data.rootReturn n).1

/-- On a fixed transition compact, a geometric weight pseudo-defect gives
one common geometric envelope for both labelled-root errors and both
incoming-normal errors. -/
theorem exists_geometric_root_and_incomingNormalError_bounds
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {delta energy D theta : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hD : 0 ≤ D) (htheta : 0 ≤ theta)
    (hnext : ∀ n,
      w (n + 1) ∈ threeStepWeightTransitionCompact lam delta energy)
    (hreturn : ∀ n,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightTransitionCompact lam delta energy)
    (hdefect : ∀ n,
      dist (w (n + 1)) (threeStepWeightReturn lam (w n)) ≤
        D * theta ^ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, |rho (n + 1) - rhoReturn n| ≤ C * theta ^ n) ∧
      (∀ n, |sigma (n + 1) - sigmaReturn n| ≤ C * theta ^ n) ∧
      (∀ n, |data.lowerIncomingNormalError n| ≤ C * theta ^ n) ∧
      ∀ n, |data.upperIncomingNormalError n| ≤ C * theta ^ n := by
  obtain ⟨Kroot, hKroot, hrootRho, hrootSigma⟩ :=
    exists_bound_sixNode_rootErrors_of_regular_weight_pseudoorbit
      hord hdelta henergy
      (fun n ↦ (hnext n).1) (fun n ↦ (hreturn n).1)
      (fun n ↦ ⟨(data.root0 n).2.1.1.le,
        (data.root0 n).2.1.2.le⟩)
      (fun n ↦ ⟨(data.root0 n).2.2.1.le,
        (data.root0 n).2.2.2.le⟩)
      (fun n ↦ ⟨(data.rootReturn n).2.1.1.le,
        (data.rootReturn n).2.1.2.le⟩)
      (fun n ↦ ⟨(data.rootReturn n).2.2.1.le,
        (data.rootReturn n).2.2.2.le⟩)
      (data.explicitRecoveredQuadratic_factorization hord.injective)
      (explicitReturnedQuadratic_factorization hord.injective data)
  obtain ⟨Knormal, hKnormal, hnormalRho, hnormalSigma⟩ :=
    data.exists_bound_abs_incomingNormalErrors_of_transitionCompact
      hord.injective hdelta henergy hnext hreturn
  let Croot : ℝ := Kroot * D
  let Cnormal : ℝ := Knormal * (D + Kroot * D)
  let C : ℝ := max Croot Cnormal
  have hCroot : 0 ≤ Croot := mul_nonneg hKroot hD
  have hCnormal : 0 ≤ Cnormal := by
    exact mul_nonneg hKnormal
      (add_nonneg hD (mul_nonneg hKroot hD))
  have hC : 0 ≤ C := hCroot.trans (le_max_left _ _)
  have hrootRhoGeom (n : ℕ) :
      |rho (n + 1) - rhoReturn n| ≤ Croot * theta ^ n := by
    calc
      _ ≤ Kroot * dist (w (n + 1))
          (threeStepWeightReturn lam (w n)) := hrootRho n
      _ ≤ Kroot * (D * theta ^ n) :=
        mul_le_mul_of_nonneg_left (hdefect n) hKroot
      _ = Croot * theta ^ n := by simp [Croot]; ring
  have hrootSigmaGeom (n : ℕ) :
      |sigma (n + 1) - sigmaReturn n| ≤ Croot * theta ^ n := by
    calc
      _ ≤ Kroot * dist (w (n + 1))
          (threeStepWeightReturn lam (w n)) := hrootSigma n
      _ ≤ Kroot * (D * theta ^ n) :=
        mul_le_mul_of_nonneg_left (hdefect n) hKroot
      _ = Croot * theta ^ n := by simp [Croot]; ring
  have hnormalRhoGeom (n : ℕ) :
      |data.lowerIncomingNormalError n| ≤ Cnormal * theta ^ n := by
    calc
      _ ≤ Knormal *
          (dist (w (n + 1)) (threeStepWeightReturn lam (w n)) +
            |rho (n + 1) - rhoReturn n|) := hnormalRho n
      _ ≤ Knormal *
          (D * theta ^ n + Croot * theta ^ n) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hdefect n) (hrootRhoGeom n)) hKnormal
      _ = Cnormal * theta ^ n := by
        simp [Cnormal, Croot]
        ring
  have hnormalSigmaGeom (n : ℕ) :
      |data.upperIncomingNormalError n| ≤ Cnormal * theta ^ n := by
    calc
      _ ≤ Knormal *
          (dist (w (n + 1)) (threeStepWeightReturn lam (w n)) +
            |sigma (n + 1) - sigmaReturn n|) := hnormalSigma n
      _ ≤ Knormal *
          (D * theta ^ n + Croot * theta ^ n) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hdefect n) (hrootSigmaGeom n)) hKnormal
      _ = Cnormal * theta ^ n := by
        simp [Cnormal, Croot]
        ring
  refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hrootRhoGeom n).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg htheta n))
  · intro n
    exact (hrootSigmaGeom n).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg htheta n))
  · intro n
    exact (hnormalRhoGeom n).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg htheta n))
  · intro n
    exact (hnormalSigmaGeom n).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg htheta n))

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
