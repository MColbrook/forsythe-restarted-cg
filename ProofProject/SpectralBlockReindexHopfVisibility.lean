module

public import ProofProject.SpectralLeadingFullDerivative
public import ProofProject.SpectralGenericBlockHopfVisibility

@[expose] public section


/-!
# Transfer of generic Hopf visibility to flattened scalar coordinates

The generic algebra is written in reordered `(a,B;u,phi)` coordinates,
whereas the scalar Hopf family uses the flattened state. These
lemmas transfer rotating pairs and recovery visibility across that fixed
coordinate equivalence.
-/

namespace ProofProject

noncomputable section

open Matrix

set_option maxHeartbeats 2000000

@[simp] theorem spectralBlockFlatten_unflatten
    {r : ℕ} (hr : 1 ≤ r) (x : Fin (r + 3) → ℝ) :
    spectralBlockFlatten hr (spectralBlockUnflatten hr x) = x := by
  funext i
  simp [spectralBlockFlatten, spectralBlockUnflatten]

theorem spectralBlockReindexMatrix_mulVec_unflatten
    {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ)
    (x : Fin (r + 3) → ℝ) :
    (spectralBlockReindexMatrix hr M).mulVec
        (spectralBlockUnflatten hr x) =
      spectralBlockUnflatten hr (M.mulVec x) := by
  change (spectralBlockReindexMatrix hr M).mulVecLin
      (spectralBlockUnflatten hr x) =
    spectralBlockUnflatten hr (M.mulVecLin x)
  rw [spectralBlockReindexMatrix, Matrix.mulVecLin_reindex]
  have hin : LinearMap.funLeft ℝ ℝ
      (spectralBlockStateEquiv hr).symm
      (spectralBlockUnflatten hr x) = x := by
    funext j
    simp [LinearMap.funLeft_apply, spectralBlockUnflatten]
  funext i
  simp [hin, LinearMap.comp_apply, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, spectralBlockUnflatten]

theorem spectralBlockUnflatten_ne_zero
    {r : ℕ} (hr : 1 ≤ r) {x : Fin (r + 3) → ℝ}
    (hx : x ≠ 0) : spectralBlockUnflatten hr x ≠ 0 := by
  intro h
  apply hx
  rw [← spectralBlockFlatten_unflatten hr x, h]
  rfl

/-- If the reindexed physical matrix is the generic block,
then every nontrivial physical pure-Hopf pair is visible in flattened
recovery coordinate zero. -/
theorem spectralReindexedGenericBlock_hopfPair_recovery_visible
    {r : ℕ} (hr : 2 ≤ r)
    (M : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ)
    (k p : ℝ) (q : Fin (r - 1) → ℝ) (ac : Fin 2 → ℝ)
    (W : Fin (r - 1) → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → Fin (r - 1) → ℝ)
    (hblock : spectralBlockReindexMatrix (by omega : 1 ≤ r) M =
      spectralGenericBlockJacobian k p q ac W ell D)
    (hk : k ≠ 0) (omega : ℝ) (homega : 0 < omega)
    (u v : Fin (r + 3) → ℝ) (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : M.mulVec u = (-omega) • v)
    (hv : M.mulVec v = omega • u)
    (huniversal :
      (spectralGenericCriticalThetaMatrix
        k p q ac W ell D).mulVec
          spectralCriticalUniversalThetaVector =
        (2 : ℝ) • spectralCriticalUniversalThetaVector) :
    u 0 ≠ 0 ∨ v 0 ≠ 0 := by
  let hro : 1 ≤ r := by omega
  let ub := spectralBlockUnflatten hro u
  let vb := spectralBlockUnflatten hro v
  have hubNonzero : ub ≠ 0 ∨ vb ≠ 0 := by
    rcases hnonzero with hu' | hv'
    · exact Or.inl (spectralBlockUnflatten_ne_zero hro hu')
    · exact Or.inr (spectralBlockUnflatten_ne_zero hro hv')
  have hub : (spectralGenericBlockJacobian
      k p q ac W ell D).mulVec ub = (-omega) • vb := by
    rw [← hblock]
    rw [spectralBlockReindexMatrix_mulVec_unflatten, hu]
    funext i
    simp [ub, vb, spectralBlockUnflatten]
  have hvb : (spectralGenericBlockJacobian
      k p q ac W ell D).mulVec vb = omega • ub := by
    rw [← hblock]
    rw [spectralBlockReindexMatrix_mulVec_unflatten, hv]
    funext i
    simp [ub, vb, spectralBlockUnflatten]
  have hvisible := spectralGenericBlock_hopfPair_recovery_visible
    k p q ac W ell D hk omega homega ub vb hubNonzero hub hvb huniversal
  simpa [ub, vb, spectralBlockUnflatten,
    spectralBlockStateEquiv_recovery] using hvisible

/-- One-shot packaging of the generic expected characteristic, physical
recovery visibility, and transverse crossing data in flattened scalar
coordinates. -/
def visibleTransverseHopfLinearDataOfReindexedGenericBlock
    {r : ℕ} (hr : 4 ≤ r)
    (M : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ)
    (k p : ℝ) (q : Fin (r - 1) → ℝ) (ac : Fin 2 → ℝ)
    (W : Fin (r - 1) → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → Fin (r - 1) → ℝ)
    (hblock : spectralBlockReindexMatrix (by omega : 1 ≤ r) M =
      spectralGenericBlockJacobian k p q ac W ell D)
    (hk : k ≠ 0)
    (thetaTrace thetaConstant : ℝ)
    (hchar : M.charpoly =
      scalarHopfExpectedCharpoly r thetaTrace thetaConstant)
    (hdisc : scalarHopfThetaDiscriminant
      thetaTrace thetaConstant < 0)
    (hzero : scalarHopfFunctionalFromTheta
      thetaTrace thetaConstant = 0)
    (huniversal :
      (spectralGenericCriticalThetaMatrix
        k p q ac W ell D).mulVec
          spectralCriticalUniversalThetaVector =
        (2 : ℝ) • spectralCriticalUniversalThetaVector)
    (crossingSpeed : ℝ) (hcrossing : crossingSpeed ≠ 0) :
    VisibleTransverseHopfLinearData (r + 3) := by
  have hvisible : ∀ u v : Fin (r + 3) → ℝ,
      (u ≠ 0 ∨ v ≠ 0) →
      M.mulVec u =
        (-scalarHopfFrequencyFromTheta thetaTrace) • v →
      M.mulVec v =
        scalarHopfFrequencyFromTheta thetaTrace • u →
      u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    intro u v hnonzero hu hv
    exact spectralReindexedGenericBlock_hopfPair_recovery_visible
      (Nat.le_trans (by omega : 2 ≤ 4) hr)
      M k p q ac W ell D hblock hk
      (scalarHopfFrequencyFromTheta thetaTrace)
      (scalarHopfFrequencyFromTheta_spec hdisc hzero).1
      u v hnonzero hu hv huniversal
  exact visibleTransverseHopfLinearDataOfExpectedCharpoly
    M thetaTrace thetaConstant hchar hdisc hzero 0 hvisible
      crossingSpeed hcrossing

end

end ProofProject
