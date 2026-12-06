module

public import ProofProject.SixNodeExternalMovingPhysicalQ
public import ProofProject.SixNodeCompletionExternalMovingRootConormalLaw

@[expose] public section


/-!
# Regular locus for the moving-root physical coordinates

The moving-root discriminant conditions alone do not state that the returned
root gap used to normalize the exceptional coordinate is nonzero. This file
packages both requirements into the open locus on which the upper
and lower source maps are smooth, and records continuity of all their pure
external partial derivatives. These are the hypotheses consumed by the
generic compact derivative-tube theorem.
-/

namespace ProofProject

noncomputable section

open Set
open scoped Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Regularity for the normalized physical exceptional coordinates: the
moving-root return is regular and its returned root gap is nonzero. -/
def SixNodeExternalReturnedMovingPhysicalQRegular
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : Prop :=
  SixNodeExternalReturnedMovingRootRegular lam eta p ∧
    sixNodeExternalReturnedMovingRootGapJoint lam eta p ≠ 0

/-- The moving-root physical-coordinate regularity locus is open. -/
theorem isOpen_sixNodeExternalReturnedMovingPhysicalQRegular
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (hlam : Function.Injective lam) :
    IsOpen {p : SixNodeExternalReturnPoint κ |
      SixNodeExternalReturnedMovingPhysicalQRegular lam eta p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hregularNhd :
      {q : SixNodeExternalReturnPoint κ |
        SixNodeExternalReturnedMovingRootRegular lam eta q} ∈ nhds p :=
    (isOpen_sixNodeExternalReturnedMovingRootRegular lam eta hlam).mem_nhds hp.1
  have hgapContinuous : ContinuousAt
      (sixNodeExternalReturnedMovingRootGapJoint lam eta) p :=
    (contDiffAt_sixNodeExternalReturnedMovingRootGapJoint
      eta hlam hp.1).continuousAt
  have hgapNhd :
      {q : SixNodeExternalReturnPoint κ |
        sixNodeExternalReturnedMovingRootGapJoint lam eta q ≠ 0} ∈ nhds p := by
    exact hgapContinuous.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds hp.2)
  exact Filter.inter_mem hregularNhd hgapNhd

/-- Every pure external partial of the upper source map is
continuous on a common physical-coordinate regular set. -/
theorem continuousOn_sixNodeExternalReturnedMovingUpperSourceJoint_fderiv_apply
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam)
    {U : Set (SixNodeExternalReturnPoint κ)}
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingPhysicalQRegular lam eta p) (k : κ) :
    ContinuousOn
      (fun p ↦ (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperSourceJoint lam eta) p)
          (sixNodeExternalJointDirection k)) U := by
  intro p hp
  have hC := contDiffAt_sixNodeExternalReturnedMovingUpperSourceJoint
    eta hlam (hregular p hp).1 (hregular p hp).2
  exact (hC.continuousAt_fderiv (by simp)).clm_apply
    (by fun_prop : ContinuousAt
      (fun _ : SixNodeExternalReturnPoint κ ↦
        sixNodeExternalJointDirection k) p)
    |>.continuousWithinAt

/-- Every pure external partial of the lower source map is
continuous on a common physical-coordinate regular set. -/
theorem continuousOn_sixNodeExternalReturnedMovingLowerSourceJoint_fderiv_apply
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam)
    {U : Set (SixNodeExternalReturnPoint κ)}
    (hregular : ∀ p ∈ U,
      SixNodeExternalReturnedMovingPhysicalQRegular lam eta p) (k : κ) :
    ContinuousOn
      (fun p ↦ (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerSourceJoint lam eta) p)
          (sixNodeExternalJointDirection k)) U := by
  intro p hp
  have hC := contDiffAt_sixNodeExternalReturnedMovingLowerSourceJoint
    eta hlam (hregular p hp).1 (hregular p hp).2
  exact (hC.continuousAt_fderiv (by simp)).clm_apply
    (by fun_prop : ContinuousAt
      (fun _ : SixNodeExternalReturnPoint κ ↦
        sixNodeExternalJointDirection k) p)
    |>.continuousWithinAt

end

end ProofProject
