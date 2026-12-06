module

public import ProofProject.FourNodeWeightRegularity
public import ProofProject.CompactLipschitz

@[expose] public section


/-!
# Compact regular sets of probability weights

Endpoints of the four-node cycle family may have a zero coordinate.  The
correct compact neighborhood therefore records lower bounds only on the
moment determinant and monic energy, never on individual weights.
-/

namespace ProofProject

noncomputable section

open Set Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def twoStepDetSafeSet (lam : ι → ℝ) (delta : ℝ) : Set (ι → ℝ) :=
  {w ∈ stdSimplex ℝ ι | delta ≤ twoMomentDet lam w}

def twoStepRegularCompact (lam : ι → ℝ) (delta energy : ℝ) :
    Set (ι → ℝ) :=
  {w ∈ twoStepDetSafeSet lam delta | energy ≤ twoMonicEnergy lam w}

/-- Weights for which both the present state and its one-step image have the
same determinant and energy margins.  This is exactly the compact domain on
which the two-block return and the `(alpha, defect)` coordinates are `C¹`. -/
def twoStepTransitionCompact (lam : ι → ℝ) (delta energy : ℝ) :
    Set (ι → ℝ) :=
  twoStepRegularCompact lam delta energy ∩
    twoStepWeightMap lam ⁻¹' twoStepRegularCompact lam delta energy

def twoStepDetSafeOpen (lam : ι → ℝ) (delta : ℝ) : Set (ι → ℝ) :=
  {w | delta < twoMomentDet lam w}

def twoStepRegularOpen (lam : ι → ℝ) (delta energy : ℝ) :
    Set (ι → ℝ) :=
  twoStepDetSafeOpen lam delta ∩ twoMonicEnergy lam ⁻¹' Set.Ioi energy

def twoStepTransitionOpen (lam : ι → ℝ) (delta energy : ℝ) :
    Set (ι → ℝ) :=
  twoStepRegularOpen lam delta energy ∩
    twoStepWeightMap lam ⁻¹' twoStepRegularOpen lam delta energy

theorem twoStepRegularCompact_mono
    {lam : ι → ℝ} {delta delta' energy energy' : ℝ}
    (hdelta : delta ≤ delta') (henergy : energy ≤ energy') :
    twoStepRegularCompact lam delta' energy' ⊆
      twoStepRegularCompact lam delta energy := by
  intro w hw
  exact ⟨⟨hw.1.1, hdelta.trans hw.1.2⟩, henergy.trans hw.2⟩

theorem twoStepTransitionCompact_mono
    {lam : ι → ℝ} {delta delta' energy energy' : ℝ}
    (hdelta : delta ≤ delta') (henergy : energy ≤ energy') :
    twoStepTransitionCompact lam delta' energy' ⊆
      twoStepTransitionCompact lam delta energy := by
  intro w hw
  exact ⟨twoStepRegularCompact_mono hdelta henergy hw.1,
    twoStepRegularCompact_mono hdelta henergy hw.2⟩

theorem continuous_twoMomentDet (lam : ι → ℝ) :
    Continuous (twoMomentDet lam) := by
  rw [continuous_iff_continuousAt]
  intro w
  exact (contDiffAt_twoMomentDet lam w).continuousAt

theorem isClosed_twoStepDetSafeSet (lam : ι → ℝ) (delta : ℝ) :
    IsClosed (twoStepDetSafeSet lam delta) := by
  exact (isClosed_stdSimplex ℝ ι).isClosed_le continuousOn_const
    (continuous_twoMomentDet lam).continuousOn

theorem isCompact_twoStepDetSafeSet (lam : ι → ℝ) (delta : ℝ) :
    IsCompact (twoStepDetSafeSet lam delta) := by
  exact (isCompact_stdSimplex ℝ ι).of_isClosed_subset
    (isClosed_twoStepDetSafeSet lam delta) (fun _ hw ↦ hw.1)

theorem continuousOn_twoMonicEnergy_detSafe
    (lam : ι → ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    ContinuousOn (twoMonicEnergy lam) (twoStepDetSafeSet lam delta) := by
  intro w hw
  have hdet : twoMomentDet lam w ≠ 0 :=
    ne_of_gt (hdelta.trans_le hw.2)
  exact (contDiffAt_twoMonicEnergy hdet).continuousAt.continuousWithinAt

theorem isClosed_twoStepRegularCompact
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 < delta) :
    IsClosed (twoStepRegularCompact lam delta energy) := by
  exact (isClosed_twoStepDetSafeSet lam delta).isClosed_le continuousOn_const
    (continuousOn_twoMonicEnergy_detSafe lam hdelta)

theorem isCompact_twoStepRegularCompact
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 < delta) :
    IsCompact (twoStepRegularCompact lam delta energy) := by
  exact (isCompact_twoStepDetSafeSet lam delta).of_isClosed_subset
    (isClosed_twoStepRegularCompact lam hdelta) (fun _ hw ↦ hw.1)

theorem twoStepRegularCompact_det_ne
    {lam w : ι → ℝ} {delta energy : ℝ}
    (hdelta : 0 < delta) (hw : w ∈ twoStepRegularCompact lam delta energy) :
    twoMomentDet lam w ≠ 0 :=
  ne_of_gt (hdelta.trans_le hw.1.2)

theorem twoStepRegularCompact_energy_ne
    {lam w : ι → ℝ} {delta energy : ℝ}
    (henergy : 0 < energy) (hw : w ∈ twoStepRegularCompact lam delta energy) :
    twoMonicEnergy lam w ≠ 0 :=
  ne_of_gt (henergy.trans_le hw.2)

theorem isRegularTwoStepWeight_of_mem_regularCompact
    {lam w : ι → ℝ} {delta energy : ℝ}
    (hlam : ∀ i, 0 < lam i) (hdelta : 0 < delta) (henergy : 0 < energy)
    (hw : w ∈ twoStepRegularCompact lam delta energy) :
    IsRegularTwoStepWeight lam w := by
  have hdetpos : 0 < twoMomentDet lam w := hdelta.trans_le hw.1.2
  have hHpos : 0 < twoMonicEnergy lam w := henergy.trans_le hw.2
  refine ⟨hw.1.1.1, hw.1.1.2, hdetpos.ne', ?_, hHpos⟩
  unfold twoMonicConstantCoeff
  exact div_pos
    (shiftedMomentDet_pos hlam hw.1.1.1 hw.1.1.2 hdetpos) hdetpos

theorem exists_lipschitzOnWith_twoStepWeightMap_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ C : NNReal,
      LipschitzOnWith C (twoStepWeightMap lam)
        (twoStepRegularCompact lam delta energy) := by
  apply compact_exists_lipschitzOnWith_of_contDiffAt
    (isCompact_twoStepRegularCompact lam hdelta)
  intro w hw
  exact contDiffAt_twoStepWeightMap
    (twoStepRegularCompact_det_ne hdelta hw)
    (twoStepRegularCompact_energy_ne henergy hw)

theorem exists_real_lipschitz_bound_twoStepWeightMap_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ twoStepRegularCompact lam delta energy,
        ∀ v ∈ twoStepRegularCompact lam delta energy,
          dist (twoStepWeightMap lam w) (twoStepWeightMap lam v) ≤
            C * dist w v := by
  exact compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_twoStepRegularCompact lam hdelta)
    (fun w hw ↦ contDiffAt_twoStepWeightMap
      (twoStepRegularCompact_det_ne hdelta hw)
      (twoStepRegularCompact_energy_ne henergy hw))

theorem exists_real_lipschitz_bound_twoMonicCoefficients_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ twoStepRegularCompact lam delta energy,
        ∀ v ∈ twoStepRegularCompact lam delta energy,
          dist (twoMonicCoefficients lam w) (twoMonicCoefficients lam v) ≤
            C * dist w v := by
  exact compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_twoStepRegularCompact lam hdelta)
      (fun w hw ↦ contDiffAt_twoMonicCoefficients
        (twoStepRegularCompact_det_ne hdelta hw))

/-- A single Lipschitz constant for the monic energy on a determinant-safe
compact set.  This is used to transfer the orbit energy limit through the
four-face retraction. -/
theorem exists_real_lipschitz_bound_twoMonicEnergy_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 < delta) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ twoStepRegularCompact lam delta energy,
        ∀ v ∈ twoStepRegularCompact lam delta energy,
          dist (twoMonicEnergy lam w) (twoMonicEnergy lam v) ≤
            C * dist w v := by
  exact compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_twoStepRegularCompact lam hdelta)
    (fun w hw ↦ contDiffAt_twoMonicEnergy
      (twoStepRegularCompact_det_ne hdelta hw))

theorem continuousOn_twoStepWeightMap_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ContinuousOn (twoStepWeightMap lam)
      (twoStepRegularCompact lam delta energy) := by
  intro w hw
  exact (contDiffAt_twoStepWeightMap
    (twoStepRegularCompact_det_ne hdelta hw)
    (twoStepRegularCompact_energy_ne henergy hw)).continuousAt.continuousWithinAt

theorem isClosed_twoStepTransitionCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    IsClosed (twoStepTransitionCompact lam delta energy) := by
  exact (continuousOn_twoStepWeightMap_regularCompact lam hdelta henergy)
    |>.preimage_isClosed_of_isClosed
      (isClosed_twoStepRegularCompact lam hdelta)
      (isClosed_twoStepRegularCompact lam hdelta)

theorem isCompact_twoStepTransitionCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    IsCompact (twoStepTransitionCompact lam delta energy) := by
  exact (isCompact_twoStepRegularCompact lam hdelta).of_isClosed_subset
    (isClosed_twoStepTransitionCompact lam hdelta henergy) inter_subset_left

theorem isOpen_twoStepDetSafeOpen (lam : ι → ℝ) (delta : ℝ) :
    IsOpen (twoStepDetSafeOpen lam delta) := by
  exact isOpen_lt continuous_const (continuous_twoMomentDet lam)

theorem continuousOn_twoMonicEnergy_detSafeOpen
    (lam : ι → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta) :
    ContinuousOn (twoMonicEnergy lam) (twoStepDetSafeOpen lam delta) := by
  intro w hw
  have hdet : twoMomentDet lam w ≠ 0 := ne_of_gt (hdelta.trans_lt hw)
  exact (contDiffAt_twoMonicEnergy hdet).continuousAt.continuousWithinAt

theorem isOpen_twoStepRegularOpen
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 ≤ delta) :
    IsOpen (twoStepRegularOpen lam delta energy) := by
  exact (continuousOn_twoMonicEnergy_detSafeOpen lam hdelta).isOpen_inter_preimage
    (isOpen_twoStepDetSafeOpen lam delta) isOpen_Ioi

theorem continuousOn_twoStepWeightMap_regularOpen
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 ≤ delta) (henergy : 0 ≤ energy) :
    ContinuousOn (twoStepWeightMap lam) (twoStepRegularOpen lam delta energy) := by
  intro w hw
  have hdet : twoMomentDet lam w ≠ 0 :=
    ne_of_gt (hdelta.trans_lt hw.1)
  have hH : twoMonicEnergy lam w ≠ 0 :=
    ne_of_gt (henergy.trans_lt hw.2)
  exact (contDiffAt_twoStepWeightMap hdet hH).continuousAt.continuousWithinAt

theorem isOpen_twoStepTransitionOpen
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 ≤ delta) (henergy : 0 ≤ energy) :
    IsOpen (twoStepTransitionOpen lam delta energy) := by
  exact (continuousOn_twoStepWeightMap_regularOpen lam hdelta henergy)
    |>.isOpen_inter_preimage
      (isOpen_twoStepRegularOpen lam hdelta)
      (isOpen_twoStepRegularOpen lam hdelta)

theorem twoStepTransitionCompact_double_subset_open
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    twoStepTransitionCompact lam (2 * delta) (2 * energy) ⊆
      twoStepTransitionOpen lam delta energy := by
  intro w hw
  constructor
  · exact ⟨lt_of_lt_of_le (by linarith) hw.1.1.2,
      lt_of_lt_of_le (by linarith) hw.1.2⟩
  · exact ⟨lt_of_lt_of_le (by linarith) hw.2.1.2,
      lt_of_lt_of_le (by linarith) hw.2.2⟩

/-- Endpoint-uniform stability: the stronger compact transition set has one
metric neighborhood contained in the weaker regular transition domain. -/
theorem exists_transitionCompact_stability_radius
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ r : ℝ, 0 < r ∧
      ∀ w ∈ twoStepTransitionCompact lam (2 * delta) (2 * energy),
        ∀ v ∈ stdSimplex ℝ ι, dist v w < r →
          v ∈ twoStepTransitionCompact lam delta energy := by
  obtain ⟨r, hr, hthick⟩ :=
    (isCompact_twoStepTransitionCompact lam (mul_pos (by norm_num) hdelta)
      (mul_pos (by norm_num) henergy)).exists_thickening_subset_open
      (isOpen_twoStepTransitionOpen lam hdelta.le henergy.le)
      (twoStepTransitionCompact_double_subset_open lam hdelta henergy)
  refine ⟨r, hr, fun w hw v hv hd ↦ ?_⟩
  have hvOpen : v ∈ twoStepTransitionOpen lam delta energy :=
    hthick (Metric.mem_thickening_iff.mpr ⟨w, hw, hd⟩)
  have hvDet : v ∈ twoStepDetSafeSet lam delta :=
    ⟨hv, hvOpen.1.1.le⟩
  have hvReg : v ∈ twoStepRegularCompact lam delta energy :=
    ⟨hvDet, hvOpen.1.2.le⟩
  have hTvSimplex : twoStepWeightMap lam v ∈ stdSimplex ℝ ι :=
    ⟨fun i ↦ twoStepWeightMap_nonneg hv.1 i,
      twoStepWeightMap_sum
        (ne_of_gt (henergy.le.trans_lt hvOpen.1.2))⟩
  have hTvDet : twoStepWeightMap lam v ∈ twoStepDetSafeSet lam delta :=
    ⟨hTvSimplex, hvOpen.2.1.le⟩
  have hTvReg : twoStepWeightMap lam v ∈
      twoStepRegularCompact lam delta energy :=
    ⟨hTvDet, hvOpen.2.2.le⟩
  exact ⟨hvReg, hTvReg⟩

theorem twoStepTransitionCompact_self
    {lam w : ι → ℝ} {delta energy : ℝ}
    (hw : w ∈ twoStepTransitionCompact lam delta energy) :
    w ∈ twoStepRegularCompact lam delta energy := hw.1

theorem twoStepTransitionCompact_map
    {lam w : ι → ℝ} {delta energy : ℝ}
    (hw : w ∈ twoStepTransitionCompact lam delta energy) :
    twoStepWeightMap lam w ∈ twoStepRegularCompact lam delta energy := hw.2

theorem exists_real_lipschitz_bound_twoStepWeightReturn_transitionCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ twoStepTransitionCompact lam delta energy,
        ∀ v ∈ twoStepTransitionCompact lam delta energy,
          dist (twoStepWeightReturn lam w) (twoStepWeightReturn lam v) ≤
            C * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_twoStepTransitionCompact lam hdelta henergy)
  intro w hw
  exact contDiffAt_twoStepWeightReturn
    (twoStepRegularCompact_det_ne hdelta hw.1)
    (twoStepRegularCompact_energy_ne henergy hw.1)
    (twoStepRegularCompact_det_ne hdelta hw.2)
    (twoStepRegularCompact_energy_ne henergy hw.2)

theorem exists_real_lipschitz_bound_fourNodeWeightCoordinates_transitionCompact
    (lam : ι → ℝ) (S : Finset ι) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ twoStepTransitionCompact lam delta energy,
        ∀ v ∈ twoStepTransitionCompact lam delta energy,
          dist (fourNodeWeightCoordinates lam S w)
              (fourNodeWeightCoordinates lam S v) ≤ C * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_twoStepTransitionCompact lam hdelta henergy)
  intro w hw
  exact contDiffAt_fourNodeWeightCoordinates
    (twoStepRegularCompact_det_ne hdelta hw.1)
    (twoStepRegularCompact_energy_ne henergy hw.1)
    (twoStepRegularCompact_det_ne hdelta hw.2)

end

end ProofProject
