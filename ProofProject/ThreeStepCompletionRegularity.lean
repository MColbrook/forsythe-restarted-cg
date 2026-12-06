module

public import ProofProject.ThreeStepRetractedPseudoOrbit
public import ProofProject.ThreeStepExternalMassTotal
public import ProofProject.ThreeStepSmoothness
public import ProofProject.ThreeStepUniform
public import ProofProject.CompactLipschitz

@[expose] public section


/-!
# Uniform regularity near the limiting restart-three completion face

The restart-three return is smooth where the current and intermediate
moment determinants and energies do not vanish. This module gives those
four conditions into a compact transition set. The omega-limit determinant
bound puts every sufficiently late even orbit weight in a stronger such set,
while vanishing exterior mass puts its normalized completion-face retraction
in one fixed weaker set. Compact smoothness then supplies the uniform local
Lipschitz constant used by the summable pseudo-orbit argument.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000

def threeStepWeightDetSafeSet (lam : ι → ℝ) (delta : ℝ) : Set (ι → ℝ) :=
  {w ∈ stdSimplex ℝ ι |
    delta ≤ (finiteMomentGram 3 lam w).det}

def threeStepWeightRegularCompact (lam : ι → ℝ)
    (delta energy : ℝ) : Set (ι → ℝ) :=
  {w ∈ threeStepWeightDetSafeSet lam delta |
    energy ≤ threeStepWeightEnergy lam w}

/-- The present weight and its one-block image satisfy the same determinant
and energy margins. -/
def threeStepWeightTransitionCompact (lam : ι → ℝ)
    (delta energy : ℝ) : Set (ι → ℝ) :=
  threeStepWeightRegularCompact lam delta energy ∩
    threeStepWeightMap lam ⁻¹'
      threeStepWeightRegularCompact lam delta energy

def threeStepWeightDetSafeOpen (lam : ι → ℝ) (delta : ℝ) : Set (ι → ℝ) :=
  {w | delta < (finiteMomentGram 3 lam w).det}

def threeStepWeightRegularOpen (lam : ι → ℝ)
    (delta energy : ℝ) : Set (ι → ℝ) :=
  threeStepWeightDetSafeOpen lam delta ∩
    threeStepWeightEnergy lam ⁻¹' Ioi energy

def threeStepWeightTransitionOpen (lam : ι → ℝ)
    (delta energy : ℝ) : Set (ι → ℝ) :=
  threeStepWeightRegularOpen lam delta energy ∩
    threeStepWeightMap lam ⁻¹' threeStepWeightRegularOpen lam delta energy

theorem threeStepWeightRegularCompact_mono
    {lam : ι → ℝ} {delta delta' energy energy' : ℝ}
    (hdelta : delta ≤ delta') (henergy : energy ≤ energy') :
    threeStepWeightRegularCompact lam delta' energy' ⊆
      threeStepWeightRegularCompact lam delta energy := by
  intro w hw
  exact ⟨⟨hw.1.1, hdelta.trans hw.1.2⟩, henergy.trans hw.2⟩

theorem threeStepWeightTransitionCompact_mono
    {lam : ι → ℝ} {delta delta' energy energy' : ℝ}
    (hdelta : delta ≤ delta') (henergy : energy ≤ energy') :
    threeStepWeightTransitionCompact lam delta' energy' ⊆
      threeStepWeightTransitionCompact lam delta energy := by
  intro w hw
  exact ⟨threeStepWeightRegularCompact_mono hdelta henergy hw.1,
    threeStepWeightRegularCompact_mono hdelta henergy hw.2⟩

theorem continuous_threeStepWeightGramDet (lam : ι → ℝ) :
    Continuous (fun w : ι → ℝ ↦ (finiteMomentGram 3 lam w).det) :=
  (contDiff_finiteMomentGram_det 3 lam).continuous

theorem isClosed_threeStepWeightDetSafeSet
    (lam : ι → ℝ) (delta : ℝ) :
    IsClosed (threeStepWeightDetSafeSet lam delta) := by
  exact (isClosed_stdSimplex ℝ ι).isClosed_le continuousOn_const
    (continuous_threeStepWeightGramDet lam).continuousOn

theorem isCompact_threeStepWeightDetSafeSet
    (lam : ι → ℝ) (delta : ℝ) :
    IsCompact (threeStepWeightDetSafeSet lam delta) := by
  exact (isCompact_stdSimplex ℝ ι).of_isClosed_subset
    (isClosed_threeStepWeightDetSafeSet lam delta) (fun _ hw ↦ hw.1)

theorem threeStepWeightRegularCompact_det_ne
    {lam w : ι → ℝ} {delta energy : ℝ}
    (hdelta : 0 < delta)
    (hw : w ∈ threeStepWeightRegularCompact lam delta energy) :
    (finiteMomentGram 3 lam w).det ≠ 0 :=
  ne_of_gt (hdelta.trans_le hw.1.2)

theorem threeStepWeightRegularCompact_energy_ne
    {lam w : ι → ℝ} {delta energy : ℝ}
    (henergy : 0 < energy)
    (hw : w ∈ threeStepWeightRegularCompact lam delta energy) :
    threeStepWeightEnergy lam w ≠ 0 :=
  ne_of_gt (henergy.trans_le hw.2)

theorem continuousOn_threeStepWeightEnergy_detSafe
    (lam : ι → ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    ContinuousOn (threeStepWeightEnergy lam)
      (threeStepWeightDetSafeSet lam delta) := by
  intro w hw
  exact (contDiffAt_threeStepWeightEnergy lam
    (ne_of_gt (hdelta.trans_le hw.2))).continuousAt.continuousWithinAt

theorem isClosed_threeStepWeightRegularCompact
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 < delta) :
    IsClosed (threeStepWeightRegularCompact lam delta energy) := by
  exact (isClosed_threeStepWeightDetSafeSet lam delta).isClosed_le
    continuousOn_const
    (continuousOn_threeStepWeightEnergy_detSafe lam hdelta)

theorem isCompact_threeStepWeightRegularCompact
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 < delta) :
    IsCompact (threeStepWeightRegularCompact lam delta energy) := by
  exact (isCompact_threeStepWeightDetSafeSet lam delta).of_isClosed_subset
    (isClosed_threeStepWeightRegularCompact lam hdelta) (fun _ hw ↦ hw.1)

theorem continuousOn_threeStepWeightMap_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ContinuousOn (threeStepWeightMap lam)
      (threeStepWeightRegularCompact lam delta energy) := by
  intro w hw
  exact (contDiffAt_threeStepWeightMap lam
    (threeStepWeightRegularCompact_det_ne hdelta hw)
    (threeStepWeightRegularCompact_energy_ne henergy hw))
      |>.continuousAt.continuousWithinAt

theorem isClosed_threeStepWeightTransitionCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    IsClosed (threeStepWeightTransitionCompact lam delta energy) := by
  exact (continuousOn_threeStepWeightMap_regularCompact lam hdelta henergy)
    |>.preimage_isClosed_of_isClosed
      (isClosed_threeStepWeightRegularCompact lam hdelta)
      (isClosed_threeStepWeightRegularCompact lam hdelta)

theorem isCompact_threeStepWeightTransitionCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    IsCompact (threeStepWeightTransitionCompact lam delta energy) := by
  exact (isCompact_threeStepWeightRegularCompact lam hdelta)
    |>.of_isClosed_subset
      (isClosed_threeStepWeightTransitionCompact lam hdelta henergy)
      inter_subset_left

theorem isOpen_threeStepWeightDetSafeOpen
    (lam : ι → ℝ) (delta : ℝ) :
    IsOpen (threeStepWeightDetSafeOpen lam delta) := by
  exact isOpen_lt continuous_const (continuous_threeStepWeightGramDet lam)

theorem continuousOn_threeStepWeightEnergy_detSafeOpen
    (lam : ι → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta) :
    ContinuousOn (threeStepWeightEnergy lam)
      (threeStepWeightDetSafeOpen lam delta) := by
  intro w hw
  exact (contDiffAt_threeStepWeightEnergy lam
    (ne_of_gt (hdelta.trans_lt hw))).continuousAt.continuousWithinAt

theorem isOpen_threeStepWeightRegularOpen
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 ≤ delta) :
    IsOpen (threeStepWeightRegularOpen lam delta energy) := by
  exact (continuousOn_threeStepWeightEnergy_detSafeOpen lam hdelta)
    |>.isOpen_inter_preimage
      (isOpen_threeStepWeightDetSafeOpen lam delta) isOpen_Ioi

theorem continuousOn_threeStepWeightMap_regularOpen
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 ≤ delta) (henergy : 0 ≤ energy) :
    ContinuousOn (threeStepWeightMap lam)
      (threeStepWeightRegularOpen lam delta energy) := by
  intro w hw
  exact (contDiffAt_threeStepWeightMap lam
    (ne_of_gt (hdelta.trans_lt hw.1))
    (ne_of_gt (henergy.trans_lt hw.2)))
      |>.continuousAt.continuousWithinAt

theorem isOpen_threeStepWeightTransitionOpen
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 ≤ delta) (henergy : 0 ≤ energy) :
    IsOpen (threeStepWeightTransitionOpen lam delta energy) := by
  exact (continuousOn_threeStepWeightMap_regularOpen lam hdelta henergy)
    |>.isOpen_inter_preimage
      (isOpen_threeStepWeightRegularOpen lam hdelta)
      (isOpen_threeStepWeightRegularOpen lam hdelta)

theorem threeStepWeightTransitionCompact_double_subset_open
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    threeStepWeightTransitionCompact lam (2 * delta) (2 * energy) ⊆
      threeStepWeightTransitionOpen lam delta energy := by
  intro w hw
  exact ⟨
    ⟨lt_of_lt_of_le (by linarith) hw.1.1.2,
      lt_of_lt_of_le (by linarith) hw.1.2⟩,
    ⟨lt_of_lt_of_le (by linarith) hw.2.1.2,
      lt_of_lt_of_le (by linarith) hw.2.2⟩⟩

/-- A uniform neighborhood of the stronger transition compact lies in the
weaker transition compact, including at boundary faces of the simplex. -/
theorem exists_threeStepWeightTransitionCompact_stability_radius
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ r : ℝ, 0 < r ∧
      ∀ w ∈ threeStepWeightTransitionCompact lam
          (2 * delta) (2 * energy),
        ∀ v ∈ stdSimplex ℝ ι, dist v w < r →
          v ∈ threeStepWeightTransitionCompact lam delta energy := by
  obtain ⟨r, hr, hthick⟩ :=
    (isCompact_threeStepWeightTransitionCompact lam
      (mul_pos (by norm_num) hdelta) (mul_pos (by norm_num) henergy))
      |>.exists_thickening_subset_open
        (isOpen_threeStepWeightTransitionOpen lam hdelta.le henergy.le)
        (threeStepWeightTransitionCompact_double_subset_open
          lam hdelta henergy)
  refine ⟨r, hr, fun w hw v hv hd ↦ ?_⟩
  have hvOpen : v ∈ threeStepWeightTransitionOpen lam delta energy :=
    hthick (Metric.mem_thickening_iff.mpr ⟨w, hw, hd⟩)
  have hvReg : v ∈ threeStepWeightRegularCompact lam delta energy :=
    ⟨⟨hv, hvOpen.1.1.le⟩, hvOpen.1.2.le⟩
  have hmapSimplex : threeStepWeightMap lam v ∈ stdSimplex ℝ ι :=
    ⟨fun i ↦ threeStepWeightMap_nonneg hv.1 i,
      threeStepWeightMap_sum
        (ne_of_gt (henergy.le.trans_lt hvOpen.1.2))⟩
  have hmapReg : threeStepWeightMap lam v ∈
      threeStepWeightRegularCompact lam delta energy :=
    ⟨⟨hmapSimplex, hvOpen.2.1.le⟩, hvOpen.2.2.le⟩
  exact ⟨hvReg, hmapReg⟩

theorem exists_real_lipschitz_bound_threeStepWeightReturn_transitionCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightTransitionCompact lam delta energy,
        ∀ v ∈ threeStepWeightTransitionCompact lam delta energy,
          dist (threeStepWeightReturn lam w)
              (threeStepWeightReturn lam v) ≤ L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightTransitionCompact lam hdelta henergy)
  intro w hw
  exact (contDiffAt_threeStepWeightReturn lam
    (threeStepWeightRegularCompact_det_ne hdelta hw.1)
    (threeStepWeightRegularCompact_energy_ne henergy hw.1)
    (threeStepWeightRegularCompact_det_ne hdelta hw.2)
    (threeStepWeightRegularCompact_energy_ne henergy hw.2)).of_le (by simp)

/-- The even squared weights of an exact restart-three orbit eventually lie
in one transition compact with strictly positive determinant and energy
margins.  The intermediate point of the return is the odd squared weight. -/
theorem threeStepOrbit_even_weights_eventually_transitionCompact
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ delta energy : ℝ, 0 < delta ∧ 0 < energy ∧
      ∀ᶠ n in atTop,
        spectralWeight (y (2 * n)) ∈
          threeStepWeightTransitionCompact lam delta energy := by
  obtain ⟨delta, hdelta, hdetLate⟩ :=
    threeStepOrbit_eventually_det_ge hblock
  let energy := threeStepOrbitEnergy lam y 0
  have henergy : 0 < energy := threeStepOrbit_energy_pos hblock 0
  refine ⟨delta, energy, hdelta, henergy, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdetLate
  filter_upwards [eventually_ge_atTop N] with n hn
  have hdetEven :
      delta ≤ (finiteMomentGram 3 lam
        (spectralWeight (y (2 * n)))).det :=
    hN (2 * n) (by omega)
  have hdetOdd :
      delta ≤ (finiteMomentGram 3 lam
        (spectralWeight (y (2 * n + 1)))).det :=
    hN (2 * n + 1) (by omega)
  have hprobEven : spectralWeight (y (2 * n)) ∈ stdSimplex ℝ ι :=
    ⟨fun i ↦ sq_nonneg _, by
      simpa [spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hprobOdd : spectralWeight (y (2 * n + 1)) ∈ stdSimplex ℝ ι :=
    ⟨fun i ↦ sq_nonneg _, by
      simpa [spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n + 1))⟩
  have henergyEven :
      energy ≤ threeStepWeightEnergy lam (spectralWeight (y (2 * n))) := by
    simpa [energy, threeStepOrbitEnergy] using
      threeStepOrbit_energy_mono hblock (Nat.zero_le (2 * n))
  have henergyOdd :
      energy ≤ threeStepWeightEnergy lam (spectralWeight (y (2 * n + 1))) := by
    simpa [energy, threeStepOrbitEnergy] using
      threeStepOrbit_energy_mono hblock (Nat.zero_le (2 * n + 1))
  have hmap :
      threeStepWeightMap lam (spectralWeight (y (2 * n))) =
        spectralWeight (y (2 * n + 1)) :=
    (spectralWeight_eq_threeStepWeightMap (hblock (2 * n))).symm
  refine ⟨⟨⟨hprobEven, hdetEven⟩, henergyEven⟩, ?_⟩
  change threeStepWeightMap lam (spectralWeight (y (2 * n))) ∈
    threeStepWeightRegularCompact lam delta energy
  rw [hmap]
  exact ⟨⟨hprobOdd, hdetOdd⟩, henergyOdd⟩

/-- Abstract completion-face regularity bridge.  If the actual weights
eventually lie in a stronger transition compact and their exterior mass
vanishes, then after one shift the actual weights and normalized face
retractions lie in one weaker transition compact.  Consequently one compact
Lipschitz constant controls every actual/retracted pair on that tail. -/
theorem exists_threeStep_retraction_regular_lipschitz_tail
    {lam : ι → ℝ} {S : Finset ι} {w : ℕ → ι → ℝ}
    {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy)
    (hprob : ∀ n, w n ∈ stdSimplex ℝ ι)
    (hstrong : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy))
    (hout : Tendsto (fun n ↦ weightOutsideMass S (w n))
      atTop (nhds 0)) :
    ∃ N : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ n,
      weightOutsideMass S (w (N + n)) ≤ 1 / 2 ∧
      w (N + n) ∈
        threeStepWeightTransitionCompact lam delta energy ∧
      faceRetraction S (w (N + n)) ∈
        threeStepWeightTransitionCompact lam delta energy ∧
      dist (threeStepWeightReturn lam (w (N + n)))
          (threeStepWeightReturn lam (faceRetraction S (w (N + n)))) ≤
        L * dist (w (N + n)) (faceRetraction S (w (N + n))) := by
  obtain ⟨r, hr, hstable⟩ :=
    exists_threeStepWeightTransitionCompact_stability_radius
      lam hdelta henergy
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightReturn_transitionCompact
      lam hdelta henergy
  have hscaled : Tendsto
      (fun n ↦ 2 * weightOutsideMass S (w n)) atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (nhds 2)).mul
        hout
  have hhalfEventually :
      ∀ᶠ n in atTop, weightOutsideMass S (w n) ≤ 1 / 2 := by
    have hnear : ∀ᶠ t : ℝ in nhds 0, t < 1 / 2 :=
      eventually_lt_nhds (by norm_num)
    exact (hout.eventually hnear).mono fun _ hn ↦ hn.le
  have hcloseEventually :
      ∀ᶠ n in atTop, 2 * weightOutsideMass S (w n) < r :=
    hscaled.eventually (eventually_lt_nhds hr)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hstrong.and (hhalfEventually.and hcloseEventually))
  refine ⟨N, L, hL, fun n ↦ ?_⟩
  have htail := hN (N + n) (Nat.le_add_right N n)
  have hhalf := htail.2.1
  have hretSimplex :
      faceRetraction S (w (N + n)) ∈ stdSimplex ℝ ι :=
    faceRetraction_mem_stdSimplex (hprob (N + n)) (by
      simpa [weightOutsideMass] using hhalf)
  have hretDist :
      dist (faceRetraction S (w (N + n))) (w (N + n)) ≤
        2 * weightOutsideMass S (w (N + n)) :=
    faceRetraction_dist_le_twice_outsideMass
      (hprob (N + n)).1 (hprob (N + n)).2 (by
        simpa [weightOutsideMass] using hhalf)
  have hretClose :
      dist (faceRetraction S (w (N + n))) (w (N + n)) < r :=
    hretDist.trans_lt htail.2.2
  have hretCompact :
      faceRetraction S (w (N + n)) ∈
        threeStepWeightTransitionCompact lam delta energy :=
    hstable _ htail.1 _ hretSimplex hretClose
  have hwCompact :
      w (N + n) ∈ threeStepWeightTransitionCompact lam delta energy :=
    threeStepWeightTransitionCompact_mono
      (show delta ≤ 2 * delta by linarith)
      (show energy ≤ 2 * energy by linarith) htail.1
  exact ⟨hhalf, hwCompact, hretCompact,
    hLip _ hwCompact _ hretCompact⟩

/-- Orbit-level form of the compact Lipschitz bridge for any fixed face whose
exterior even mass tends to zero. -/
theorem threeStepOrbit_even_face_eventually_uniform_lipschitz
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {S : Finset ι}
    (hout : Tendsto
      (fun n ↦ weightOutsideMass S (spectralWeight (y (2 * n))))
      atTop (nhds 0)) :
    ∃ N : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ n,
      let w := spectralWeight (y (2 * (N + n)))
      weightOutsideMass S w ≤ 1 / 2 ∧
      dist (threeStepWeightReturn lam w)
          (threeStepWeightReturn lam (faceRetraction S w)) ≤
        L * dist w (faceRetraction S w) := by
  obtain ⟨delta₀, energy₀, hdelta₀, henergy₀, hregular⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta₀ / 2
  let energy := energy₀ / 2
  have hdelta : 0 < delta := div_pos hdelta₀ (by norm_num)
  have henergy : 0 < energy := div_pos henergy₀ (by norm_num)
  have hstrong : ∀ᶠ n in atTop,
      spectralWeight (y (2 * n)) ∈
        threeStepWeightTransitionCompact lam
          (2 * delta) (2 * energy) := by
    have hdeltaEq : 2 * delta = delta₀ := by
      dsimp [delta]
      ring
    have henergyEq : 2 * energy = energy₀ := by
      dsimp [energy]
      ring
    rw [hdeltaEq, henergyEq]
    exact hregular
  obtain ⟨N, L, hL, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy
      (fun n ↦ ⟨fun i ↦ sq_nonneg _, by
        simpa [spectralWeight] using
          isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩)
      hstrong hout
  refine ⟨N, L, hL, fun n ↦ ?_⟩
  dsimp only
  exact ⟨(htail n).1, (htail n).2.2.2⟩

/-- The regularity bridge discharges the Lipschitz hypothesis automatically:
summable exterior even mass is enough to produce a summably perturbed
face-retracted return orbit. -/
theorem threeStepOrbit_even_faceRetraction_pseudoorbit_summable_auto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {S : Finset ι}
    (hout : Summable
      (fun n ↦ weightOutsideMass S (spectralWeight (y (2 * n))))) :
    ∃ N : ℕ,
      let wTail : ℕ → ι → ℝ :=
        fun n ↦ spectralWeight (y (2 * (N + n)))
      Summable (fun n ↦
        dist (faceRetraction S (wTail (n + 1)))
          (threeStepWeightReturn lam (faceRetraction S (wTail n)))) := by
  obtain ⟨N, L, hL, htail⟩ :=
    threeStepOrbit_even_face_eventually_uniform_lipschitz
      hblock hout.tendsto_atTop_zero
  refine ⟨N, ?_⟩
  dsimp only
  let wTail : ℕ → ι → ℝ :=
    fun n ↦ spectralWeight (y (2 * (N + n)))
  have hprobTail : ∀ n, wTail n ∈ stdSimplex ℝ ι := by
    intro n
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [wTail, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * (N + n)))⟩
  have hreturnTail : ∀ n,
      wTail (n + 1) = threeStepWeightReturn lam (wTail n) := by
    intro n
    dsimp [wTail]
    simpa [Nat.mul_add, Nat.add_assoc] using
      threeStepOrbit_weight_return hblock (2 * (N + n))
  have houtTail : Summable (fun n ↦ weightOutsideMass S (wTail n)) := by
    have hshift : Summable (fun n ↦
        weightOutsideMass S (spectralWeight (y (2 * (N + n))))) :=
      by simpa [Nat.add_comm] using (summable_nat_add_iff N).2 hout
    simpa [wTail] using hshift
  have hhalfTail : ∀ n, weightOutsideMass S (wTail n) ≤ 1 / 2 :=
    fun n ↦ (htail n).1
  have hLipTail : ∀ n,
      dist (threeStepWeightReturn lam (wTail n))
          (threeStepWeightReturn lam (faceRetraction S (wTail n))) ≤
        L * dist (wTail n) (faceRetraction S (wTail n)) :=
    fun n ↦ (htail n).2
  exact threeStep_retracted_pseudoorbit_summable
    (lam := lam) (S := S) (w := wTail) (L := L)
    hL hprobTail hreturnTail houtTail hhalfTail hLipTail

/-- Specialization to the limiting completion equation.  The external-mass
variance theorem supplies exactly the summability hypothesis of the abstract
face result. -/
theorem threeStepOrbit_completionFaceRetraction_pseudoorbit_summable_auto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    ∃ N : ℕ,
      let S : Finset ι := Finset.univ.filter fun i ↦
        threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i) = H
      let wTail : ℕ → ι → ℝ :=
        fun n ↦ spectralWeight (y (2 * (N + n)))
      Summable (fun n ↦
        dist (faceRetraction S (wTail (n + 1)))
          (threeStepWeightReturn lam (faceRetraction S (wTail n)))) := by
  let S : Finset ι := Finset.univ.filter fun i ↦
    threeStepLimitEval cEven (lam i) *
      threeStepLimitEval cOdd (lam i) = H
  have hout : Summable
      (fun n ↦ weightOutsideMass S (spectralWeight (y (2 * n)))) := by
    have hs := threeStepOrbit_external_even_mass_summable hblock hqEven hH
    simpa [S, weightOutsideMass, threeStepExternalMass,
      threeStepExternalIndices] using hs
  simpa [S] using
    (threeStepOrbit_even_faceRetraction_pseudoorbit_summable_auto
      hblock hout)

end

end ProofProject
