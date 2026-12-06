module

public import ProofProject.SpectralLeadingCharacteristicIdentification
public import ProofProject.FullStepReturnHopfFixed

@[expose] public section


/-!
# Local Hopf shooting base

This module starts the post-spectral local-Hopf boundary. For every retained
configuration it extracts a visible real Hopf pair from the
actual state linearization and proves that this pair solves the exact
amplitude-divided periodic shooting equation at zero amplitude.
-/

namespace ProofProject

noncomputable section

/-- The globally defined centered representative used for local periodic
shooting.  It agrees with the source leading field as a germ. -/
def spectralCenteredShootingField
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ℝ × (Fin (r + 3) → ℝ) → (Fin (r + 3) → ℝ) :=
  globalCenteredAnalyticHopfField source.hopfFamily

theorem spectralCenteredShootingField_contDiff_two
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ContDiff ℝ 2 (spectralCenteredShootingField source) := by
  exact (globalCenteredAnalyticHopfField_contDiff source.hopfFamily).of_le
    (by norm_num)

@[simp] theorem spectralCenteredShootingField_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (mu : ℝ) :
    spectralCenteredShootingField source (mu, 0) = 0 := by
  simp [spectralCenteredShootingField]

/-- The state derivative of the shooting representative is the retained
Hopf matrix, with no change from globalization. -/
theorem spectralCenteredShootingField_state_fderiv
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    fderiv ℝ
        (fun x : Fin (r + 3) → ℝ ↦
          spectralCenteredShootingField source (0, x)) 0 =
      ((source.hopfFamily.linearData.linearization).toLin'
        ).toContinuousLinearMap := by
  exact (globalCenteredAnalyticHopfField_hasFDerivAt_state
    source.hopfFamily).fderiv

/-- Every configuration has a visible real Hopf direction
which is an exact zero-amplitude solution of the periodic shooting equation.
The base equation is valid for arbitrary gauge functionals; gauges enter
only in the subsequent derivative-invertibility step. -/
theorem SpectralElevatableHopfConfiguration.exists_hopfShootingBase
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∃ u v : Fin (r + 3) → ℝ,
      (u ≠ 0 ∨ v ≠ 0) ∧
      (u 0 ≠ 0 ∨ v 0 ≠ 0) ∧
      source.hopfFamily.linearData.linearization.mulVec u =
        (-source.hopfFamily.linearData.frequency) • v ∧
      source.hopfFamily.linearData.linearization.mulVec v =
        source.hopfFamily.linearData.frequency • u ∧
      ∀ ℓ₁ ℓ₂ : (Fin (r + 3) → ℝ) →L[ℝ] ℝ,
        let G := spectralCenteredShootingField source
        let hG := spectralCenteredShootingField_contDiff_two source
        let hzero : G (0, 0) = 0 :=
          spectralCenteredShootingField_zero source 0
        let T := hopfBasePeriod source.hopfFamily.linearData.frequency
        amplitudeDividedEquation
            (hopfShootingRaw G hG hzero T v ℓ₁ ℓ₂)
            (0, (((0, T), 0) :
              HopfShootingUnknown (Fin (r + 3) → ℝ))) = 0 := by
  rcases source.hopfFamily.linearData.realPairVisible with
    ⟨u, v, hnonzero, hu, hv, hvisible⟩
  have hvisible' : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    simpa [source.hopf_visible_recovery] using hvisible
  refine ⟨u, v, hnonzero, hvisible', hu, hv, ?_⟩
  intro ℓ₁ ℓ₂
  dsimp only
  let G := spectralCenteredShootingField source
  let hG : ContDiff ℝ 2 G :=
    spectralCenteredShootingField_contDiff_two source
  let hzero : G (0, 0) = 0 := by simp [G]
  have huField : fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 u =
      -(source.hopfFamily.linearData.frequency • v) := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      ((source.hopfFamily.linearData.linearization).toLin'
        ).toContinuousLinearMap by
          simpa [G] using spectralCenteredShootingField_state_fderiv
            source]
    change source.hopfFamily.linearData.linearization.mulVec u = _
    simpa only [neg_smul] using hu
  have hvField : fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 v =
      source.hopfFamily.linearData.frequency • u := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      ((source.hopfFamily.linearData.linearization).toLin'
        ).toContinuousLinearMap by
          simpa [G] using spectralCenteredShootingField_state_fderiv
            source]
    change source.hopfFamily.linearData.linearization.mulVec v = _
    exact hv
  exact amplitudeDividedEquation_hopfShooting_hopf_base
    G hG hzero u v source.hopfFamily.linearData.frequency
      source.hopfFamily.linearData.frequency_pos huField hvField ℓ₁ ℓ₂

end

end ProofProject
