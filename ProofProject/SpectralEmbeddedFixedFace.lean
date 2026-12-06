module

public import ProofProject.SpectralCanonicalFixedSheet

@[expose] public section


/-!
# The core fixed sheet inside the full spectrum

This module gives the dimension-independent algebra used at the zero-external
face of the two-restart expansion. Appending any finite list of spectral nodes with zero weights
does not change the moment solve, canonical residual, energy, or squared-weight
update on the original nodes, and the added zero coordinates remain zero.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- Append `m` zero coordinates to a weight on `Fin n`. -/
def appendZeroWeight {n : ℕ} (m : ℕ) (w : Fin n → ℝ) :
    Fin (n + m) → ℝ :=
  Fin.append w (fun _ : Fin m ↦ 0)

@[simp] theorem appendZeroWeight_left {n m : ℕ} (w : Fin n → ℝ)
    (i : Fin n) :
    appendZeroWeight m w (Fin.castAdd m i) = w i := by
  simp [appendZeroWeight]

@[simp] theorem appendZeroWeight_right {n m : ℕ} (w : Fin n → ℝ)
    (i : Fin m) :
    appendZeroWeight m w (Fin.natAdd n i) = 0 := by
  simp [appendZeroWeight]

/-- Zero-weight appended nodes contribute nothing to the moment Gram matrix. -/
theorem finiteMomentGram_appendZeroWeight
    {n m : ℕ} (r : ℕ) (lam : Fin n → ℝ) (external : Fin m → ℝ)
    (w : Fin n → ℝ) :
    finiteMomentGram r (Fin.append lam external) (appendZeroWeight m w) =
      finiteMomentGram r lam w := by
  apply Matrix.ext
  intro j k
  simp [finiteMomentGram, appendZeroWeight, Fin.sum_univ_add]

/-- Zero-weight appended nodes contribute nothing to the monic moment tail. -/
theorem generalMonicMomentTail_appendZeroWeight
    {n m : ℕ} (r : ℕ) (lam : Fin n → ℝ) (external : Fin m → ℝ)
    (w : Fin n → ℝ) :
    generalMonicMomentTail r (Fin.append lam external) (appendZeroWeight m w) =
      generalMonicMomentTail r lam w := by
  funext j
  simp [generalMonicMomentTail, appendZeroWeight, Fin.sum_univ_add]

/-- The canonical monic polynomial is unchanged on the zero-external face. -/
theorem canonicalMonicPolynomial_appendZeroWeight
    {n m : ℕ} (r : ℕ) (lam : Fin n → ℝ) (external : Fin m → ℝ)
    (w : Fin n → ℝ) :
    canonicalMonicPolynomial r (Fin.append lam external)
        (appendZeroWeight m w) =
      canonicalMonicPolynomial r lam w := by
  unfold canonicalMonicPolynomial generalMonicCoefficients
  rw [finiteMomentGram_appendZeroWeight,
    generalMonicMomentTail_appendZeroWeight]

/-- The normalized canonical residual is unchanged on the zero-external face. -/
theorem canonicalResidualPolynomial_appendZeroWeight
    {n m : ℕ} (r : ℕ) (lam : Fin n → ℝ) (external : Fin m → ℝ)
    (w : Fin n → ℝ) :
    canonicalResidualPolynomial r (Fin.append lam external)
        (appendZeroWeight m w) =
      canonicalResidualPolynomial r lam w := by
  unfold canonicalResidualPolynomial
  rw [canonicalMonicPolynomial_appendZeroWeight]

/-- The normalized residual energy is unchanged on the zero-external face. -/
theorem canonicalResidualEnergy_appendZeroWeight
    {n m : ℕ} (r : ℕ) (lam : Fin n → ℝ) (external : Fin m → ℝ)
    (w : Fin n → ℝ) :
    canonicalResidualEnergy r (Fin.append lam external)
        (appendZeroWeight m w) =
      canonicalResidualEnergy r lam w := by
  unfold canonicalResidualEnergy
  rw [canonicalResidualPolynomial_appendZeroWeight]
  simp [appendZeroWeight, Fin.sum_univ_add]

/-- One normalized squared-weight block preserves the zero-external face. -/
theorem generalSquaredWeightMap_appendZeroWeight
    {n m : ℕ} (r : ℕ) (lam : Fin n → ℝ) (external : Fin m → ℝ)
    (w : Fin n → ℝ) :
    generalSquaredWeightMap r (Fin.append lam external)
        (appendZeroWeight m w) =
      appendZeroWeight m (generalSquaredWeightMap r lam w) := by
  funext i
  unfold generalSquaredWeightMap
  rw [canonicalResidualPolynomial_appendZeroWeight,
    canonicalResidualEnergy_appendZeroWeight]
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [appendZeroWeight]
  · intro j
    simp [appendZeroWeight]

/-! ## The selected zero-external face -/

/-- Embed a core weight into the two-zero-coordinate face selected by a
configuration. -/
def SpectralElevatableHopfConfiguration.coreFaceWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (w : Fin (r + 2) → ℝ) : Fin ((r + 2) + 2) → ℝ :=
  appendZeroWeight 2 w

/-- A canonical block on the uncast selected spectrum restricts exactly to
the core block. -/
theorem SpectralElevatableHopfConfiguration.generalSquaredWeightMap_coreFace
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (w : Fin (r + 2) → ℝ) :
    generalSquaredWeightMap r source.uncastSpectrum (source.coreFaceWeight w) =
      source.coreFaceWeight
        (generalSquaredWeightMap r
          (source.germ.coreRoot source.parameter) w) := by
  exact generalSquaredWeightMap_appendZeroWeight r
    (source.germ.coreRoot source.parameter)
    (source.germ.externalRoot source.parameter) w

/-- Consequently the full two-block return restricts exactly to the core
two-block return on the zero-external face. -/
theorem SpectralElevatableHopfConfiguration.squaredWeightReturn_coreFace
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (w : Fin (r + 2) → ℝ) :
    generalSquaredWeightMap r source.uncastSpectrum
        (generalSquaredWeightMap r source.uncastSpectrum
          (source.coreFaceWeight w)) =
      source.coreFaceWeight
        (generalSquaredWeightMap r (source.germ.coreRoot source.parameter)
          (generalSquaredWeightMap r
            (source.germ.coreRoot source.parameter) w)) := by
  rw [source.generalSquaredWeightMap_coreFace,
    source.generalSquaredWeightMap_coreFace]

/-- The phase-`P` core point is an exact fixed point of the selected
two-block return on the zero-external face, provided normalization at zero is
regular in both phases. -/
theorem SpectralElevatableHopfConfiguration.coreFace_exactReturn_phaseP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hPzero : (source.P source.parameter).eval 0 ≠ 0)
    (hQzero : (source.Q source.parameter).eval 0 ≠ 0) :
    let phase := source.positiveScalarPhaseAtParameter
    let w := phase.factor.phaseWeightP phase.degree_ge_two phase.recovery
    generalSquaredWeightMap r source.uncastSpectrum
        (generalSquaredWeightMap r source.uncastSpectrum
          (source.coreFaceWeight w)) =
      source.coreFaceWeight w := by
  dsimp only
  rw [source.squaredWeightReturn_coreFace]
  have hreturn := source.coreSquaredWeightReturn hPzero hQzero
  dsimp only at hreturn
  have hroot :
      source.positiveScalarPhaseAtParameter.factor.coreRoot
          source.positiveScalarPhaseAtParameter.degree_ge_two =
        source.germ.coreRoot source.parameter := by
    funext i
    exact source.scalarFactor_coreRoot i
  rw [hroot] at hreturn
  exact congrArg source.coreFaceWeight hreturn

end

end ProofProject
