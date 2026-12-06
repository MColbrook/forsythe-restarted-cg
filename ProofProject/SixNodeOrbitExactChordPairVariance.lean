module

public import ProofProject.SixNodeEndpointHarmonicWeights
public import ProofProject.SixNodeOrbitExactChordNormal

@[expose] public section


/-!
# Endpoint-pair variance on an actual six-node orbit

The exact signed chord formula contains one scalar shift common to all six
coordinates.  Pairing the two nodes around each second-kind root removes
that scalar by weighted variance.  The resulting quantities are precisely
differences of the affine remainder divided by the recovered quadratic.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

namespace SixNodeOrbitNormalSequenceData

/-- The rational affine-remainder value which occurs in one exact signed
chord coordinate. -/
def phaseZeroChordQuotient
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) (i : Fin 6) : ℝ :=
  (sixNodeFactorRemainder (data.phase0 n).secondKind
      (sixNodeNodalPolynomial lam * data.normal0 n)).eval (lam i) /
    (data.phase0 n).secondKind.eval (lam i)

/-- The common scalar shift in all six exact chord coordinates. -/
def phaseZeroChordCenter
    {lam weight rho sigma}
    (data : SixNodeOrbitNormalSequenceData lam weight rho sigma)
    (n : ℕ) : ℝ :=
  (data.phase1 n).energy -
    Real.sqrt ((data.phase0 n).energy * (data.phase1 n).energy)

/-- The lower endpoint pair controls its root gap times the squared
difference of rational remainder values.  The energy product is kept on the
right so that this identity is exact before a later uniform energy bound. -/
theorem phaseZero_lowerEndpoint_pairVariance
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) {unitOneMin unitTwoMin : ℝ}
    (hunitOneMin : 0 < unitOneMin) (hunitTwoMin : 0 < unitTwoMin)
    (hunitOne : unitOneMin ≤
      sixNodeLowerLeftEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n))
    (hunitTwo : unitTwoMin ≤
      sixNodeLowerRightEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n)) :
    (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
          sixNodeLowerRootGapWeight lam (rho n) *
          (data.phaseZeroChordQuotient n 1 -
            data.phaseZeroChordQuotient n 2) ^ 2 ≤
      (data.phase0 n).energy * (data.phase1 n).energy *
        ((y (2 * shift + 2 * n + 2) 1 -
              y (2 * shift + 2 * n) 1) ^ 2 +
          (y (2 * shift + 2 * n + 2) 2 -
              y (2 * shift + 2 * n) 2) ^ 2) := by
  let phase := data.phase0 n
  let center := data.phaseZeroChordCenter n
  let A := data.phaseZeroChordQuotient n 1
  let B := data.phaseZeroChordQuotient n 2
  have hfactor : phase.secondKind =
      (X - C (rho n)) * (X - C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      phase.secondKind_monic (data.root0 n).1
  have hcubic (i : Fin 6) : phase.cubic.eval (lam i) ≠ 0 := by
    rw [(data.phase0_canonical n).cubic_eq,
      sixNodeCanonicalCubic_eval, threeStepWeightEval_spectralWeight]
    exact threeStepEval_ne_zero_of_orbit_nonzero hblock hnonzero
      (2 * shift + 2 * n) i
  have hvariance := phase.lowerEndpoint_weightedVariance_lowerBound
    hfactor (hcubic 1) (hcubic 2) (data.root0 n).2.1
    hunitOneMin hunitTwoMin hunitOne hunitTwo
    (c := center) (A := A) (B := B)
  have henergy0 : 0 < phase.energy := by
    rw [(data.phase0_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    exact isThreeStepSpectralBlock_energy_pos
      (hblock (2 * shift + 2 * n))
  have henergy1 : 0 < (data.phase1 n).energy := by
    rw [(data.phase1_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    exact isThreeStepSpectralBlock_energy_pos
      (hblock (2 * shift + 2 * n + 1))
  have henergy : phase.energy * (data.phase1 n).energy ≠ 0 :=
    (mul_pos henergy0 henergy1).ne'
  have henergy0ne : (data.phase0 n).energy ≠ 0 :=
    (data.phase0 n).energy_ne
  have hcomponent (i : Fin 6) :=
    data.phaseZero_signedChord_component_sq_strict hord hblock n i
  have hweight (i : Fin 6) :
      phase.weight i = spectralWeight (y (2 * shift + 2 * n)) i := by
    exact congrFun (data.phase0_canonical n).weight_eq i
  have hone : phase.weight 1 * (center - A) ^ 2 =
      phase.energy * (data.phase1 n).energy *
        (y (2 * shift + 2 * n + 2) 1 -
          y (2 * shift + 2 * n) 1) ^ 2 := by
    rw [hcomponent 1]
    rw [hweight 1]
    dsimp [phase, center, A, phaseZeroChordCenter,
      phaseZeroChordQuotient]
    field_simp [henergy, henergy0ne]
  have htwo : phase.weight 2 * (center - B) ^ 2 =
      phase.energy * (data.phase1 n).energy *
        (y (2 * shift + 2 * n + 2) 2 -
          y (2 * shift + 2 * n) 2) ^ 2 := by
    rw [hcomponent 2]
    rw [hweight 2]
    dsimp [phase, center, B, phaseZeroChordCenter,
      phaseZeroChordQuotient]
    field_simp [henergy, henergy0ne]
  change
    (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
          sixNodeLowerRootGapWeight lam (rho n) * (A - B) ^ 2 ≤ _
  calc
    (unitOneMin * unitTwoMin / (unitOneMin + unitTwoMin)) *
          sixNodeLowerRootGapWeight lam (rho n) * (A - B) ^ 2 ≤
        phase.weight 1 * (center - A) ^ 2 +
          phase.weight 2 * (center - B) ^ 2 := hvariance
    _ = _ := by rw [hone, htwo]; ring

/-- The corresponding upper endpoint-pair variance estimate. -/
theorem phaseZero_upperEndpoint_pairVariance
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (n : ℕ) {unitThreeMin unitFourMin : ℝ}
    (hunitThreeMin : 0 < unitThreeMin) (hunitFourMin : 0 < unitFourMin)
    (hunitThree : unitThreeMin ≤
      sixNodeUpperLeftEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n))
    (hunitFour : unitFourMin ≤
      sixNodeUpperRightEndpointRecoveryUnit
        (data.phase0 n) (rho n) (sigma n)) :
    (unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)) *
          sixNodeUpperRootGapWeight lam (sigma n) *
          (data.phaseZeroChordQuotient n 3 -
            data.phaseZeroChordQuotient n 4) ^ 2 ≤
      (data.phase0 n).energy * (data.phase1 n).energy *
        ((y (2 * shift + 2 * n + 2) 3 -
              y (2 * shift + 2 * n) 3) ^ 2 +
          (y (2 * shift + 2 * n + 2) 4 -
              y (2 * shift + 2 * n) 4) ^ 2) := by
  let phase := data.phase0 n
  let center := data.phaseZeroChordCenter n
  let A := data.phaseZeroChordQuotient n 3
  let B := data.phaseZeroChordQuotient n 4
  have hfactor : phase.secondKind =
      (X - C (rho n)) * (X - C (sigma n)) :=
    monicQuadratic_eq_of_returnedRootPair
      phase.secondKind_monic (data.root0 n).1
  have hcubic (i : Fin 6) : phase.cubic.eval (lam i) ≠ 0 := by
    rw [(data.phase0_canonical n).cubic_eq,
      sixNodeCanonicalCubic_eval, threeStepWeightEval_spectralWeight]
    exact threeStepEval_ne_zero_of_orbit_nonzero hblock hnonzero
      (2 * shift + 2 * n) i
  have hvariance := phase.upperEndpoint_weightedVariance_lowerBound
    hfactor (hcubic 3) (hcubic 4) (data.root0 n).2.2
    hunitThreeMin hunitFourMin hunitThree hunitFour
    (c := center) (A := A) (B := B)
  have henergy0 : 0 < phase.energy := by
    rw [(data.phase0_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    exact isThreeStepSpectralBlock_energy_pos
      (hblock (2 * shift + 2 * n))
  have henergy1 : 0 < (data.phase1 n).energy := by
    rw [(data.phase1_canonical n).energy_eq,
      threeStepWeightEnergy_spectralWeight]
    exact isThreeStepSpectralBlock_energy_pos
      (hblock (2 * shift + 2 * n + 1))
  have henergy : phase.energy * (data.phase1 n).energy ≠ 0 :=
    (mul_pos henergy0 henergy1).ne'
  have henergy0ne : (data.phase0 n).energy ≠ 0 :=
    (data.phase0 n).energy_ne
  have hcomponent (i : Fin 6) :=
    data.phaseZero_signedChord_component_sq_strict hord hblock n i
  have hweight (i : Fin 6) :
      phase.weight i = spectralWeight (y (2 * shift + 2 * n)) i := by
    exact congrFun (data.phase0_canonical n).weight_eq i
  have hthree : phase.weight 3 * (center - A) ^ 2 =
      phase.energy * (data.phase1 n).energy *
        (y (2 * shift + 2 * n + 2) 3 -
          y (2 * shift + 2 * n) 3) ^ 2 := by
    rw [hcomponent 3]
    rw [hweight 3]
    dsimp [phase, center, A, phaseZeroChordCenter,
      phaseZeroChordQuotient]
    field_simp [henergy, henergy0ne]
  have hfour : phase.weight 4 * (center - B) ^ 2 =
      phase.energy * (data.phase1 n).energy *
        (y (2 * shift + 2 * n + 2) 4 -
          y (2 * shift + 2 * n) 4) ^ 2 := by
    rw [hcomponent 4]
    rw [hweight 4]
    dsimp [phase, center, B, phaseZeroChordCenter,
      phaseZeroChordQuotient]
    field_simp [henergy, henergy0ne]
  change
    (unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)) *
          sixNodeUpperRootGapWeight lam (sigma n) * (A - B) ^ 2 ≤ _
  calc
    (unitThreeMin * unitFourMin / (unitThreeMin + unitFourMin)) *
          sixNodeUpperRootGapWeight lam (sigma n) * (A - B) ^ 2 ≤
        phase.weight 3 * (center - A) ^ 2 +
          phase.weight 4 * (center - B) ^ 2 := hvariance
    _ = _ := by rw [hthree, hfour]; ring

end SixNodeOrbitNormalSequenceData

end

end ProofProject
