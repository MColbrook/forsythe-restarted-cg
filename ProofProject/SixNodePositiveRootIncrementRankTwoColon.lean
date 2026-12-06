module

public import ProofProject.SixNodePositiveRootIncrementCornerJet
public import ProofProject.SixNodeSignedSourceRootOuterRankTwoSquare

@[expose] public section


/-!
# Locally continuous positive-chart actual-primary root colons

The common-zero first jets for the two gap-normalized root increments are
divided by the rank-two pair of moving normals.  The remaining opposite-gap
factor is nonzero at an interior positive cluster and can therefore be
absorbed into a locally continuous transverse coefficient.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

/-- On a positive rank-two cluster, the lower gap-normalized root increment
has the exact local actual-primary colon. -/
theorem
    exists_sixNodePositiveTangentLowerRootGapNormalizedIncrement_colon_locallyContinuous_of_pairSubmersion
    {lam base : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    (hlam : Function.Injective lam)
    (hbasePos : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (horder : rho₀ < sigma₀)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0)
    (rankTwo : SixNodePositiveTangentMovingNormalPairSubmersionData
      lam base) :
    ∃ A B : SixNodeProbabilityTangent → ℝ,
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), ContinuousAt A p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), ContinuousAt B p) ∧
      A 0 = sixNodePositiveTangentLowerRootRegularizedPrincipal lam base 0 ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentCurrentLowerNormal lam base p = 0 →
        sixNodePositiveTangentCurrentUpperNormal lam base p = 0 →
        A p =
          sixNodePositiveTangentLowerRootRegularizedPrincipal lam base p) ∧
      ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p =
          sixNodePositiveTangentCurrentLowerNormal lam base p * A p +
            sixNodeUpperRootGapWeight lam
                (sixNodePositiveTangentCurrentUpperRoot lam base p) *
              sixNodePositiveTangentCurrentUpperNormal lam base p ^ 2 * B p := by
  let q := sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base
  let z := sixNodePositiveTangentCurrentLowerNormal lam base
  let s := sixNodePositiveTangentCurrentUpperNormal lam base
  let L := sixNodePositiveTangentLowerRootRegularizedPrincipal lam base
  let gap : SixNodeProbabilityTangent → ℝ := fun p ↦
    sixNodeUpperRootGapWeight lam
      (sixNodePositiveTangentCurrentUpperRoot lam base p)
  obtain ⟨hrho, hsigma, _hlowerDelta, _hupperDelta, hq, _hupperQ,
      hL, _hupperL⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hlam hdet henergy hdetNext henergyNext hfixed hK horder
        hlowerGap hupperGap
  obtain ⟨hz, hs⟩ := contDiffAt_sixNodePositiveTangentCurrentNormals
    hlam hbasePos hfixed hK horder
  have hnormalBase :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hbasePos hfixed).2.2
  have hnormalCoeff :
      sixNodeExplicitFactorNormalCoefficients lam base = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormalBase]
  have hz₀ : z 0 = 0 := by
    simp [z, sixNodePositiveTangentCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  have hs₀ : s 0 = 0 := by
    simp [s, sixNodePositiveTangentCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]
  have hcorner : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
    simpa only [q, z, s, L] using
      eventually_sixNodePositiveTangentLowerRootGapNormalizedRemainder_corner_jet
        hlam hbasePos hsum hdet henergy hdetNext henergyNext hfixed hK
          horder hlowerGap hupperGap
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ :=
    exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
      (q := q) (z := z) (s := s) (L := L)
      (vS := rankTwo.upperVector) (vZ := rankTwo.lowerVector)
      (hq.of_le (by norm_num)) (hz.of_le (by norm_num))
      (hs.of_le (by norm_num)) (hL.of_le (by norm_num)) hz₀ hs₀
      rankTwo.upper_upper rankTwo.upper_lower
      rankTwo.lower_upper rankTwo.lower_lower hcorner
  have hgap : ContDiffAt ℝ 4 gap 0 := by
    change ContDiffAt ℝ 4 (fun p ↦
      (sixNodePositiveTangentCurrentUpperRoot lam base p - lam 3) *
        (lam 4 - sixNodePositiveTangentCurrentUpperRoot lam base p)) 0
    exact ((hsigma.of_le (by norm_num)).sub contDiffAt_const).mul
      (contDiffAt_const.sub (hsigma.of_le (by norm_num)))
  obtain ⟨_hrho₀, hsigma₀⟩ := positiveTangent_currentRoots_origin_eq hK horder
  have hgap₀ : gap 0 ≠ 0 := by
    change sixNodeUpperRootGapWeight lam
      (sixNodePositiveTangentCurrentUpperRoot lam base 0) ≠ 0
    rw [hsigma₀]
    exact hupperGap
  let A : SixNodeProbabilityTangent → ℝ := fun p ↦
    L p + z p * a p + s p * cross p
  let B : SixNodeProbabilityTangent → ℝ := fun p ↦ b p / gap p
  have hA : ContDiffAt ℝ 4 A 0 :=
    (hL.of_le (by norm_num) |>.add ((hz.of_le (by norm_num)).mul ha)).add
      ((hs.of_le (by norm_num)).mul hcross)
  have hB : ContDiffAt ℝ 4 B 0 := hb.div hgap hgap₀
  have hA₀ : A 0 = L 0 := by simp [A, hz₀, hs₀]
  have hgapNe : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), gap p ≠ 0 :=
    hgap.continuousAt (eventually_ne_nhds hgap₀)
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hA.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hB.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · simpa only [A, L] using hA₀
  · filter_upwards [] with p hzP hsP
    simp [A, L, z, s, hzP, hsP]
  · filter_upwards [hsquare, hgapNe] with p hsquareP hgapP
    change q p = z p * A p + gap p * s p ^ 2 * B p
    rw [hsquareP]
    dsimp only [A, B]
    field_simp [hgapP]

/-- On a positive rank-two cluster, the upper gap-normalized root increment
has the reflected exact local actual-primary colon. -/
theorem
    exists_sixNodePositiveTangentUpperRootGapNormalizedIncrement_colon_locallyContinuous_of_pairSubmersion
    {lam base : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    (hlam : Function.Injective lam)
    (hbasePos : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (horder : rho₀ < sigma₀)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0)
    (rankTwo : SixNodePositiveTangentMovingNormalPairSubmersionData
      lam base) :
    ∃ A B : SixNodeProbabilityTangent → ℝ,
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), ContinuousAt A p) ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), ContinuousAt B p) ∧
      A 0 = sixNodePositiveTangentUpperRootRegularizedPrincipal lam base 0 ∧
      (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentCurrentUpperNormal lam base p = 0 →
        sixNodePositiveTangentCurrentLowerNormal lam base p = 0 →
        A p =
          sixNodePositiveTangentUpperRootRegularizedPrincipal lam base p) ∧
      ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p =
          sixNodePositiveTangentCurrentUpperNormal lam base p * A p +
            sixNodeLowerRootGapWeight lam
                (sixNodePositiveTangentCurrentLowerRoot lam base p) *
              sixNodePositiveTangentCurrentLowerNormal lam base p ^ 2 * B p := by
  let q := sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base
  let z := sixNodePositiveTangentCurrentUpperNormal lam base
  let s := sixNodePositiveTangentCurrentLowerNormal lam base
  let L := sixNodePositiveTangentUpperRootRegularizedPrincipal lam base
  let gap : SixNodeProbabilityTangent → ℝ := fun p ↦
    sixNodeLowerRootGapWeight lam
      (sixNodePositiveTangentCurrentLowerRoot lam base p)
  obtain ⟨hrho, hsigma, _hlowerDelta, _hupperDelta, _hlowerQ, hq,
      _hlowerL, hL⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hlam hdet henergy hdetNext henergyNext hfixed hK horder
        hlowerGap hupperGap
  obtain ⟨hs, hz⟩ := contDiffAt_sixNodePositiveTangentCurrentNormals
    hlam hbasePos hfixed hK horder
  have hnormalBase :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hbasePos hfixed).2.2
  have hnormalCoeff :
      sixNodeExplicitFactorNormalCoefficients lam base = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormalBase]
  have hz₀ : z 0 = 0 := by
    simp [z, sixNodePositiveTangentCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]
  have hs₀ : s 0 = 0 := by
    simp [s, sixNodePositiveTangentCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  have hcorner : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
      z p = 0 → s p = 0 →
        q p - z p * L p = 0 ∧
          fderiv ℝ (fun x ↦ q x - z x * L x) p = 0 := by
    simpa only [q, z, s, L] using
      eventually_sixNodePositiveTangentUpperRootGapNormalizedRemainder_corner_jet
        hlam hbasePos hsum hdet henergy hdetNext henergyNext hfixed hK
          horder hlowerGap hupperGap
  obtain ⟨a, cross, b, ha, hcross, hb, hsquare⟩ :=
    exists_contDiffAt_intrinsicSquare_of_pair_submersion_corner_jet
      (q := q) (z := z) (s := s) (L := L)
      (vS := rankTwo.lowerVector) (vZ := rankTwo.upperVector)
      (hq.of_le (by norm_num)) (hz.of_le (by norm_num))
      (hs.of_le (by norm_num)) (hL.of_le (by norm_num)) hz₀ hs₀
      rankTwo.lower_lower rankTwo.lower_upper
      rankTwo.upper_lower rankTwo.upper_upper hcorner
  have hgap : ContDiffAt ℝ 4 gap 0 := by
    change ContDiffAt ℝ 4 (fun p ↦
      (sixNodePositiveTangentCurrentLowerRoot lam base p - lam 1) *
        (lam 2 - sixNodePositiveTangentCurrentLowerRoot lam base p)) 0
    exact ((hrho.of_le (by norm_num)).sub contDiffAt_const).mul
      (contDiffAt_const.sub (hrho.of_le (by norm_num)))
  obtain ⟨hrho₀, _hsigma₀⟩ := positiveTangent_currentRoots_origin_eq hK horder
  have hgap₀ : gap 0 ≠ 0 := by
    change sixNodeLowerRootGapWeight lam
      (sixNodePositiveTangentCurrentLowerRoot lam base 0) ≠ 0
    rw [hrho₀]
    exact hlowerGap
  let A : SixNodeProbabilityTangent → ℝ := fun p ↦
    L p + z p * a p + s p * cross p
  let B : SixNodeProbabilityTangent → ℝ := fun p ↦ b p / gap p
  have hA : ContDiffAt ℝ 4 A 0 :=
    (hL.of_le (by norm_num) |>.add ((hz.of_le (by norm_num)).mul ha)).add
      ((hs.of_le (by norm_num)).mul hcross)
  have hB : ContDiffAt ℝ 4 B 0 := hb.div hgap hgap₀
  have hA₀ : A 0 = L 0 := by simp [A, hz₀, hs₀]
  have hgapNe : ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent), gap p ≠ 0 :=
    hgap.continuousAt (eventually_ne_nhds hgap₀)
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hA.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · filter_upwards [hB.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  · simpa only [A, L] using hA₀
  · filter_upwards [] with p hzP hsP
    simp [A, L, z, s, hzP, hsP]
  · filter_upwards [hsquare, hgapNe] with p hsquareP hgapP
    change q p = z p * A p + gap p * s p ^ 2 * B p
    rw [hsquareP]
    dsimp only [A, B]
    field_simp [hgapP]

end

end ProofProject
