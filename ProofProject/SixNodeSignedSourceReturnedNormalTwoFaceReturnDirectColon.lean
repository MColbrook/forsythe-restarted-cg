module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnConstructor
public import ProofProject.SubmersionFirstOrderDivision

@[expose] public section


/-!
# Direct smooth colon division on a scalar-submersion stratum

The reduced horizontal colon in colon-ideal identity can be obtained without associated
primes whenever the primary face normal is a scalar submersion. First
divide the restriction of the square coefficient to the horizontal face
by that scalar normal. Extend the quotient constantly in the signed
amplitude and divide the residual by the amplitude itself.

The output is the exact reduced-colon identity required by
`SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData`, with a `C²`
transverse coefficient. Thus on a submersion stratum the only geometric
input left is vanishing of the particular square coefficient on
the zero-normal face; no radicality, minimal-prime, or Noetherian premise
occurs.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A nonzero real conormal can always be normalized to take the value
one on a transverse vector. -/
theorem exists_apply_eq_one_of_continuousLinearMap_ne_zero
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ v : E, L v = 1 := by
  have hex : ∃ v : E, L v ≠ 0 := by
    by_contra hnone
    apply hL
    ext v
    by_contra hv
    exact hnone ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  refine ⟨(L v)⁻¹ • v, ?_⟩
  rw [map_smul]
  simp [hv]

/-- Direct reduced-colon division on a scalar-submersion horizontal face.

The `C⁴` hypotheses are automatic for analytic square
coefficients. -/
theorem exists_reducedColon_of_face_scalar_submersion
    {b z : P × ℝ → ℝ} {p₀ v : P}
    (hb : ContDiffAt ℝ 4 b (p₀, 0))
    (hz : ContDiffAt ℝ 4 z (p₀, 0))
    (hz0 : z (p₀, 0) = 0)
    (hv : fderiv ℝ (fun p : P ↦ z (p, 0)) p₀ v = 1)
    (hzero : ∀ᶠ p in nhds p₀, z (p, 0) = 0 → b (p, 0) = 0) :
    ∃ colonAmp colonPrimary : P × ℝ → ℝ,
      ContDiffAt ℝ 2 colonAmp (p₀, 0) ∧
      ContDiffAt ℝ 3 colonPrimary (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        b p = p.2 * colonAmp p + z p * colonPrimary p := by
  let face : P → P × ℝ := fun p ↦ (p, 0)
  let bFace : P → ℝ := fun p ↦ b (p, 0)
  let zFace : P → ℝ := fun p ↦ z (p, 0)
  have hface : ContDiffAt ℝ 4 face p₀ := by
    dsimp only [face]
    fun_prop
  have hbFace : ContDiffAt ℝ 4 bFace p₀ := by
    exact hb.comp p₀ hface
  have hzFace : ContDiffAt ℝ 4 zFace p₀ := by
    exact hz.comp p₀ hface
  obtain ⟨primaryFace, hprimaryFace, hfaceFactor⟩ :=
    exists_contDiffAt_factor_of_scalar_submersion
      (n := 3) hzFace (by simpa only [zFace] using hz0)
        (by simpa only [zFace] using hv) hbFace
        (by simpa only [zFace, bFace] using hzero)
  let colonPrimary : P × ℝ → ℝ := fun p ↦ primaryFace p.1
  let residual : P × ℝ → ℝ := fun p ↦
    b p - z p * colonPrimary p
  have hprimary : ContDiffAt ℝ 3 colonPrimary (p₀, 0) := by
    exact hprimaryFace.comp (p₀, 0) (by fun_prop)
  have hresidual : ContDiffAt ℝ 3 residual (p₀, 0) := by
    exact (hb.of_le (by norm_num)).sub
      ((hz.of_le (by norm_num)).mul hprimary)
  have hresidualFace : ∀ᶠ p in nhds p₀, residual (p, 0) = 0 := by
    filter_upwards [hfaceFactor] with p hp
    dsimp only [residual, colonPrimary, bFace, zFace] at hp ⊢
    change b (p, 0) = z (p, 0) * primaryFace p at hp
    exact sub_eq_zero.mpr hp
  obtain ⟨colonAmp, hcolonAmp, hampFactor⟩ :=
    exists_contDiffAt_factor_last (n := 2) hresidual hresidualFace
  refine ⟨colonAmp, colonPrimary, hcolonAmp, hprimary, ?_⟩
  filter_upwards [hampFactor] with p hp
  change b p - z p * colonPrimary p = p.2 • colonAmp p at hp
  simp only [smul_eq_mul] at hp
  linarith

/-! ## Actual paired returned-normal package -/

/-- The actual intrinsic-square coefficients together with the two face inputs needed by the direct submersion colon argument.

Compared with `SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData`, this
structure has no colon coefficients. It instead records, on each reflected
horizontal face, a normalized scalar-normal direction and pointwise
vanishing of the particular `s²` coefficient on the zero-normal sheet. -/
structure SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairDirectFaceData
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) where
  lowerQuad :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerCross :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerB :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerQuad_continuousAt : ContinuousAt lowerQuad 0
  lowerCross_continuousAt : ContinuousAt lowerCross 0
  lowerB_contDiffAt : ContDiffAt ℝ 4 lowerB 0
  lower_intrinsicSquare : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot p -
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ^ 2 * lowerQuad p +
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p *
          sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p * lowerCross p +
        sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * lowerB p
  lowerPrimaryFace_fderiv_ne :
    fderiv ℝ
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot (p, 0)) 0 ≠ 0
  lowerB_zero_on_primaryFace :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        lowerB (p, 0) = 0
  upperQuad :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperCross :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperB :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperQuad_continuousAt : ContinuousAt upperQuad 0
  upperCross_continuousAt : ContinuousAt upperCross 0
  upperB_contDiffAt : ContDiffAt ℝ 4 upperB 0
  upper_intrinsicSquare : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot p -
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ^ 2 * upperQuad p +
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p *
          sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p * upperCross p +
        sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * upperB p
  upperPrimaryFace_fderiv_ne :
    fderiv ℝ
      (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot (p, 0)) 0 ≠ 0
  upperB_zero_on_primaryFace :
    ∀ᶠ p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ
        in nhds 0,
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot (p, 0) = 0 →
        upperB (p, 0) = 0

/-- On scalar-submersion strata the direct face data constructs every
paired field except the two exact transverse values. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_directFaceData
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairDirectFaceData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  let lowerZ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let upperZ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  have hlowerZ : AnalyticAt ℝ lowerZ 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hupperZ : AnalyticAt ℝ upperZ 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hnorm0 := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hsourceZero :
      (((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ), 0) :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) = 0 := by
    simp
  obtain ⟨lowerFaceDirection, hlowerFaceDirection⟩ :=
    exists_apply_eq_one_of_continuousLinearMap_ne_zero _
      d.lowerPrimaryFace_fderiv_ne
  obtain ⟨upperFaceDirection, hupperFaceDirection⟩ :=
    exists_apply_eq_one_of_continuousLinearMap_ne_zero _
      d.upperPrimaryFace_fderiv_ne
  obtain ⟨lowerColonAmp, lowerColonPrimary,
      hlowerColonAmp, hlowerColonPrimary, hlowerColon⟩ :=
    exists_reducedColon_of_face_scalar_submersion
      (b := d.lowerB) (z := lowerZ)
      d.lowerB_contDiffAt
      hlowerZ.contDiffAt
      (by rw [hsourceZero]; exact hnorm0.1)
      (by simpa only [lowerZ] using hlowerFaceDirection)
      (by simpa only [lowerZ] using d.lowerB_zero_on_primaryFace)
  obtain ⟨upperColonAmp, upperColonPrimary,
      hupperColonAmp, hupperColonPrimary, hupperColon⟩ :=
    exists_reducedColon_of_face_scalar_submersion
      (b := d.upperB) (z := upperZ)
      d.upperB_contDiffAt
      hupperZ.contDiffAt
      (by rw [hsourceZero]; exact hnorm0.2.2.1)
      (by simpa only [upperZ] using hupperFaceDirection)
      (by simpa only [upperZ] using d.upperB_zero_on_primaryFace)
  refine ⟨{
    lowerQuad := d.lowerQuad
    lowerCross := d.lowerCross
    lowerB := d.lowerB
    lowerColonAmp := lowerColonAmp
    lowerColonPrimary := lowerColonPrimary
    lowerQuad_continuousAt := d.lowerQuad_continuousAt
    lowerCross_continuousAt := d.lowerCross_continuousAt
    lowerColonAmp_contDiffAt := hlowerColonAmp
    lowerColonPrimary_continuousAt := hlowerColonPrimary.continuousAt
    lower_intrinsicSquare := d.lower_intrinsicSquare
    lower_reducedColon := by
      rw [hsourceZero] at hlowerColon
      simpa only [lowerZ] using hlowerColon
    upperQuad := d.upperQuad
    upperCross := d.upperCross
    upperB := d.upperB
    upperColonAmp := upperColonAmp
    upperColonPrimary := upperColonPrimary
    upperQuad_continuousAt := d.upperQuad_continuousAt
    upperCross_continuousAt := d.upperCross_continuousAt
    upperColonAmp_contDiffAt := hupperColonAmp
    upperColonPrimary_continuousAt := hupperColonPrimary.continuousAt
    upper_intrinsicSquare := d.upper_intrinsicSquare
    upper_reducedColon := by
      rw [hsourceZero] at hupperColon
      simpa only [upperZ] using hupperColon }⟩

end

end ProofProject
