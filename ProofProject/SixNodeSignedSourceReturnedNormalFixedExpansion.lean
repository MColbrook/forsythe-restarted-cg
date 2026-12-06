module

public import ProofProject.SixNodeSignedSourceReturnedNormalColon

@[expose] public section


/-!
# Fixed returned-normal expansion from the intrinsic square jet

The neutral-free geometric argument does not need the full colon factorization. It is enough that the returned normal dominate one
fixed multiple `m < 1` of the incoming normal on its nonnegative half-line.

This module treats the strictly weaker collision-local input. An intrinsic
square expansion

`F = z*L + z^2*a + z*s*cross + s^2*b`

with `L(0)=1` and `b(0)>0` already gives `m*z <= F` near the base whenever
`z >= 0`. No quotient by `z`, support-face ideal membership, or opposite
normal colon cancellation is used.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2000000

/-- A coefficient-form square jet gives fixed forward expansion as soon as
its pure transverse term is nonnegative on the germ.  This is the common
core of the interior and signed-endpoint variants below. -/
theorem eventually_fixedMultiplier_forward_of_intrinsicSquareJet_of_nonnegativeTransverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {F z s L a cross b : E → ℝ} {m : ℝ}
    (hz : ContinuousAt z x₀) (hz₀ : z x₀ = 0)
    (hs : ContinuousAt s x₀) (hs₀ : s x₀ = 0)
    (hL : ContinuousAt L x₀) (hL₀ : L x₀ = 1)
    (ha : ContinuousAt a x₀)
    (hcross : ContinuousAt cross x₀)
    (hm : m < 1)
    (hbNonnegative : ∀ᶠ p in nhds x₀, 0 ≤ b p)
    (hjet : ∀ᶠ p in nhds x₀,
      F p = z p * L p + z p ^ 2 * a p +
        z p * s p * cross p + s p ^ 2 * b p) :
    ∀ᶠ p in nhds x₀, 0 ≤ z p → m * z p ≤ F p := by
  let epsilon : ℝ := (1 - m) / 4
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    linarith
  have hLlower : ∀ᶠ p in nhds x₀, 1 - epsilon < L p := by
    apply hL
    rw [hL₀]
    exact eventually_gt_nhds (by linarith)
  have hza : ContinuousAt (z * a) x₀ := hz.mul ha
  have hza₀ : (z * a) x₀ = 0 := by
    simp [hz₀]
  have hzaLower : ∀ᶠ p in nhds x₀, -epsilon < z p * a p := by
    have hzaT : Tendsto (z * a) (nhds x₀) (nhds 0) := by
      simpa only [hza₀] using hza.tendsto
    have h := hzaT.eventually (eventually_gt_nhds (show -epsilon < (0 : ℝ) by
      exact neg_lt_zero.mpr hepsilon))
    simpa only [Pi.mul_apply] using h
  have hsc : ContinuousAt (s * cross) x₀ := hs.mul hcross
  have hsc₀ : (s * cross) x₀ = 0 := by
    simp [hs₀]
  have hscLower : ∀ᶠ p in nhds x₀, -epsilon < s p * cross p := by
    have hscT : Tendsto (s * cross) (nhds x₀) (nhds 0) := by
      simpa only [hsc₀] using hsc.tendsto
    have h := hscT.eventually (eventually_gt_nhds (show -epsilon < (0 : ℝ) by
      exact neg_lt_zero.mpr hepsilon))
    simpa only [Pi.mul_apply] using h
  filter_upwards [hjet, hLlower, hzaLower, hscLower, hbNonnegative] with
      p hp hLp hzap hscp hbp
  intro hzp
  have hcoefficient : m ≤ L p + z p * a p + s p * cross p := by
    dsimp only [epsilon] at hLp hzap hscp
    linarith
  have hprimary : m * z p ≤
      z p * (L p + z p * a p + s p * cross p) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hcoefficient hzp
  have htransverse : 0 ≤ s p ^ 2 * b p :=
    mul_nonneg (sq_nonneg _) hbp
  rw [hp]
  calc
    m * z p ≤ z p * (L p + z p * a p + s p * cross p) := hprimary
    _ ≤ z p * L p + z p ^ 2 * a p +
          z p * s p * cross p + s p ^ 2 * b p := by
      nlinarith

/-- A coefficient-form intrinsic square jet with positive transverse
coefficient gives a fixed positive-half-line expansion for every `m < 1`.

The ambient source may have arbitrary finite dimension.  Thus this lemma
applies unchanged when the two intrinsic normals fail to be ordinary local
coordinates at a common-factor collision. -/
theorem eventually_fixedMultiplier_forward_of_intrinsicSquareJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {F z s L a cross b : E → ℝ} {m : ℝ}
    (hz : ContinuousAt z x₀) (hz₀ : z x₀ = 0)
    (hs : ContinuousAt s x₀) (hs₀ : s x₀ = 0)
    (hL : ContinuousAt L x₀) (hL₀ : L x₀ = 1)
    (ha : ContinuousAt a x₀)
    (hcross : ContinuousAt cross x₀)
    (hb : ContinuousAt b x₀) (hb₀ : 0 < b x₀)
    (hm : m < 1)
    (hjet : ∀ᶠ p in nhds x₀,
      F p = z p * L p + z p ^ 2 * a p +
        z p * s p * cross p + s p ^ 2 * b p) :
    ∀ᶠ p in nhds x₀, 0 ≤ z p → m * z p ≤ F p := by
  have hbNonnegative : ∀ᶠ p in nhds x₀, 0 ≤ b p := by
    have hbPos : ∀ᶠ p in nhds x₀, 0 < b p :=
      hb (eventually_gt_nhds hb₀)
    exact hbPos.mono fun _ hp ↦ hp.le
  exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet_of_nonnegativeTransverse
    hz hz₀ hs hs₀ hL hL₀ ha hcross hm hbNonnegative hjet

/-- Signed-endpoint form of the fixed expansion.  The opposite endpoint
gap vanishes at the chart centre, so the positive term is naturally
`y²*s²*q` with `q(0) > 0`, rather than `s²*b` with `b(0) > 0`. -/
theorem eventually_fixedMultiplier_forward_of_intrinsicEndpointSquareJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {F z s y L a cross q : E → ℝ} {m : ℝ}
    (hz : ContinuousAt z x₀) (hz₀ : z x₀ = 0)
    (hs : ContinuousAt s x₀) (hs₀ : s x₀ = 0)
    (hL : ContinuousAt L x₀) (hL₀ : L x₀ = 1)
    (ha : ContinuousAt a x₀)
    (hcross : ContinuousAt cross x₀)
    (hq : ContinuousAt q x₀) (hq₀ : 0 < q x₀)
    (hm : m < 1)
    (hjet : ∀ᶠ p in nhds x₀,
      F p = z p * L p + z p ^ 2 * a p +
        z p * s p * cross p + y p ^ 2 * s p ^ 2 * q p) :
    ∀ᶠ p in nhds x₀, 0 ≤ z p → m * z p ≤ F p := by
  let b : E → ℝ := fun p ↦ y p ^ 2 * q p
  have hbNonnegative : ∀ᶠ p in nhds x₀, 0 ≤ b p := by
    have hqPos : ∀ᶠ p in nhds x₀, 0 < q p :=
      hq (eventually_gt_nhds hq₀)
    filter_upwards [hqPos] with p hp
    exact mul_nonneg (sq_nonneg _) hp.le
  have hjet' : ∀ᶠ p in nhds x₀,
      F p = z p * L p + z p ^ 2 * a p +
        z p * s p * cross p + s p ^ 2 * b p := by
    filter_upwards [hjet] with p hp
    rw [hp]
    dsimp only [b]
    ring
  exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet_of_nonnegativeTransverse
    hz hz₀ hs hs₀ hL hL₀ ha hcross hm hbNonnegative hjet'

/-! ## Actual raw signed-source specializations -/

/-- Collision-safe fixed expansion for the returned lower moving
normal. Compared with the boundary estimates, the hypotheses contain only the intrinsic
square jet and positivity of its pure-opposite coefficient at the base. -/
theorem
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_intrinsicSquareJet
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
    {L a cross b :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0) (hL₀ : L 0 = 1)
    (ha : AnalyticAt ℝ a 0)
    (hcross : AnalyticAt ℝ cross 0)
    (hb : AnalyticAt ℝ b 0) (hb₀ : 0 < b 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p ^ 2 * a p +
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p *
            sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p * cross p +
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p := by
  have hz :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hs :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet
    hz hnorm₀.1 hs hnorm₀.2.1 hL.continuousAt hL₀
      ha.continuousAt hcross.continuousAt hb.continuousAt hb₀ hm hjet

/-- Reflected fixed expansion for the returned upper moving normal. -/
theorem
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_intrinsicSquareJet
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
    {L a cross b :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0) (hL₀ : L 0 = 1)
    (ha : AnalyticAt ℝ a 0)
    (hcross : AnalyticAt ℝ cross 0)
    (hb : AnalyticAt ℝ b 0) (hb₀ : 0 < b 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p ^ 2 * a p +
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p *
            sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p * cross p +
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p := by
  have hz :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hs :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet
    hz hnorm₀.2.2.1 hs hnorm₀.2.2.2 hL.continuousAt hL₀
      ha.continuousAt hcross.continuousAt hb.continuousAt hb₀ hm hjet

/-! ## Endpoint-compatible actual raw specializations -/

/-- Actual lower returned-normal expansion in the form compatible with a
signed upper endpoint.  The last raw coordinate is that endpoint's signed
amplitude, so its square supplies the vanishing opposite gap. -/
theorem
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_intrinsicEndpointSquareJet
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
    {L a cross q :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContinuousAt L 0) (hL₀ : L 0 = 1)
    (ha : ContinuousAt a 0)
    (hcross : ContinuousAt cross 0)
    (hq : ContinuousAt q 0) (hq₀ : 0 < q 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p ^ 2 * a p +
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p *
            sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p * cross p +
          p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * q p)
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p := by
  have hz :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hs :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  exact eventually_fixedMultiplier_forward_of_intrinsicEndpointSquareJet
    (y := fun p ↦ p.2) hz hnorm₀.1 hs hnorm₀.2.1
      hL hL₀ ha hcross hq hq₀ hm hjet

/-- Reflected endpoint-compatible expansion for the upper returned
normal. In the reflected collision ordering the last coordinate is the
signed lower endpoint amplitude. -/
theorem
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_intrinsicEndpointSquareJet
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
    {L a cross q :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContinuousAt L 0) (hL₀ : L 0 = 1)
    (ha : ContinuousAt a 0)
    (hcross : ContinuousAt cross 0)
    (hq : ContinuousAt q 0) (hq₀ : 0 < q 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p ^ 2 * a p +
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p *
            sixNodeSignedEndpointUpperRawOppositeNormal
                lam base gamma beta pivot p * cross p +
          p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * q p)
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p := by
  have hz :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hs :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  exact eventually_fixedMultiplier_forward_of_intrinsicEndpointSquareJet
    (y := fun p ↦ p.2) hz hnorm₀.2.2.1 hs hnorm₀.2.2.2
      hL hL₀ ha hcross hq hq₀ hm hjet

/-! ## Direct consumers of the promoted endpoint colon form -/

/-- The lower fixed expansion needs only the continuous endpoint-colon
output itself. This is the exact conclusion shape produced after the colon-ideal identity;
the sole sign input retained here is the value `0 < q 0`. -/
theorem
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_positiveEndpointColon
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
    {R q :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hR : ContinuousAt R 0) (hR₀ : R 0 = 1)
    (hq : ContinuousAt q 0) (hq₀ : 0 < q 0)
    (hcolon : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * q p)
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p := by
  let zeroCoeff :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ :=
    fun _ ↦ 0
  exact
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_intrinsicEndpointSquareJet
      (a := zeroCoeff) (cross := zeroCoeff)
        hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta hR hR₀ continuousAt_const continuousAt_const
        hq hq₀ (by
          filter_upwards [hcolon] with p hp
          simpa only [zeroCoeff, mul_zero, add_zero] using hp) hm

/-- Reflected direct consumer of the positive endpoint-colon output. -/
theorem
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_positiveEndpointColon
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
    {R q :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hR : ContinuousAt R 0) (hR₀ : R 0 = 1)
    (hq : ContinuousAt q 0) (hq₀ : 0 < q 0)
    (hcolon : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * q p)
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p := by
  let zeroCoeff :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ :=
    fun _ ↦ 0
  exact
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_intrinsicEndpointSquareJet
      (a := zeroCoeff) (cross := zeroCoeff)
        hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta hR hR₀ continuousAt_const continuousAt_const
        hq hq₀ (by
          filter_upwards [hcolon] with p hp
          simpa only [zeroCoeff, mul_zero, add_zero] using hp) hm

end

end ProofProject
