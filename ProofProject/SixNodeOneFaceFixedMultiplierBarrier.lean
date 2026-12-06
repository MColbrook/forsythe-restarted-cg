module

public import ProofProject.SixNodeSignedSourceReturnedNormalFixedExpansion

@[expose] public section


/-!
# Fixed-multiplier barriers at one completion face

At a one-loss cluster the pure transverse square in the returned normal is
multiplied by the missing endpoint weight. That weight is nonnegative on the
probability simplex, but not on an open ambient neighbourhood of the boundary
point. This module gives the precise restricted-cone version of the
intrinsic-square barrier. It is the scalar estimate needed after the
one-face ideal promotion; no chart or six-node algebra is used here.
-/

namespace ProofProject

noncomputable section

open Filter

/-- A one-face intrinsic-square jet gives a fixed-multiplier barrier on the
probability-side cone.

The endpoint variable `d` need not be nonnegative on an ambient
neighbourhood.  Nonnegativity is requested only at the point where the
barrier is applied, exactly as it is available for an actual weight. -/
theorem eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {F z s d L a cross q : E → ℝ} {m : ℝ}
    (hz : ContinuousAt z x₀) (hz₀ : z x₀ = 0)
    (hs : ContinuousAt s x₀) (hs₀ : s x₀ = 0)
    (hL : ContinuousAt L x₀) (hL₀ : L x₀ = 1)
    (ha : ContinuousAt a x₀)
    (hcross : ContinuousAt cross x₀)
    (hq : ContinuousAt q x₀) (hq₀ : 0 < q x₀)
    (hm : m < 1)
    (hjet : ∀ᶠ p in nhds x₀,
      F p = z p * L p + z p ^ 2 * a p +
        z p * s p * cross p + d p * s p ^ 2 * q p) :
    ∀ᶠ p in nhds x₀,
      0 ≤ d p → 0 ≤ z p → m * z p ≤ F p := by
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
    have h := hzaT.eventually
      (eventually_gt_nhds (show -epsilon < (0 : ℝ) by
        exact neg_lt_zero.mpr hepsilon))
    simpa only [Pi.mul_apply] using h
  have hsc : ContinuousAt (s * cross) x₀ := hs.mul hcross
  have hsc₀ : (s * cross) x₀ = 0 := by
    simp [hs₀]
  have hscLower : ∀ᶠ p in nhds x₀, -epsilon < s p * cross p := by
    have hscT : Tendsto (s * cross) (nhds x₀) (nhds 0) := by
      simpa only [hsc₀] using hsc.tendsto
    have h := hscT.eventually
      (eventually_gt_nhds (show -epsilon < (0 : ℝ) by
        exact neg_lt_zero.mpr hepsilon))
    simpa only [Pi.mul_apply] using h
  have hqPos : ∀ᶠ p in nhds x₀, 0 < q p :=
    hq (eventually_gt_nhds hq₀)
  filter_upwards [hjet, hLlower, hzaLower, hscLower, hqPos] with
      p hp hLp hzap hscp hqp
  intro hdp hzp
  have hcoefficient : m ≤ L p + z p * a p + s p * cross p := by
    dsimp only [epsilon] at hLp hzap hscp
    linarith
  have hprimary : m * z p ≤
      z p * (L p + z p * a p + s p * cross p) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hcoefficient hzp
  have htransverse : 0 ≤ d p * s p ^ 2 * q p :=
    mul_nonneg (mul_nonneg hdp (sq_nonneg _)) hqp.le
  rw [hp]
  calc
    m * z p ≤ z p * (L p + z p * a p + s p * cross p) := hprimary
    _ ≤ z p * L p + z p ^ 2 * a p +
          z p * s p * cross p + d p * s p ^ 2 * q p := by
      nlinarith

end

end ProofProject
