module

public import ProofProject.SmoothHadamardDivision

@[expose] public section


/-!
# Smooth collision promotion

This is the analytic analogue of the specialized polynomial colon lemma.
Once a first-jet decomposition has isolated the pure transverse-square
coefficient, even Hadamard division in the opposite signed amplitude
promotes that coefficient by the opposite squared amplitude.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Local smooth counterpart of `sixNode_collisionPromotion_primary`.

The functions `z` and `s` are the primary and transverse normal
coordinates.  The last real coordinate is the opposite signed endpoint
amplitude.  The supplied first-jet identity has the form

`F = z L + z² A₂ + z s B₂ + s² C₂`.

If `C₂` vanishes on, and is even across, the opposite-amplitude face, it is
exactly `y² q`.  Absorbing every term containing `z` into `R` gives

`F = z R + y² s² q`,

with both promoted coefficients continuous and with the principal value of
`R` unchanged at the normal origin. -/
theorem exists_continuousAt_smoothCollisionPromotion
    {p₀ : P}
    {F L A₂ B₂ C₂ z s : P × ℝ → ℝ}
    (hL : ContinuousAt L (p₀, 0))
    (hA₂ : ContinuousAt A₂ (p₀, 0))
    (hB₂ : ContinuousAt B₂ (p₀, 0))
    (hz : ContinuousAt z (p₀, 0))
    (hs : ContinuousAt s (p₀, 0))
    (hz₀ : z (p₀, 0) = 0)
    (hs₀ : s (p₀, 0) = 0)
    (hC₂smooth : ContDiffAt ℝ 2 C₂ (p₀, 0))
    (hC₂face : ∀ᶠ p in nhds p₀, C₂ (p, 0) = 0)
    (hC₂even :
      (fun p : P × ℝ ↦ C₂ (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] C₂)
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      F p = z p * L p + z p ^ 2 * A₂ p +
        z p * s p * B₂ p + s p ^ 2 * C₂ p) :
    ∃ R q : P × ℝ → ℝ,
      ContinuousAt R (p₀, 0) ∧
      ContinuousAt q (p₀, 0) ∧
      (∀ᶠ p in nhds (p₀, 0),
        F p = z p * R p + p.2 ^ 2 * s p ^ 2 * q p) ∧
      R (p₀, 0) = L (p₀, 0) := by
  obtain ⟨q, hq, hC₂factor⟩ :=
    exists_continuousAt_sq_factor_last_of_even_face
      hC₂smooth hC₂face hC₂even
  let R : P × ℝ → ℝ := fun p ↦
    L p + z p * A₂ p + s p * B₂ p
  have hR : ContinuousAt R (p₀, 0) := by
    dsimp [R]
    fun_prop
  have hR₀ : R (p₀, 0) = L (p₀, 0) := by
    simp [R, hz₀, hs₀]
  refine ⟨R, q, hR, hq, ?_, hR₀⟩
  filter_upwards [hjet, hC₂factor] with p hpJet hpC₂
  rw [hpJet]
  have hpC₂' : C₂ p = p.2 ^ 2 * q p := by
    simpa [smul_eq_mul] using hpC₂
  rw [hpC₂']
  dsimp [R]
  ring

end

end ProofProject
