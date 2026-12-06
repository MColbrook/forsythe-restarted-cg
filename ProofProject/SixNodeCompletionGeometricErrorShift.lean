module

public import ProofProject.SixNodeCompletionIncomingNormalErrors
public import ProofProject.SixNodeCompletionFactorSequenceShift

@[expose] public section


/-!
# Stability of geometric incoming-normal errors under tail shifts
-/

namespace ProofProject

noncomputable section

namespace SixNodePseudoOrbitFactorSequenceData

/-- A common geometric envelope for both incoming-normal errors remains a
common envelope, with the same constant, after discarding any finite
prefix. -/
theorem geometricIncomingNormalError_bounds_shift
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {C theta : ℝ} (hC : 0 ≤ C)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hlower : ∀ n,
      |data.lowerIncomingNormalError n| ≤ C * theta ^ n)
    (hupper : ∀ n,
      |data.upperIncomingNormalError n| ≤ C * theta ^ n)
    (N : ℕ) :
    (∀ n,
      |(data.shift N).lowerIncomingNormalError n| ≤ C * theta ^ n) ∧
    ∀ n,
      |(data.shift N).upperIncomingNormalError n| ≤ C * theta ^ n := by
  have hpow (n : ℕ) : theta ^ (N + n) ≤ theta ^ n := by
    rw [pow_add]
    have hprefix : theta ^ N ≤ 1 :=
      pow_le_one₀ htheta0 htheta1.le
    have hnonneg : 0 ≤ theta ^ n := pow_nonneg htheta0 n
    nlinarith
  constructor
  · intro n
    calc
      |(data.shift N).lowerIncomingNormalError n| =
          |data.lowerIncomingNormalError (N + n)| := by
        simp [lowerIncomingNormalError, Nat.add_assoc]
      _ ≤ C * theta ^ (N + n) := hlower (N + n)
      _ ≤ C * theta ^ n := mul_le_mul_of_nonneg_left (hpow n) hC
  · intro n
    calc
      |(data.shift N).upperIncomingNormalError n| =
          |data.upperIncomingNormalError (N + n)| := by
        simp [upperIncomingNormalError, Nat.add_assoc]
      _ ≤ C * theta ^ (N + n) := hupper (N + n)
      _ ≤ C * theta ^ n := mul_le_mul_of_nonneg_left (hpow n) hC

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
