module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


namespace RestartedCG

/-- At a negative-neutral node the squared multiplier is one. Its derivative and logarithmic
derivative agree and have the coefficients of the normal and factor directions. -/
def GenericNegativeNeutralMultiplierJet : Prop :=
  ∀ (F ν C : ℝ → ℝ) (c Cdot Δh Hdot u ddh : ℝ),
    let L := (-2/c) * ddh * u + (-2/c) * (Δh * Hdot + 2*Cdot)
    let M (t : ℝ) := (F t)^2 / (ν t * C t)
    0 < c → F 0 = -c → ν 0 = c → C 0 = c →
    HasDerivAt F (Cdot + Δh * Hdot + u * ddh) 0 →
    HasDerivAt ν Cdot 0 → HasDerivAt C Cdot 0 →
    M 0 = 1 ∧ HasDerivAt M L 0 ∧ HasDerivAt (fun t ↦ Real.log (M t)) L 0

end RestartedCG
