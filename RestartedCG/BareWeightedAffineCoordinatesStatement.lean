module

public import RestartedCG.BareWeightedRestartReturnStatement
public import ProofProject.TwoRestartFactorCoordinateJacobian

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The affine input coordinates used by the weighted restart estimate. -/
def BareWeightedAffineCoordinates : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (q₀ : ℝ) (z₀ : GenericWeightedState s)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]),
    let base : GenericWeightedPoint s := ((q₀,z₀),0)
    let iU : Fin s := ⟨0,by omega⟩
    let iC : Fin s := ⟨1,by omega⟩
    let q (x : GenericWeightedPoint s) := x.1.1
    let a (x : GenericWeightedPoint s) := x.1.2.1
    let U (x : GenericWeightedPoint s) := x.2*x.1.2.2.1 iU
    let cRaw (x : GenericWeightedPoint s) := c (q x) + x.2*x.1.2.2.1 iC
    let hB (x : GenericWeightedPoint s) (j : Fin (s-2)) :=
      x.1.2.2.1 ⟨j.val+2,by omega⟩
    let HRaw (x : GenericWeightedPoint s) := H (q x) + C x.2*twoRestartLowerVariationPolynomial (hB x)
    let bstar (q : ℝ) := (bareCoreFactorState s 0 0 (c q) (H q)).2
    AnalyticAt ℝ c q₀ → SpectralPolynomialCoeffAnalyticAt H q₀ →
    (∀ᶠ q in 𝓝 q₀, IsMonicOfDegree (H q) (s-2)) →
    AnalyticAt ℝ cRaw base ∧ SpectralPolynomialCoeffAnalyticAt HRaw base ∧
      AnalyticAt ℝ bstar q₀ ∧
      ∀ᶠ x in 𝓝 base, IsMonicOfDegree (HRaw x) (s-2) ∧
        (bareCoreFactorState s (a x) (U x) (cRaw x) (HRaw x)).2 = bstar (q x) + x.2 • x.1.2.2.1

end RestartedCG
