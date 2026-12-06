module

public import RestartedCG.GenericExternalKernelFormulaStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

/-- The continued rational function A_g of the external insertion.
Division by X-g removes the root in the numerator before evaluation. -/
noncomputable def externalFactorSlope (P Q : ℝ[X]) (g t : ℝ) : ℝ :=
  let J := (C (P.eval g) * Q - C (Q.eval g) * P) /ₘ (X - C g)
  (-4) * P.eval g * J.eval t / (P.eval t * Q.eval t)

/-- Variation of the product S_g=Q p_g+P q_g, including its value at the insertion node g. The
coordinate derivatives use the divided difference based at a away from a. -/
def GenericExternalFactorProduct : Prop :=
  ∀ (Δ P Q : ℝ[X]) (a g c : ℝ),
    let KP := externalCoreKernel Δ P a g c
    let KQ := externalCoreKernel Δ Q a g c
    let S := Q * (C (-4 * P.eval g) * KP) + P * (C (4 * P.eval g) * KQ)
    let Cg := 4 * P.eval g * (P.eval g - Q.eval g)
    let A := externalFactorSlope P Q g
    let fP (x : ℝ) := Δ.eval x / P.eval x
    let fQ (x : ℝ) := Δ.eval x / Q.eval x
    let dP := (fP g - fP a) / (g - a)
    let dQ := (fQ g - fQ a) / (g - a)
    g ≠ a → P.eval a ≠ 0 → Q.eval a ≠ 0 → P.eval g ≠ 0 → Q.eval g ≠ 0 → c ≠ 0 →
    (∀ t, (t-a) * (t-g) * KP.eval t =
      P.eval g / c * (Δ.eval t - P.eval t * (fP a + (t-a)*dP + (t-a)*(t-g)))) →
    (∀ t, (t-a) * (t-g) * KQ.eval t =
      Q.eval g / c * (Δ.eval t - Q.eval t * (fQ a + (t-a)*dQ + (t-a)*(t-g)))) →
    ∀ t, t ≠ a → P.eval t ≠ 0 → Q.eval t ≠ 0 →
      S.eval t = (P.eval t * Q.eval t / c) *
        (Cg + (Δ.eval t * A t - Δ.eval a * A a) / (t-a))

end RestartedCG
