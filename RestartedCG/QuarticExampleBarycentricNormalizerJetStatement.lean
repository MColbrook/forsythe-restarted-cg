module

public import RestartedCG.QuarticExampleWeightNormalLiftStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

noncomputable def prescribedIncomingWeightNormalizer (d : RestartFourAlgebraicData)
    (q a : ℝ) (A : Fin 6 → ℝ) : ℝ :=
  let ξ := restartFourCoreRoot d q
  let Δ := (restartFourDelta d q).derivative
  (∑ i, (ξ i - a) / (A i * Δ.eval (ξ i)))⁻¹

/-- Differentiation of the barycentric normalization at phase P. The mean identity comes from the
checked incoming phase differential. -/
def PrescribedBarycentricNormalizerJet : Prop :=
  ∀ (d : RestartFourAlgebraicData) (q a : ℝ) (A : ℝ → Fin 6 → ℝ) (p : ℝ[X]) (c : ℝ),
    let ξ := restartFourCoreRoot d q
    let Δ := (restartFourDelta d q).derivative
    let w := restartFourWeightP d q a
    (∀ i, restartFourP.eval (ξ i) * (restartFourQ q).eval (ξ i) = restartFourC) →
    (∀ i, Δ.eval (ξ i) ≠ 0) →
    (∑ i, w i) = 1 →
    (∑ i, w i * (p.eval (ξ i) / restartFourP.eval (ξ i))) = c / restartFourC →
    (∀ i, A 0 i = restartFourP.eval (ξ i)) →
    (∀ i, HasDerivAt (fun t ↦ A t i) (p.eval (ξ i)) 0) →
    (prescribedIncomingWeightNormalizer d q a (A 0) = restartFourC) ∧
    HasDerivAt (fun t ↦ prescribedIncomingWeightNormalizer d q a (A t)) c 0

end ForsytheCG
