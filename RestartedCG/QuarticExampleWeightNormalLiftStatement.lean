module

public import RestartedCG.QuarticExampleLiteralCoreJetStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject Polynomial

/-- The exact barycentric differential (S.4.2a) in the zero-exterior face.
The polynomial p is the incoming monic polynomial variation, and c is
the variation of the next squared norm. -/
noncomputable def prescribedCoreWeightVariation (d : RestartFourAlgebraicData)
    (q a : ℝ) (p : Polynomial ℝ) (c : ℝ) (i : Fin 6) : ℝ :=
  let ξ := restartFourCoreRoot d q i
  restartFourWeightP d q a i * (c / restartFourC - p.eval ξ / restartFourP.eval ξ)

/-- The four normal rows of the weight-coordinate lift K_wt in (S.5.7). -/
noncomputable def prescribedWeightNormalLift (d : RestartFourAlgebraicData)
    (q a : ℝ) (p : Polynomial ℝ) (c : ℝ) (i : Fin 4) : ℝ :=
  let j := i.succ.castAdd 1
  let δ := prescribedCoreWeightVariation d q a p c
  δ j - (prescribedCoreWeightSlope d j q / prescribedChartSlopeValue d q) * δ 0

/-- Differentiating (S.5.3) at fixed recovery root and then applying the affine coordinate map
gives (S.4.2a) and (S.5.7). The derivative c of the squared norm h is the variation used in
the lift. -/
def PrescribedWeightNormalLiftDerivative : Prop :=
  ∀ (d : RestartFourAlgebraicData) (q a : ℝ) (p : Polynomial ℝ) (c : ℝ)
    (A : ℝ → Fin 6 → ℝ) (h : ℝ → ℝ) (w : ℝ → Fin 8 → ℝ),
    let ξ := restartFourCoreRoot d q
    let Δ := (restartFourDelta d q).derivative
    let decoder := prescribedRawChart d q
    restartFourC ≠ 0 → prescribedChartSlopeValue d q ≠ 0 →
    (∀ j, restartFourP.eval (ξ j) ≠ 0) → (∀ j, Δ.eval (ξ j) ≠ 0) →
    (∀ j, restartFourP.eval (ξ j) * (restartFourQ q).eval (ξ j) = restartFourC) →
    (∀ j, A 0 j = restartFourP.eval (ξ j)) →
    (∀ j, HasDerivAt (fun t ↦ A t j) (p.eval (ξ j)) 0) →
    h 0 = restartFourC → HasDerivAt h c 0 →
    (∀ j, (fun t ↦ w t (rawCoreIndex j)) =ᶠ[nhds 0]
      fun t ↦ h t * (ξ j - a) / (A t j * Δ.eval (ξ j))) →
    decoder (w 0) 0 = a →
    (∀ j, HasDerivAt (fun t ↦ w t (rawCoreIndex j))
      (prescribedCoreWeightVariation d q a p c j) 0) ∧
    ∀ i, HasDerivAt (fun t ↦ decoder (w t) (prescribedCoreNormalChartIndex i))
      (prescribedWeightNormalLift d q a p c i) 0

end ForsytheCG
