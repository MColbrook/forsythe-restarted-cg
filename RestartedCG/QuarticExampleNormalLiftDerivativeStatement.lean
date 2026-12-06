module

public import RestartedCG.QuarticExamplePhaseCoefficientRayStatement
public import RestartedCG.QuarticExampleWeightedCenter

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

/-- The normal rows of the scalar-to-affine chart at scale zero are the explicit normal lift
(S.4.2a), in scalar coordinate order. -/
def PrescribedNormalLiftDerivative : Prop :=
  ∀ (d : RestartFourAlgebraicData) (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (z : Fin 7 → ℝ),
    let a := z 0
    let ξ := restartFourCoreRoot d q
    let Δ := restartFourDelta d q
    let c₀ := restartFourPhaseCoefficientBase a
    let ψ := restartFourPhaseCoordinateMap d q
    let inv := restartFourCurrentPhaseCoordinateInverse hd q
    let n := prescribedScalarNormalDirection z
    q ∈ restartFourQInterval → a ∈ restartFourAlphaInterval →
    restartFourFminus q = restartFourH d q * Δ →
    Function.Injective ξ →
    (∀ j, Δ.eval (ξ j) = 0 ∧ Δ.derivative.eval (ξ j) ≠ 0) →
    (∀ j, restartFourP.eval (ξ j) * (restartFourQ q).eval (ξ j) = restartFourC) →
    (finiteMomentGram 4 ξ (restartFourWeightQ d q a)).det ≠ 0 →
    (q,c₀) ∈ (restartFourPhaseCoordinateJointHomeomorph hd).source →
    DifferentiableAt ℝ inv (ψ c₀) → prescribedChartSlopeValue d q ≠ 0 →
    prescribedUnscaledAffineWeightChart hd ((q,z),0) 0 = a →
    ∀ i : Fin 4,
      HasDerivAt (fun t ↦ prescribedUnscaledAffineWeightChart hd ((q,z),t)
        (prescribedCoreNormalChartIndex i)) (prescribedKwt d q a n i) 0

end ForsytheCG
