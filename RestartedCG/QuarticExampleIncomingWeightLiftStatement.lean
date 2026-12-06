module

public import RestartedCG.QuarticExampleLiftCoefficientBounds
public import ProofProject.RestartFourPhaseFullDifferential
public import ProofProject.RestartFourCurrentIntrinsicWeightChart

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

/-- The differential of the incoming polynomial in the inverse phase chart gives the lift (S.5.5).
The recovery root is fixed and the scalar components are ordered `(u,B_C,B_0,B_1)`. -/
def PrescribedIncomingWeightLift : Prop :=
  ∀ (d : RestartFourAlgebraicData) (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q a : ℝ), q ∈ restartFourQInterval → a ∈ restartFourAlphaInterval →
    let c₀ := restartFourPhaseCoefficientBase a
    let ψ := restartFourPhaseCoordinateMap d q
    let inv := restartFourCurrentPhaseCoordinateInverse hd q
    let y₀ := ψ c₀
    restartFourFminus q = restartFourH d q * restartFourDelta d q →
    Function.Injective (restartFourCoreRoot d q) →
    (finiteMomentGram 4 (restartFourCoreRoot d q) (restartFourWeightQ d q a)).det ≠ 0 →
    (q,c₀) ∈ (restartFourPhaseCoordinateJointHomeomorph hd).source →
    DifferentiableAt ℝ inv y₀ →
    ∀ n : Fin 4 → ℝ,
      let v := fderiv ℝ inv y₀ (0,n)
      restartFourLowerVariationPolynomial v.2 =
        prescribedIncomingLift d q a (n 0) (n 2) (n 3) (n 1)

end ForsytheCG
