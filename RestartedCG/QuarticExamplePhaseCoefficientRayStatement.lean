module

public import RestartedCG.QuarticExampleScalarToWeightChartWeightsStatement
public import ProofProject.RestartFourPhaseFullDifferential

@[expose] public section


namespace ForsytheCG

open ProofProject

noncomputable def prescribedScalarNormalDirection (z : Fin 7 → ℝ) : Fin 4 → ℝ :=
  ![z 1,z 2,z 3,z 4]

noncomputable def prescribedScalarCoefficientRay {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (x : ℝ × (Fin 7 → ℝ))
    (t : ℝ) : RestartFourPhaseCoefficientState :=
  let physical := (restartFourCurrentRescaledPhysicalPoint d (x,t)).2
  restartFourCurrentPhaseCoordinateInverse hd x.1
    (restartFourIntrinsicPhaseState (restartFourCurrentIntrinsicScalarToRawState d x.1 physical))

/-- Along the time ray the phase coefficients are obtained from the affine normal line by the
inverse chart. Their derivative at zero is its differential. -/
def PrescribedPhaseCoefficientRay : Prop :=
  ∀ (d : RestartFourAlgebraicData) (hd : IsRestartFourAlgebraicHopfCertificate d) (q : ℝ) (z : Fin 7 → ℝ),
    let a := z 0
    let c₀ := restartFourPhaseCoefficientBase a
    let ψ := restartFourPhaseCoordinateMap d q
    let y₀ := ψ c₀
    let n := prescribedScalarNormalDirection z
    let inv := restartFourCurrentPhaseCoordinateInverse hd q
    restartFourFminus q = restartFourH d q * restartFourDelta d q →
    Function.Injective (restartFourCoreRoot d q) →
    (finiteMomentGram 4 (restartFourCoreRoot d q) (restartFourWeightQ d q a)).det ≠ 0 →
    DifferentiableAt ℝ inv y₀ →
    prescribedScalarCoefficientRay hd (q,z) = (fun t ↦ inv (y₀ + t • (0,n))) ∧
    HasDerivAt (prescribedScalarCoefficientRay hd (q,z)) (fderiv ℝ inv y₀ (0,n)) 0

end ForsytheCG
