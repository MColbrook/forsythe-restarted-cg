module

public import RestartedCG.PrescribedStateComplexificationStatement
public import RestartedCG.QuarticExampleProjectorStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The spectral projectors of the actual maximum-norm matrix, transferred
from its Euclidean eigenspace decomposition. -/
def PrescribedMaxProjectors : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
  ∀ (J : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ))
    (Jc : PeriodicComplexVector 7 →L[ℂ] PeriodicComplexVector 7)
    (b : Module.Basis (Fin 7) ℂ (PeriodicComplexVector 7))
    (ell : Fin 7 → PeriodicComplexVector 7 →L[ℂ] ℂ),
    let Z := Fin 7 → ℂ
    let Jm := complexifyMaxMatrix 7 J
    let P := prescribedPolynomialProjector d.omegaStar Jc
    let Q := prescribedPolynomialProjector d.omegaStar Jm
    Jc = prescribedEuclideanComplexification J → ‖J‖ ≤ supplementDyadic 3000000 →
    (∀ i j, ell i (b j) = if i = j then 1 else 0) →
    (∀ i x, P i x = ell i x • b i) → (∑ i, P i) = 1 →
    (∀ i, Jc*P i = fourierSpectrumValue d.omegaStar i • P i ∧
      P i*Jc = fourierSpectrumValue d.omegaStar i • P i) →
    (∑ i, Q i) = 1 ∧
    (∀ i, Jm*Q i = fourierSpectrumValue d.omegaStar i • Q i ∧
      Q i*Jm = fourierSpectrumValue d.omegaStar i • Q i) ∧
    (∀ i j, Q i*Q j = if i = j then Q i else 0) ∧
    (∀ i, Module.finrank ℂ (Q i).toLinearMap.range = 1) ∧
    (∀ i, ‖Q i‖ ≤ supplementDyadic 18100000)

end ForsytheCG
