module

public import RestartedCG.CertifiedCanonicalProfiledRestartFourConfigurationStatement
public import RestartedCG.PrescribedExactPeriodicProfilesStatement
public import RestartedCG.PrescribedStateComplexificationStatement
public import RestartedCG.QuarticExampleProjectorStatement
public import RestartedCG.QuarticExampleWeightedCenter

@[expose] public section


open ProofProject

namespace ForsytheCG

/-- The selected periodic profiles come from the actual weighted Jacobian,
its derivative and the first-coordinate-normalized positive-frequency
eigenvector. -/
def PrescribedConfigurationProfileSelection (d : RestartFourAlgebraicData)
    (C : PrescribedComplexVectorCoordinates 7) (a : PeriodicComplexVector 7 →L[ℝ] ℂ)
    (profiles : PrescribedHopfProfiles (realPeriodicFirstMode C.conj a).ker
      (EuclideanSpace ℝ (Fin 7))) : Prop :=
  let E := Fin 7 → ℝ
  let J := fun q ↦ fderiv ℝ (fun x ↦ prescribedLeadingWeightField d (q,x)) (prescribedWeightedCenter d q)
  let Jc := prescribedEuclideanComplexification (J d.qStar)
  ∃ (F : PrescribedVectorFourier 7) (c : PrescribedAugmentedFourierData (PeriodicComplexVector 7))
    (J₁ : E →L[ℝ] E),
    c.d = d ∧ (∀ v, c.conjugate v = C.conj v) ∧ (∀ v, c.a v = a v) ∧
    c.J = Jc ∧ HasDerivAt J J₁ d.qStar ∧ c.Jprime = prescribedEuclideanComplexification J₁ ∧
    c.P = prescribedPolynomialProjector d.omegaStar Jc ∧
    Jc c.v = fourierSpectrumValue d.omegaStar 2 • c.v ∧ a c.v = 1 ∧
    PrescribedExactPeriodicProfiles 7 C F c a profiles

/-- The prescribed signed configuration with its exact Fourier profile,
actual Jacobian eigenvector and canonical Floquet operators. -/
def CertifiedCanonicalExactRestartFourConfiguration (d : RestartFourAlgebraicData) : Prop :=
  CertifiedCanonicalProfiledRestartFourConfiguration d (prescribedWeightedCenter d)
    (PrescribedConfigurationProfileSelection d)

/-- The profile witness extracted from the periodic construction carries
its original Jacobian, spectral and phase identifications. -/
def PrescribedConfigurationProfileSelectionFromJet : Prop :=
  ∀ (d : RestartFourAlgebraicData) (C : PrescribedComplexVectorCoordinates 7)
    (F : PrescribedVectorFourier 7) (c : PrescribedAugmentedFourierData (PeriodicComplexVector 7))
    (a : PeriodicComplexVector 7 →L[ℝ] ℂ)
    (profiles : PrescribedHopfProfiles (realPeriodicFirstMode C.conj a).ker
      (EuclideanSpace ℝ (Fin 7))) (J₁ : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)),
    let J := fun q ↦ fderiv ℝ (fun x ↦ prescribedLeadingWeightField d (q,x)) (prescribedWeightedCenter d q)
    let Jc := prescribedEuclideanComplexification (J d.qStar)
    c.d = d → (∀ v, c.conjugate v = C.conj v) → (∀ v, c.a v = a v) →
    c.J = Jc → HasDerivAt J J₁ d.qStar → c.Jprime = prescribedEuclideanComplexification J₁ →
    c.P = prescribedPolynomialProjector d.omegaStar Jc →
    PrescribedExactPeriodicProfiles 7 C F c a profiles →
    PrescribedConfigurationProfileSelection d C a profiles

end ForsytheCG
