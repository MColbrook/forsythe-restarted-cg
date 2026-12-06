module

public import RestartedCG.QuarticExampleWeightedEigenbranchStatement
public import RestartedCG.QuarticExampleWeightedSpectralProjectorsStatement
public import RestartedCG.QuarticExampleAugmentedFourierStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

def PrescribedAugmentedDataFromWeightedBranchInput
    (conclusion : RestartFourAlgebraicData →
      (PrescribedComplexState →L[ℂ] PrescribedComplexState) →
      (PrescribedComplexState →L[ℂ] PrescribedComplexState) → Prop) : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
  ∀ (T : PrescribedComplexState ≃L[ℂ] PrescribedComplexState)
    (L Jr : ℝ → PrescribedComplexState →L[ℝ] PrescribedComplexState)
    (J J' : PrescribedComplexState →L[ℂ] PrescribedComplexState),
    let D := fun μ ↦ prescribedLogMassScale (d.amplitude (d.qStar + μ))
    DifferentiableAt ℝ L 0 →
    (∀ x, (L 0 x).ofLp 0 = x.ofLp 0) →
    (∀ x, T x = L 0 (D 0 x)) →
    (∀ᶠ μ in 𝓝 (0 : ℝ), ∀ c : ℂ, ∀ x, L μ (c • x) = c • L μ x) →
    (∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x, Jr μ (L μ (D μ x)) =
      L μ (D μ (prescribedScalarJacobian d (d.qStar + μ) x))) →
    Jr 0 = J.restrictScalars ℝ → HasDerivAt Jr (J'.restrictScalars ℝ) 0 →
    (∀ x i, star ((J x).ofLp i) =
      (J (WithLp.toLp 2 (fun j : Fin 7 ↦ star (x.ofLp j)))).ofLp i) →
    ‖J‖ ≤ supplementDyadic 3000010 → conclusion d J J'

def PrescribedAugmentedDataMatches
    (d : RestartFourAlgebraicData) (J J' : PrescribedComplexState →L[ℂ] PrescribedComplexState)
    (c : PrescribedAugmentedFourierData PrescribedComplexState) : Prop :=
  c.d = d ∧ c.J = J ∧ c.Jprime = J' ∧
  c.P = prescribedPolynomialProjector d.omegaStar J ∧
  (∀ x, c.a x = x.ofLp 0) ∧ ∀ x i, (c.conjugate x).ofLp i = star (x.ofLp i)

/-- Construct the augmented Fourier data from an exact differentiable
weighted Jacobian family, its mass-scaled scalar similarity, and
coordinatewise complex conjugation. -/
def PrescribedAugmentedDataFromWeightedBranch : Prop :=
  PrescribedAugmentedDataFromWeightedBranchInput fun d J J' ↦
    ∃ c, PrescribedAugmentedDataMatches d J J' c

/-- The same spectral data, with the full basis and dual basis for all
the rank-one projectors, in the same order as the Fourier spectrum. -/
def PrescribedAugmentedFourierBasis
    (c : PrescribedAugmentedFourierData PrescribedComplexState) : Prop :=
  ∃ (b : Module.Basis (Fin 7) ℂ PrescribedComplexState)
    (ell : Fin 7 → PrescribedComplexState →L[ℂ] ℂ),
    c.v = b 2 ∧ c.ell = ell 2 ∧
    (∀ i j, ell i (b j) = if i = j then 1 else 0) ∧
    (∀ i x, c.P i x = ell i x • b i) ∧
    (∀ i, c.J (b i) = fourierSpectrumValue c.d.omegaStar i • b i) ∧
    (∀ i x, ell i (c.J x) = fourierSpectrumValue c.d.omegaStar i * ell i x) ∧
    (∀ i, c.J.comp (c.P i) = fourierSpectrumValue c.d.omegaStar i • c.P i) ∧
    ∀ i, (c.P i).comp c.J = fourierSpectrumValue c.d.omegaStar i • c.P i

def PrescribedAugmentedDataFromWeightedBranchWithBasis : Prop :=
  PrescribedAugmentedDataFromWeightedBranchInput fun d J J' ↦
    ∃ c, PrescribedAugmentedDataMatches d J J' c ∧ PrescribedAugmentedFourierBasis c

end ForsytheCG
