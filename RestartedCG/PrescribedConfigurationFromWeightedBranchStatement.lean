module

public import RestartedCG.PrescribedConfigurationProfileSelectionStatement
public import RestartedCG.QuarticExampleWeightedCenter
public import RestartedCG.PrescribedStateComplexificationStatement
public import RestartedCG.QuarticExampleProjectorStatement
public import ProofProject.RestartFourCertificateAssembly

@[expose] public section


open ProofProject Set Filter
open scoped Topology

namespace ForsytheCG

/-- The exact branch and spectral identities provide the two
contractions and the signed example with its specified scales. -/
def PrescribedConfigurationFromWeightedBranch : Prop :=
  ∀ hb : RestartFourCriticalAlphaBounds,
    let d := restartFourBranchSelectedData hb
    IsRestartFourAlgebraicHopfCertificate d →
    let E := Fin 7 → ℝ
    let C := PeriodicComplexVector 7
    let z := prescribedWeightedCenter d
    let V := prescribedScaledNormalCenter d
    let Jm := fun p ↦ fderiv ℝ (fun x ↦ prescribedLeadingWeightField d (p,x)) (z p)
    let Jc := prescribedEuclideanComplexification (Jm d.qStar)
    ∀ (J₁ : E →L[ℝ] E) (a : PrescribedAugmentedFourierData C)
      (basis : Module.Basis (Fin 7) ℂ C) (ell : Fin 7 → C →L[ℂ] ℂ)
      (R : ℝ → ℝ → E → E),
      AnalyticOnNhd ℝ z (interior restartFourQInterval) →
      (∀ q ∈ interior restartFourQInterval, prescribedLeadingWeightField d (q,z q) = 0) →
      HasDerivAt Jm J₁ d.qStar →
      a.d = d → a.J = Jc → a.Jprime = prescribedEuclideanComplexification J₁ →
      a.P = prescribedPolynomialProjector d.omegaStar Jc →
      (∀ x, a.a x = x.ofLp 0) →
      (∀ x i, (a.conjugate x).ofLp i = star (x.ofLp i)) →
      (∀ i j, ell i (basis j) = if i=j then 1 else 0) →
      (∀ i x, a.P i x = ell i x • basis i) →
      ‖a.v‖ ≤ supplementDyadic 30000 →
      (∀ q ∈ restartFourQInterval, ∀ t x, 0 < t → t ≤ supplementDyadic (-2000000) →
        |x 0-d.alpha q| ≤ supplementDyadic (-24) →
        ‖(![x 1,x 2,x 3,x 4] : Fin 4 → ℝ)-V q‖ ≤ 1 →
        (∀ i : Fin 2, |x (prescribedChartExterior i)-d.amplitude q i| ≤ supplementDyadic (-20)) →
        ‖x‖ ≤ supplementDyadic 500002 →
        prescribedWeightRescaledReturn d t q x =
          x+t • prescribedLeadingWeightField d (q,x)+t^2 • R q t x ∧
        ‖R q t x‖ ≤ supplementDyadic 3000000 ∧
        ∃ L : E →L[ℝ] E, HasFDerivAt (R q t) L x ∧ ‖L‖ ≤ supplementDyadic 3000000) →
      CertifiedCanonicalExactRestartFourConfiguration d

end ForsytheCG
