module

public import RestartedCG.PrescribedMassDifferentialStatement
public import RestartedCG.QuarticExampleConcreteWeightDifferential
public import RestartedCG.QuarticExampleAugmentedDataFromWeightedBranchStatement
public import RestartedCG.PrescribedActualScalarJacobianStatement
public import ProofProject.RestartFourCertificateAssembly

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The real weighted-chart similarities give the actual normalized
complex eigendata and their Euclidean bounds. -/
def PrescribedWeightedBranchSpectralData : Prop :=
  ∀ hb : RestartFourCriticalAlphaBounds,
    let d := restartFourBranchSelectedData hb
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d,
    let E := Fin 7 → ℝ
    let C := PrescribedComplexState
    let L := prescribedRealWeightDifferential d
    let M := fun q ↦ prescribedAdditiveWeightDifferential (L q) (d.amplitude q)
    let p : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let Jm := fun q ↦ fderiv ℝ (fun x ↦ prescribedLeadingWeightField d (q,x)) (prescribedWeightedCenter d q)
    let J := prescribedEuclideanComplexification (Jm d.qStar)
    let Q := prescribedEuclideanComplexification
    let e := prescribedStateEquiv
    ∀ J₁ : E →L[ℝ] E,
      HasDerivAt Jm J₁ d.qStar →
      ‖Jm d.qStar‖ ≤ supplementDyadic 3000000 →
      AnalyticAt ℝ L d.qStar →
      Function.Injective (L d.qStar) →
      (∀ x : EuclideanSpace ℝ (Fin 7),
        ‖e (M d.qStar (e.symm x))‖ ≤ (2:ℝ)^5000*‖x‖) →
      (∀ᶠ q in 𝓝 d.qStar, Jm q*L q = L q*fderiv ℝ
        (fun z ↦ prescribedScalarLeadingField hd (q,z)) (restartFourLeadingEquilibrium d q) ∧
        p.comp (L q) = p) →
      ∃ c : PrescribedAugmentedFourierData C,
        PrescribedAugmentedDataMatches d J (Q J₁) c ∧
        PrescribedAugmentedFourierBasis c ∧ ‖c.v‖ ≤ supplementDyadic 30000

end ForsytheCG
