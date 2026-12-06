module

public import RestartedCG.QuarticExampleLeadingFieldJetStatement

@[expose] public section


open ProofProject
open scoped ContDiff

namespace ForsytheCG

noncomputable def prescribedStateEquiv :
    (Fin 7 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  (WithLp.linearEquiv 2 ℝ (Fin 7 → ℝ)).symm.toContinuousLinearEquiv

noncomputable def prescribedEuclideanWeightField (d : RestartFourAlgebraicData)
    (x : ℝ × EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  prescribedStateEquiv (prescribedLeadingWeightField d (x.1,prescribedStateEquiv.symm x.2))

/-- The unchanged field in its Euclidean norm, with the joint bound in (S.4.8). -/
def PrescribedEuclideanField : Prop :=
  ‖prescribedStateEquiv.toContinuousLinearMap‖ ≤ 3 ∧
  ‖prescribedStateEquiv.symm.toContinuousLinearMap‖ ≤ 1 ∧
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : EuclideanSpace ℝ (Fin 7),
      |z.ofLp 0 - α q| ≤ supplementDyadic (-24) →
      ‖z.ofLp‖ ≤ supplementDyadic 500002 →
      ContDiffAt ℝ 3 (prescribedEuclideanWeightField d) (q,z) ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (prescribedEuclideanWeightField d) (q,z)‖ <
        supplementDyadic 3000000

end ForsytheCG
