module

public import RestartedCG.QuarticExampleAffineJetsStatement
public import RestartedCG.QuarticExampleRawChartRegularityStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

/-- The return in weight coordinates leaves the parameter fixed. -/
noncomputable def prescribedConjugatedReturn (d : RestartFourAlgebraicData) :
    (ℝ × (Fin 7 → ℝ)) → ℝ × (Fin 7 → ℝ) :=
  prescribedJointChart d ∘ prescribedJointRawReturn ∘ prescribedJointChartInv d

/-- The joint Fréchet derivative estimates in (S.4.4) on the full raw chart (S.4.3), including the
closed parameter endpoints. -/
def PrescribedConjugatedReturnDerivativeBounds : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    let ζ : Fin 4 → ℝ := ![z 1, z 2, z 3, z 4]
    let E : Fin 2 → ℝ := ![z 5, z 6]
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖ζ‖ + |E 0| + |E 1| ≤ supplementDyadic (-1000000) →
    ContDiffAt ℝ 5 (prescribedConjugatedReturn d) (q, z) ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedConjugatedReturn d) (q, z)‖ <
      supplementDyadic 1000000

def PrescribedConjugatedReturnSharpJet : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    let ζ : Fin 4 → ℝ := ![z 1, z 2, z 3, z 4]
    let E : Fin 2 → ℝ := ![z 5, z 6]
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖ζ‖ + |E 0| + |E 1| ≤ supplementDyadic (-1000000) →
    ContDiffAt ℝ 5 (prescribedConjugatedReturn d) (q, z) ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedConjugatedReturn d) (q, z)‖ <
      supplementDyadic 900000

end ForsytheCG