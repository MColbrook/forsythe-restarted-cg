module

public import ProofProject.RestartFourAlgebraicDataBase
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The first affine chart slope in (S.4.2), independently of the recovery root, on the entire
certified parameter interval. -/
def PrescribedRawChartSlope : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar ω : ℝ),
    let d := restartFourDataOf α c v qStar ω
    ∀ q ∈ restartFourQInterval, ∃ s : ℝ, 1 / 16 < s ∧
      ∀ a : ℝ, HasDerivAt (fun a ↦ restartFourWeightP d q a 0) s a

end ForsytheCG