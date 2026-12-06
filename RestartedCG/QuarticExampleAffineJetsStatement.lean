module

public import RestartedCG.QuarticExampleBarycentricJetStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

noncomputable def prescribedJointChartInv (d : RestartFourAlgebraicData)
    (x : ℝ × (Fin 7 → ℝ)) : ℝ × (Fin 8 → ℝ) :=
  (x.1, prescribedRawChartInv d x.1 x.2)

noncomputable def prescribedJointChart (d : RestartFourAlgebraicData)
    (x : ℝ × (Fin 8 → ℝ)) : ℝ × (Fin 7 → ℝ) :=
  (x.1, prescribedRawChart d x.1 x.2)

/-- Joint derivative bound for the exact affine reconstruction in (S.4.2). -/
def PrescribedAffineReconstructionJet : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ, ‖z‖ ≤ 64 →
    ContDiffAt ℝ 5 (prescribedJointChartInv d) (q, z) ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedJointChartInv d) (q, z)‖ ≤
      supplementDyadic 5012

/-- Joint derivative bound for the normalized coordinate map in (S.4.2), on the domain of the
output weights. -/
def PrescribedAffineCoordinateJet : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ, ‖w‖ ≤ 2 →
    ContDiffAt ℝ 5 (prescribedJointChart d) (q, w) ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedJointChart d) (q, w)‖ ≤
      supplementDyadic (5013 + 10512 * (k : ℤ))

end ForsytheCG