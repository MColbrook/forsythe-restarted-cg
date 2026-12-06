module

public import RestartedCG.QuarticExampleRawAffineChartStatement
public import RestartedCG.QuarticExampleRawDisplacementStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject Polynomial

noncomputable def prescribedCoreWeightSlope (d : RestartFourAlgebraicData) (i : Fin 6)
    (q : ℝ) : ℝ :=
  let ξ := restartFourCoreRoot d q i
  Neg.neg ((restartFourQ q).eval ξ) / (restartFourDelta d q).derivative.eval ξ

/-- Joint fifth-order estimates for the barycentric fixed-sheet weights and their recovery-root
slopes used in (S.4.12). -/
def PrescribedBarycentricDerivativeBounds : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ q ∈ restartFourQInterval, ∀ a : ℝ, |a| ≤ 64 → ∀ i : Fin 6,
    let W := fun z : ℝ × ℝ ↦ restartFourWeightP d z.1 z.2 i
    let S := fun z : ℝ × ℝ ↦ prescribedCoreWeightSlope d i z.1
    ContDiffAt ℝ 5 W (q, a) ∧ ContDiffAt ℝ 5 S (q, a) ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k W (q, a)‖ + ‖iteratedFDeriv ℝ k S (q, a)‖ <
      supplementDyadic 5001

end ForsytheCG