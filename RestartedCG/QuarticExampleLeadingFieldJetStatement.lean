module

public import RestartedCG.QuarticExampleLiteralScalingStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

abbrev PrescribedWeightChartPoint := ℝ × (Fin 7 → ℝ)

noncomputable def prescribedChartCoordinate (i : Fin 7) : PrescribedWeightChartPoint →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 7 → ℝ))

noncomputable def prescribedChartMask (keepParameter : Bool) (keep : Fin 7 → Bool) :
    PrescribedWeightChartPoint →L[ℝ] PrescribedWeightChartPoint :=
  (if keepParameter then ContinuousLinearMap.fst ℝ ℝ (Fin 7 → ℝ) else 0).prod
    (ContinuousLinearMap.pi (fun i ↦ if keep i then prescribedChartCoordinate i else 0))

noncomputable def prescribedChartBase :=
  prescribedChartMask true (fun i ↦ decide (i = 0))

noncomputable def prescribedWeightOneDirections :=
  prescribedChartMask false (fun i ↦ decide (1 ≤ i.val ∧ i.val ≤ 4))

noncomputable def prescribedWeightTwoDirections :=
  prescribedChartMask false (fun i ↦ decide (5 ≤ i.val))

noncomputable def prescribedExteriorUnit (g : Fin 2) : PrescribedWeightChartPoint :=
  (0, Pi.single (prescribedChartExterior g) 1)

/-- The displayed leading field in (S.4.25). The mixed second derivative in
the exterior rows is the derivative of the multiplier in the corresponding
weight-one direction. -/
noncomputable def prescribedLeadingWeightField (d : RestartFourAlgebraicData)
    (x : PrescribedWeightChartPoint) : Fin 7 → ℝ :=
  let F := prescribedConjugatedReturn d
  let b := prescribedChartBase x
  let V := prescribedWeightOneDirections x
  let E := prescribedWeightTwoDirections x
  let A := fderiv ℝ F b
  let B := fderiv ℝ (fderiv ℝ F) b
  let Q := (B V V).2
  let L := (A E).2
  let M (g : Fin 2) := (B V (prescribedExteriorUnit g)).2 (prescribedChartExterior g)
  ![(A V).2 0,
    x.2 1 + Q 1 / 2 + L 1,
    x.2 2 + Q 2 / 2 + L 2,
    x.2 3 + Q 3 / 2 + L 3,
    x.2 4 + Q 4 / 2 + L 4,
    x.2 5 * (2 + M 0),
    x.2 6 * (2 + M 1)]

/-- The (S.4.8) joint C³ estimate for the displayed leading field in the
maximum norm. The bound on scaled state size follows from (S.4.2e)
for all points of (S.4.6). -/
def PrescribedLeadingWeightFieldDerivativeBounds : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    |z 0 - α q| ≤ supplementDyadic (-24) → ‖z‖ ≤ supplementDyadic 500002 →
    ContDiffAt ℝ 3 (prescribedLeadingWeightField d) (q, z) ∧
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (prescribedLeadingWeightField d) (q, z)‖ <
      supplementDyadic 2100000

end ForsytheCG