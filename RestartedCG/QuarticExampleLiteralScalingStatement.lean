module

public import RestartedCG.QuarticExampleConjugatedReturnStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

def prescribedChartExterior (g : Fin 2) : Fin 7 := ![5, 6] g

def prescribedWeightExterior (g : Fin 2) : Fin 8 := ![6, 7] g

noncomputable def prescribedRestartMultiplier (x : ℝ × (Fin 8 → ℝ)) (i : Fin 8) : ℝ :=
  prescribedJointResidualFactor i x ^ 2 / prescribedJointRawNormalization x

noncomputable def prescribedReturnMultiplier (d : RestartFourAlgebraicData)
    (x : ℝ × (Fin 7 → ℝ)) (g : Fin 2) : ℝ :=
  let y := prescribedJointChartInv d x
  let i := prescribedWeightExterior g
  prescribedRestartMultiplier y i * prescribedRestartMultiplier (prescribedJointRawStep y) i

noncomputable def prescribedRawSheet (a : ℝ) : Fin 7 → ℝ := ![a, 0, 0, 0, 0, 0, 0]

noncomputable def prescribedWeightScale (t : ℝ) (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![z 0, t * z 1, t * z 2, t * z 3, t * z 4, t ^ 2 * z 5, t ^ 2 * z 6]

noncomputable def prescribedWeightUnscale (t : ℝ) (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![z 0, (1 + t) * z 1 / t, (1 + t) * z 2 / t, (1 + t) * z 3 / t, (1 + t) * z 4 / t,
    (1 + t) ^ 2 * z 5 / t ^ 2, (1 + t) ^ 2 * z 6 / t ^ 2]

noncomputable def prescribedWeightRescaledReturn (d : RestartFourAlgebraicData)
    (t q : ℝ) (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  prescribedWeightUnscale t (prescribedConjugatedReturn d (q, prescribedWeightScale t z)).2

/-- The exterior factor in (S.4.24) and its exact cancellation of the
apparent exterior singularity in (S.4.25), for both nonzero signs of t. -/
def PrescribedLiteralScaling : Prop :=
  ∀ (d : RestartFourAlgebraicData) (t q : ℝ) (z : Fin 7 → ℝ) (g : Fin 2),
    (prescribedConjugatedReturn d (q, z)).2 (prescribedChartExterior g) =
      z (prescribedChartExterior g) * prescribedReturnMultiplier d (q, z) g ∧
    (t ≠ 0 → prescribedWeightRescaledReturn d t q z (prescribedChartExterior g) =
      (1 + t) ^ 2 * z (prescribedChartExterior g) *
        prescribedReturnMultiplier d (q, prescribedWeightScale t z) g)

/-- The actual fixed sheet and its neutral exterior multiplier from
(S.4.24), on the full stipulated recovery-root interval. -/
def PrescribedLiteralSheetNeutrality : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a : ℝ, |a - α q| ≤ supplementDyadic (-24) →
    prescribedConjugatedReturn d (q, prescribedRawSheet a) = (q, prescribedRawSheet a) ∧
    ∀ g, prescribedReturnMultiplier d (q, prescribedRawSheet a) g = 1

end ForsytheCG