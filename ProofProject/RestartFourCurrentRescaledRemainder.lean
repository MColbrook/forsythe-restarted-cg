module

public import ProofProject.RestartFourCurrentLogWeightChart

@[expose] public section


/-!
# A single exact remainder for the current restart-four return

For shadowing it is unnecessary to retain four separate coordinate
remainders once their weighted Taylor estimates have been proved. This file
packages the current logarithmic rescaled return with the one vector-valued
remainder which remains after subtracting its leading Euler term. The
decomposition is an exact identity. Consequently the analytic interface
needed is reduced to a uniform bounded-Lipschitz estimate for this
single remainder on the chosen compact tube.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- The exact current two-block return in logarithmic coordinates. -/
def restartFourCurrentExactLogRescaledReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (n : ℕ) (z : RestartFourState) : RestartFourState :=
  restartFourExactLogRescaledChartReturn d q
    (restartFourCurrentIntrinsicLogChartToWeight hd q)
    (restartFourCurrentIntrinsicLogWeightToChart d q) n z

/-- The smallest exact vector remainder after subtracting the leading Euler
term from the current rescaled return. -/
def restartFourCurrentExactLogRescaledRemainder
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ → ℝ) (qTwo : ℝ → Fin 3 → ℝ)
    (q : ℝ) (n : ℕ) (z : RestartFourState) : RestartFourState :=
  (n : ℝ) ^ 2 •
    (restartFourCurrentExactLogRescaledReturn d hd q n z - z -
      ((n : ℝ)⁻¹) • restartFourLeadingField d beta qTwo q z)

/-- Exact Euler-plus-remainder form for the current rescaled map.  All later
Taylor work may target only the norm and Lipschitz bounds of the named
remainder above. -/
theorem restartFourCurrentExactLogRescaledReturn_decomposition
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    {q : ℝ} {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourCurrentExactLogRescaledReturn d hd q n z =
      z + ((n : ℝ)⁻¹) • restartFourLeadingField d beta qTwo q z +
        (((n : ℝ) ^ 2)⁻¹) •
          restartFourCurrentExactLogRescaledRemainder
            d hd beta qTwo q n z := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  funext i
  simp [restartFourCurrentExactLogRescaledRemainder]
  field_simp
  ring

/-- Local exact covariance of the current logarithmic rescaled return.  The
hypotheses are precisely the regular-locus conditions for the one returned
weight, rather than a false global inverse assumption on the chart. -/
theorem restartFourCurrentExactLogRescaledReturn_weight_covariance
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (n : ℕ) (z : RestartFourState)
    (hw :
      let w := restartFourSelectedSquaredWeightReturn d q
        (restartFourCurrentIntrinsicLogChartToWeight hd q
          (restartFourLogChartScale d q n z))
      ∑ i, w i = 1)
    (hwext :
      let w := restartFourSelectedSquaredWeightReturn d q
        (restartFourCurrentIntrinsicLogChartToWeight hd q
          (restartFourLogChartScale d q n z))
      0 < w 6 ∧ 0 < w 7)
    (hremaining :
      let w := restartFourSelectedSquaredWeightReturn d q
        (restartFourCurrentIntrinsicLogChartToWeight hd q
          (restartFourLogChartScale d q n z))
      1 - w 6 - w 7 ≠ 0)
    (hdet :
      let w := restartFourSelectedSquaredWeightReturn d q
        (restartFourCurrentIntrinsicLogChartToWeight hd q
          (restartFourLogChartScale d q n z))
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourIntrinsicNormalizeCoreWeight w)).det ≠ 0)
    (hscale :
      let w := restartFourSelectedSquaredWeightReturn d q
        (restartFourCurrentIntrinsicLogChartToWeight hd q
          (restartFourLogChartScale d q n z))
      degreeFourRecoveredScale (restartFourCoreRoot d q)
        (restartFourIntrinsicNormalizeCoreWeight w) ≠ 0)
    (hAeval :
      let w := restartFourSelectedSquaredWeightReturn d q
        (restartFourCurrentIntrinsicLogChartToWeight hd q
          (restartFourLogChartScale d q n z))
      ∀ i : Fin 6,
        (degreeFourRecoveredPolynomial (restartFourCoreRoot d q)
            (restartFourIntrinsicNormalizeCoreWeight w)).eval
          (restartFourCoreRoot d q i) ≠ 0)
    (hc :
      let w := restartFourSelectedSquaredWeightReturn d q
        (restartFourCurrentIntrinsicLogChartToWeight hd q
          (restartFourLogChartScale d q n z))
      (q, restartFourPhaseWeightToCoefficientChart d q
          (restartFourIntrinsicNormalizeCoreWeight w)) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).source) :
    restartFourCurrentIntrinsicLogChartToWeight hd q
        (restartFourLogChartScale d q (n + 1)
          (restartFourCurrentExactLogRescaledReturn d hd q n z)) =
      restartFourSelectedSquaredWeightReturn d q
        (restartFourCurrentIntrinsicLogChartToWeight hd q
          (restartFourLogChartScale d q n z)) := by
  let w := restartFourSelectedSquaredWeightReturn d q
    (restartFourCurrentIntrinsicLogChartToWeight hd q
      (restartFourLogChartScale d q n z))
  change restartFourCurrentIntrinsicLogChartToWeight hd q
      (restartFourLogChartScale d q (n + 1)
        (restartFourLogChartUnscale d q (n + 1)
          (restartFourCurrentIntrinsicLogWeightToChart d q w))) = w
  rw [restartFourLogChartScale_unscale (by omega)]
  exact restartFourCurrentIntrinsicLogChartToWeight_weightToChart
    hd hamp hcore hw hwext hremaining hdet hscale hAeval hc

end

end ProofProject
