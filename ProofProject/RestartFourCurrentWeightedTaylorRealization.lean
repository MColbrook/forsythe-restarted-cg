module

public import ProofProject.RestartFourCurrentGeneralFixedSheetNormalColumn
public import ProofProject.RestartFourCurrentRescaledRemainder

@[expose] public section


/-!
# Current return in the weighted Taylor coordinates

This file makes the algebraic consumer of the now-complete core cubic jet
literal. The four remainder functions are defined by subtracting exactly the
terms retained in two-restart expansion from the current logarithmic chart return.
The resulting Taylor-form identity and its rescaled Euler decomposition are
exact; uniform bounds for these named remainders are the next analytic step.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)

/-- The unscaled two-block return in the current logarithmic chart at
an arbitrary parameter of the certified local family. Keeping `q` explicit
is essential: the nonzero Hopf orbit is selected at a nearby displaced
parameter, not at `d.qStar`. -/
def restartFourCurrentExactLogChartReturnAt
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) : RestartFourState :=
  restartFourExactChartReturn d q
    (restartFourCurrentIntrinsicLogChartToWeight hd q)
    (restartFourCurrentIntrinsicLogWeightToChart d q) c

/-- The original critical-parameter specialization of the current return. -/
def restartFourCurrentExactLogChartReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (c : RestartFourState) : RestartFourState :=
  restartFourCurrentExactLogChartReturnAt d hd d.qStar c

/-- The external two-step multiplier in the current scalar chart, with the
spectral parameter left free. -/
def restartFourCurrentScalarExternalMultiplierAt
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (h : Fin 2) (z : RestartFourState) : ℝ :=
  restartFourPhaseExternalMultiplier d q h
    (restartFourCurrentPhaseCoordinateInverse hd q
      (restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d q z)))

/-- The exact fixed-sheet logarithmic external defect at a possibly
displaced parameter, expressed in the three absolute current `B`
coordinates. -/
def restartFourCurrentLogDefectAt
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (b : Fin 3 → ℝ) (h : Fin 2) : ℝ :=
  Real.log (restartFourCurrentScalarExternalMultiplierAt d hd q h
    ![d.alpha q, 0, b 0, b 1, b 2, 0, 0])

/-- The exact fixed-sheet logarithmic external defect, expressed in the three
absolute current `B` coordinates. -/
def restartFourCurrentLogDefect
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (b : Fin 3 → ℝ) (h : Fin 2) : ℝ :=
  restartFourCurrentLogDefectAt d hd d.qStar b h

/-- The displaced definition specializes to the checked
zero-external multiplier germ at the critical parameter. -/
theorem restartFourCurrentLogDefect_eq_coreLogMultiplier
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (b : Fin 3 → ℝ) (h : Fin 2) :
    restartFourCurrentLogDefect d hd b h =
      restartFourCurrentCoreLogMultiplier d hd h
        ![0,
          b 0 - restartFourCriticalB d d.qStar 0,
          b 1 - restartFourCriticalB d d.qStar 1,
          b 2 - restartFourCriticalB d d.qStar 2] := by
  unfold restartFourCurrentLogDefect restartFourCurrentLogDefectAt
    restartFourCurrentScalarExternalMultiplierAt
    restartFourCurrentCoreLogMultiplier
    restartFourCurrentScalarExternalMultiplier
  congr 3
  apply congrArg restartFourIntrinsicPhaseState
  apply congrArg (restartFourCurrentIntrinsicScalarToRawState d d.qStar)
  funext i
  fin_cases i <;>
    simp [restartFourCurrentMultiplierCoreState] <;> ring

/-- Recovery-coordinate remainder at an arbitrary local-family parameter. -/
def restartFourCurrentLogTaylorRemainderAAt
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) : ℝ :=
  restartFourCurrentExactLogChartReturnAt d hd q c 0 - c 0 -
    restartFourKappa d q (c 0) * c 1

/-- Recovery-coordinate remainder after removing the retained normal shear. -/
def restartFourCurrentLogTaylorRemainderA
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (c : RestartFourState) : ℝ :=
  restartFourCurrentLogTaylorRemainderAAt d hd d.qStar c

/-- Intrinsic-normal remainder at an arbitrary local-family parameter. -/
def restartFourCurrentLogTaylorRemainderUAt
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) : ℝ :=
  restartFourCurrentExactLogChartReturnAt d hd q c 1 - c 1 -
    restartFourLogTaylorNormalTerm d
      (fun a ↦ restartFourCurrentActualBeta d hd (q, a)) q c

/-- Intrinsic-normal remainder after removing the actual pure-normal
quadratic coefficient and the two external source columns. -/
def restartFourCurrentLogTaylorRemainderU
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (c : RestartFourState) : ℝ :=
  restartFourCurrentLogTaylorRemainderUAt d hd d.qStar c

/-- Fixed-sheet tangent remainder at an arbitrary local-family parameter. -/
def restartFourCurrentLogTaylorRemainderBAt
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) : Fin 3 → ℝ :=
  ![restartFourCurrentExactLogChartReturnAt d hd q c 2 - c 2 -
      restartFourLogTaylorTangentTerm d
        (fun a ↦ restartFourCurrentActualQTwo d hd (q, a)) q c 0,
    restartFourCurrentExactLogChartReturnAt d hd q c 3 - c 3 -
      restartFourLogTaylorTangentTerm d
        (fun a ↦ restartFourCurrentActualQTwo d hd (q, a)) q c 1,
    restartFourCurrentExactLogChartReturnAt d hd q c 4 - c 4 -
      restartFourLogTaylorTangentTerm d
        (fun a ↦ restartFourCurrentActualQTwo d hd (q, a)) q c 2]

/-- Fixed-sheet tangent remainder after removing the actual pure-normal
quadratic coefficient and the two external source columns. -/
def restartFourCurrentLogTaylorRemainderB
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (c : RestartFourState) : Fin 3 → ℝ :=
  restartFourCurrentLogTaylorRemainderBAt d hd d.qStar c

/-- Logarithmic external remainder at an arbitrary local-family parameter. -/
def restartFourCurrentLogTaylorRemainderLAt
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) : Fin 2 → ℝ :=
  ![restartFourCurrentExactLogChartReturnAt d hd q c 5 - c 5 -
      restartFourCurrentLogDefectAt d hd q (restartFourStateB c) 0 -
      restartFourEll d q (c 0) 0 * c 1,
    restartFourCurrentExactLogChartReturnAt d hd q c 6 - c 6 -
      restartFourCurrentLogDefectAt d hd q (restartFourStateB c) 1 -
      restartFourEll d q (c 0) 1 * c 1]

/-- Logarithmic external remainder after removing the fixed-sheet multiplier
defect and the retained normal linear term. -/
def restartFourCurrentLogTaylorRemainderL
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (c : RestartFourState) : Fin 2 → ℝ :=
  restartFourCurrentLogTaylorRemainderLAt d hd d.qStar c

private theorem add_two_sub_two (x a b : ℝ) :
    a + b + (x - a - b) = x := by
  ring

private theorem add_three_sub_three (x a b e : ℝ) :
    a + b + e + (x - a - b - e) = x := by
  ring

private theorem finSeven_eta {α : Type*} (f : Fin 7 → α) :
    f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6] := by
  funext i
  fin_cases i <;> rfl

/-- Parameter-uniform algebraic realization. This is the exact
identity used at the displaced parameter selected by the Hopf branch; its
analytic estimates are supplied separately on a common local tube. -/
theorem restartFourCurrentExactLogChartReturnAt_eq_weightedTaylor
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) :
    restartFourCurrentExactLogChartReturnAt d hd q c =
      restartFourWeightedTaylorLogReturn d
        (fun a ↦ restartFourCurrentActualBeta d hd (q, a))
        (fun a ↦ restartFourCurrentActualQTwo d hd (q, a))
        q (restartFourCurrentLogDefectAt d hd q)
        (restartFourCurrentLogTaylorRemainderAAt d hd q)
        (restartFourCurrentLogTaylorRemainderUAt d hd q)
        (restartFourCurrentLogTaylorRemainderBAt d hd q)
        (restartFourCurrentLogTaylorRemainderLAt d hd q) c := by
  simp only [restartFourWeightedTaylorLogReturn,
    restartFourCurrentLogTaylorRemainderAAt,
    restartFourCurrentLogTaylorRemainderUAt,
    restartFourCurrentLogTaylorRemainderBAt,
    restartFourCurrentLogTaylorRemainderLAt,
    restartFourStateB, restartFourStateLogAmplitude,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    add_two_sub_two, add_three_sub_three]
  exact finSeven_eta _

/-- The current logarithmic return is exactly the weighted
Taylor normal form with the four explicitly named defects above. -/
theorem restartFourCurrentExactLogChartReturn_eq_weightedTaylor
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (c : RestartFourState) :
    restartFourCurrentExactLogChartReturn d hd c =
      restartFourWeightedTaylorLogReturn d
        (fun a ↦ restartFourCurrentActualBeta d hd (d.qStar, a))
        (fun a ↦ restartFourCurrentActualQTwo d hd (d.qStar, a))
        d.qStar (restartFourCurrentLogDefect d hd)
        (restartFourCurrentLogTaylorRemainderA d hd)
        (restartFourCurrentLogTaylorRemainderU d hd)
        (restartFourCurrentLogTaylorRemainderB d hd)
        (restartFourCurrentLogTaylorRemainderL d hd) c := by
  change restartFourCurrentExactLogChartReturnAt d hd d.qStar c =
    restartFourWeightedTaylorLogReturn d
      (fun a ↦ restartFourCurrentActualBeta d hd (d.qStar, a))
      (fun a ↦ restartFourCurrentActualQTwo d hd (d.qStar, a))
      d.qStar (restartFourCurrentLogDefectAt d hd d.qStar)
      (restartFourCurrentLogTaylorRemainderAAt d hd d.qStar)
      (restartFourCurrentLogTaylorRemainderUAt d hd d.qStar)
      (restartFourCurrentLogTaylorRemainderBAt d hd d.qStar)
      (restartFourCurrentLogTaylorRemainderLAt d hd d.qStar) c
  exact restartFourCurrentExactLogChartReturnAt_eq_weightedTaylor
    hd d.qStar c

/-- Exact displaced-parameter decomposition for the current
return. -/
theorem restartFourCurrentExactLogRescaledReturn_decomposition_taylorAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourCurrentExactLogRescaledReturn d hd q n z =
      z + ((n : ℝ)⁻¹) •
          restartFourLeadingField d
            (fun a ↦ restartFourCurrentActualBeta d hd (q, a))
            (fun a ↦ restartFourCurrentActualQTwo d hd (q, a)) q z +
        (((n : ℝ) ^ 2)⁻¹) •
          restartFourRescaledLogTaylorRemainder d
            (fun a ↦ restartFourCurrentActualBeta d hd (q, a))
            (fun a ↦ restartFourCurrentActualQTwo d hd (q, a))
            q (restartFourCurrentLogDefectAt d hd q)
            (restartFourCurrentLogTaylorRemainderAAt d hd q)
            (restartFourCurrentLogTaylorRemainderUAt d hd q)
            (restartFourCurrentLogTaylorRemainderBAt d hd q)
            (restartFourCurrentLogTaylorRemainderLAt d hd q) n z := by
  change restartFourExactLogRescaledChartReturn d q
      (restartFourCurrentIntrinsicLogChartToWeight hd q)
      (restartFourCurrentIntrinsicLogWeightToChart d q) n z = _
  exact restartFourExactLogRescaledChartReturn_decomposition_of_taylor
    (restartFourCurrentExactLogChartReturnAt_eq_weightedTaylor hd q) hn z

/-- Exact decomposition for the current return. The theorem
contains no asymptotic assumption; all remaining analysis is concentrated in
the displayed rescaled Taylor remainder. -/
theorem restartFourCurrentExactLogRescaledReturn_decomposition_taylor
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourCurrentExactLogRescaledReturn d hd d.qStar n z =
      z + ((n : ℝ)⁻¹) •
          restartFourLeadingField d
            (fun a ↦ restartFourCurrentActualBeta d hd (d.qStar, a))
            (fun a ↦ restartFourCurrentActualQTwo d hd (d.qStar, a))
            d.qStar z +
        (((n : ℝ) ^ 2)⁻¹) •
          restartFourRescaledLogTaylorRemainder d
            (fun a ↦ restartFourCurrentActualBeta d hd (d.qStar, a))
            (fun a ↦ restartFourCurrentActualQTwo d hd (d.qStar, a))
            d.qStar (restartFourCurrentLogDefect d hd)
            (restartFourCurrentLogTaylorRemainderA d hd)
            (restartFourCurrentLogTaylorRemainderU d hd)
            (restartFourCurrentLogTaylorRemainderB d hd)
            (restartFourCurrentLogTaylorRemainderL d hd) n z := by
  change restartFourCurrentExactLogRescaledReturn d hd d.qStar n z =
    z + ((n : ℝ)⁻¹) •
        restartFourLeadingField d
          (fun a ↦ restartFourCurrentActualBeta d hd (d.qStar, a))
          (fun a ↦ restartFourCurrentActualQTwo d hd (d.qStar, a))
          d.qStar z +
      (((n : ℝ) ^ 2)⁻¹) •
        restartFourRescaledLogTaylorRemainder d
          (fun a ↦ restartFourCurrentActualBeta d hd (d.qStar, a))
          (fun a ↦ restartFourCurrentActualQTwo d hd (d.qStar, a))
          d.qStar (restartFourCurrentLogDefectAt d hd d.qStar)
          (restartFourCurrentLogTaylorRemainderAAt d hd d.qStar)
          (restartFourCurrentLogTaylorRemainderUAt d hd d.qStar)
          (restartFourCurrentLogTaylorRemainderBAt d hd d.qStar)
          (restartFourCurrentLogTaylorRemainderLAt d hd d.qStar) n z
  exact restartFourCurrentExactLogRescaledReturn_decomposition_taylorAt
    hd d.qStar hn z

end

end ProofProject
