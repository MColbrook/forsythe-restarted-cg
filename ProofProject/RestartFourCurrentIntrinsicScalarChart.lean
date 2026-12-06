module

public import ProofProject.RestartFourCurrentIntrinsicWeightChart

@[expose] public section


/-!
# Current-parameter intrinsic chart in the scalar `B` convention

The fixed-sheet factor base is now `(C,H_q)` at the current parameter. This
is the scalar convention used in two-restart expansion before the `n`-dependent rescaling.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- Translate scalar leading-field coordinates to current raw factor
coordinates. -/
def restartFourCurrentIntrinsicScalarToRawState
    (d : RestartFourAlgebraicData) (q : ℝ)
    (z : RestartFourState) : RestartFourState :=
  ![z 0, z 1,
    restartFourC + z 2 - restartFourCriticalB d q 0,
    (restartFourH d q).coeff 0 + z 3 - restartFourCriticalB d q 1,
    (restartFourH d q).coeff 1 + z 4 - restartFourCriticalB d q 2,
    z 5, z 6]

/-- Inverse translation from current raw factor coordinates. -/
def restartFourCurrentIntrinsicRawToScalarState
    (d : RestartFourAlgebraicData) (q : ℝ)
    (z : RestartFourState) : RestartFourState :=
  ![z 0, z 1,
    restartFourCriticalB d q 0 + z 2 - restartFourC,
    restartFourCriticalB d q 1 + z 3 - (restartFourH d q).coeff 0,
    restartFourCriticalB d q 2 + z 4 - (restartFourH d q).coeff 1,
    z 5, z 6]

@[simp]
theorem restartFourCurrentIntrinsicRawToScalarState_scalarToRawState
    (d : RestartFourAlgebraicData) (q : ℝ) (z : RestartFourState) :
    restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourCurrentIntrinsicScalarToRawState d q z) = z := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentIntrinsicRawToScalarState,
      restartFourCurrentIntrinsicScalarToRawState] <;>
    ring

@[simp]
theorem restartFourCurrentIntrinsicScalarToRawState_rawToScalarState
    (d : RestartFourAlgebraicData) (q : ℝ) (z : RestartFourState) :
    restartFourCurrentIntrinsicScalarToRawState d q
        (restartFourCurrentIntrinsicRawToScalarState d q z) = z := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentIntrinsicRawToScalarState,
      restartFourCurrentIntrinsicScalarToRawState] <;>
    ring

/-- The scalar critical equilibrium is the current raw intrinsic fixed-sheet
base. -/
theorem restartFourCurrentIntrinsicScalarToRawState_equilibrium
    (d : RestartFourAlgebraicData) (q : ℝ) :
    restartFourCurrentIntrinsicScalarToRawState d q
        (restartFourLeadingEquilibrium d q) =
      restartFourIntrinsicLeadingEquilibrium d q (d.alpha q) := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentIntrinsicScalarToRawState,
      restartFourLeadingEquilibrium,
      restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourPhaseIntrinsicBase]

/-- Current-parameter scalar chart to eight-node weights. -/
def restartFourCurrentIntrinsicScalarChartToWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (z : RestartFourState) : RestartFourWeight :=
  restartFourCurrentIntrinsicChartToWeight hd q
    (restartFourCurrentIntrinsicScalarToRawState d q z)

/-- Current-parameter scalar decoder. -/
def restartFourCurrentIntrinsicScalarWeightToChart
    (d : RestartFourAlgebraicData) (q : ℝ)
    (w : RestartFourWeight) : RestartFourState :=
  restartFourCurrentIntrinsicRawToScalarState d q
    (restartFourCurrentIntrinsicWeightToChart d q w)

/-- The two-block return in the scalar chart. -/
def restartFourCurrentCertifiedIntrinsicScalarReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (z : RestartFourState) : RestartFourState :=
  restartFourExactChartReturn d q
    (restartFourCurrentIntrinsicScalarChartToWeight hd q)
    (restartFourCurrentIntrinsicScalarWeightToChart d q) z

/-- Conditional exact identity on the entire current scalar fixed sheet:
`U=E_-=E_+=0`, with the recovery root and all three tangent `B`
coordinates free. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_fixedSheet_general
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {z : RestartFourState}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hz1 : z 1 = 0) (hz5 : z 5 = 0) (hz6 : z 6 = 0)
    (hy : (q, restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d q z)) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target)
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q
      (restartFourCurrentPhaseCoordinateInverse hd q
        (restartFourIntrinsicPhaseState
          (restartFourCurrentIntrinsicScalarToRawState d q z))))
    (hzero : (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourCurrentPhaseCoordinateInverse hd q
          (restartFourIntrinsicPhaseState
            (restartFourCurrentIntrinsicScalarToRawState d q z))))).eval 0 ≠ 0)
    (hzeroNext : (canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseSuccessorState d q
          (restartFourCurrentPhaseCoordinateInverse hd q
            (restartFourIntrinsicPhaseState
              (restartFourCurrentIntrinsicScalarToRawState d q z)))))).eval 0 ≠ 0) :
    restartFourCurrentCertifiedIntrinsicScalarReturn d hd q z = z := by
  let raw := restartFourCurrentIntrinsicScalarToRawState d q z
  have hraw1 : raw 1 = 0 := by simpa [raw,
    restartFourCurrentIntrinsicScalarToRawState] using hz1
  have hraw5 : raw 5 = 0 := by simpa [raw,
    restartFourCurrentIntrinsicScalarToRawState] using hz5
  have hraw6 : raw 6 = 0 := by simpa [raw,
    restartFourCurrentIntrinsicScalarToRawState] using hz6
  have hfixed : restartFourExactChartReturn d q
      (restartFourCurrentIntrinsicChartToWeight hd q)
      (restartFourCurrentIntrinsicWeightToChart d q) raw = raw := by
    exact restartFourCurrentIntrinsicExactChartReturn_fixedSheet_general
      hd hcore hraw5 hraw6 hy hregular hzero hzeroNext
  change restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourCurrentIntrinsicWeightToChart d q
        (restartFourSelectedSquaredWeightReturn d q
          (restartFourCurrentIntrinsicChartToWeight hd q raw))) = z
  change restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourExactChartReturn d q
        (restartFourCurrentIntrinsicChartToWeight hd q)
        (restartFourCurrentIntrinsicWeightToChart d q) raw) = z
  rw [hfixed]
  exact restartFourCurrentIntrinsicRawToScalarState_scalarToRawState d q z

end

end ProofProject
