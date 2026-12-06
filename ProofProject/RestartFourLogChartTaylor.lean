module

public import ProofProject.RestartFourExactRescaledReturn

@[expose] public section


/-!
# The algebraic Taylor bridge in logarithmic coordinates

This file separates the exact algebra of the uniform rescaling theorem from
the analytic estimates which produce its four weighted remainders. The
unscaled map below is precisely the displayed normal form, after
writing each positive external coordinate as

`E_g = amplitude(q,g) * exp(L_g)`.

Conjugating by the logarithmic chart gives the seven-dimensional leading
field literally. The final theorem records the exact `n⁻¹` Euler term and the
smallest coordinatewise `n⁻²` remainder. Thus later analytic work only has to
bound the displayed weighted Taylor remainders and the second-order Taylor
defect of the external log multiplier.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- The three fixed-sheet coordinates contained in a seven-dimensional
restart-four state. -/
def restartFourStateB (z : RestartFourState) : Fin 3 → ℝ :=
  ![z 2, z 3, z 4]

/-- The two logarithmic external-amplitude coordinates. -/
def restartFourStateLogAmplitude (z : RestartFourState) : Fin 2 → ℝ :=
  ![z 5, z 6]

@[simp] theorem restartFourLogChartScale_apply_zero
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) :
    restartFourLogChartScale d q n z 0 = z 0 := rfl

@[simp] theorem restartFourLogChartScale_apply_one
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) :
    restartFourLogChartScale d q n z 1 = z 1 / (n : ℝ) := rfl

@[simp] theorem restartFourLogChartScale_apply_two
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) :
    restartFourLogChartScale d q n z 2 =
      restartFourCriticalB d q 0 + z 2 / (n : ℝ) := rfl

@[simp] theorem restartFourLogChartScale_apply_three
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) :
    restartFourLogChartScale d q n z 3 =
      restartFourCriticalB d q 1 + z 3 / (n : ℝ) := rfl

@[simp] theorem restartFourLogChartScale_apply_four
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) :
    restartFourLogChartScale d q n z 4 =
      restartFourCriticalB d q 2 + z 4 / (n : ℝ) := rfl

@[simp] theorem restartFourLogChartScale_apply_five
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) :
    restartFourLogChartScale d q n z 5 =
      z 5 - 2 * Real.log (n : ℝ) := rfl

@[simp] theorem restartFourLogChartScale_apply_six
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) :
    restartFourLogChartScale d q n z 6 =
      z 6 - 2 * Real.log (n : ℝ) := rfl

/-- The nonlinear part of the intrinsic-normal component of the leading
field, excluding its linear `u` term. -/
def restartFourLogTaylorNormalTerm
    (d : RestartFourAlgebraicData) (beta : ℝ → ℝ)
    (q : ℝ) (z : RestartFourState) : ℝ :=
  beta (z 0) * (z 1) ^ 2 +
    ∑ g : Fin 2, d.amplitude q g *
      Real.exp (restartFourStateLogAmplitude z g) *
        restartFourNormalCoeff d q (z 0) g

/-- The nonlinear/source part of fixed-sheet coordinate `j` in the leading
field, excluding its linear `B_j` term. -/
def restartFourLogTaylorTangentTerm
    (d : RestartFourAlgebraicData) (qTwo : ℝ → Fin 3 → ℝ)
    (q : ℝ) (z : RestartFourState) (j : Fin 3) : ℝ :=
  qTwo (z 0) j * (z 1) ^ 2 +
    ∑ g : Fin 2, d.amplitude q g *
      Real.exp (restartFourStateLogAmplitude z g) *
        d.tangent q (z 0) g j

@[simp] theorem restartFourLeadingField_apply_zero
    (d : RestartFourAlgebraicData) (beta : ℝ → ℝ)
    (qTwo : ℝ → Fin 3 → ℝ) (q : ℝ) (z : RestartFourState) :
    restartFourLeadingField d beta qTwo q z 0 =
      restartFourKappa d q (z 0) * z 1 := by
  rfl

@[simp] theorem restartFourLeadingField_apply_one
    (d : RestartFourAlgebraicData) (beta : ℝ → ℝ)
    (qTwo : ℝ → Fin 3 → ℝ) (q : ℝ) (z : RestartFourState) :
    restartFourLeadingField d beta qTwo q z 1 =
      z 1 + restartFourLogTaylorNormalTerm d beta q z := by
  simp [restartFourLeadingField, restartFourLogTaylorNormalTerm,
    restartFourStateLogAmplitude]
  ring

@[simp] theorem restartFourLeadingField_apply_two
    (d : RestartFourAlgebraicData) (beta : ℝ → ℝ)
    (qTwo : ℝ → Fin 3 → ℝ) (q : ℝ) (z : RestartFourState) :
    restartFourLeadingField d beta qTwo q z 2 =
      z 2 + restartFourLogTaylorTangentTerm d qTwo q z 0 := by
  simp [restartFourLeadingField, restartFourLogTaylorTangentTerm,
    restartFourStateLogAmplitude]
  ring

@[simp] theorem restartFourLeadingField_apply_three
    (d : RestartFourAlgebraicData) (beta : ℝ → ℝ)
    (qTwo : ℝ → Fin 3 → ℝ) (q : ℝ) (z : RestartFourState) :
    restartFourLeadingField d beta qTwo q z 3 =
      z 3 + restartFourLogTaylorTangentTerm d qTwo q z 1 := by
  simp [restartFourLeadingField, restartFourLogTaylorTangentTerm,
    restartFourStateLogAmplitude]
  ring

@[simp] theorem restartFourLeadingField_apply_four
    (d : RestartFourAlgebraicData) (beta : ℝ → ℝ)
    (qTwo : ℝ → Fin 3 → ℝ) (q : ℝ) (z : RestartFourState) :
    restartFourLeadingField d beta qTwo q z 4 =
      z 4 + restartFourLogTaylorTangentTerm d qTwo q z 2 := by
  simp [restartFourLeadingField, restartFourLogTaylorTangentTerm,
    restartFourStateLogAmplitude]
  ring

@[simp] theorem restartFourLeadingField_apply_five
    (d : RestartFourAlgebraicData) (beta : ℝ → ℝ)
    (qTwo : ℝ → Fin 3 → ℝ) (q : ℝ) (z : RestartFourState) :
    restartFourLeadingField d beta qTwo q z 5 =
      2 + restartFourEll d q (z 0) 0 * z 1 +
        restartFourDApply d q 0 (restartFourStateB z) := by
  rfl

@[simp] theorem restartFourLeadingField_apply_six
    (d : RestartFourAlgebraicData) (beta : ℝ → ℝ)
    (qTwo : ℝ → Fin 3 → ℝ) (q : ℝ) (z : RestartFourState) :
    restartFourLeadingField d beta qTwo q z 6 =
      2 + restartFourEll d q (z 0) 1 * z 1 +
        restartFourDApply d q 1 (restartFourStateB z) := by
  rfl

/-- The exact weighted Taylor normal form in the unscaled logarithmic
chart. `logDefect` is `D_h(b)` from the source and the four `r` arguments are
the four displayed weighted Taylor remainders. -/
def restartFourWeightedTaylorLogReturn
    (d : RestartFourAlgebraicData)
    (beta : ℝ → ℝ) (qTwo : ℝ → Fin 3 → ℝ)
    (q : ℝ)
    (logDefect : (Fin 3 → ℝ) → Fin 2 → ℝ)
    (rA rU : RestartFourState → ℝ)
    (rB : RestartFourState → Fin 3 → ℝ)
    (rL : RestartFourState → Fin 2 → ℝ)
    (c : RestartFourState) : RestartFourState :=
  let a := c 0
  let U := c 1
  let b := restartFourStateB c
  let L := restartFourStateLogAmplitude c
  ![a + restartFourKappa d q a * U + rA c,
    U + restartFourLogTaylorNormalTerm d beta q c + rU c,
    b 0 + restartFourLogTaylorTangentTerm d qTwo q c 0 + rB c 0,
    b 1 + restartFourLogTaylorTangentTerm d qTwo q c 1 + rB c 1,
    b 2 + restartFourLogTaylorTangentTerm d qTwo q c 2 + rB c 2,
    L 0 + logDefect b 0 + restartFourEll d q a 0 * U + rL c 0,
    L 1 + logDefect b 1 + restartFourEll d q a 1 * U + rL c 1]

/-- The exact rescaled conjugate of the weighted Taylor normal form. -/
def restartFourRescaledWeightedTaylorLogReturn
    (d : RestartFourAlgebraicData)
    (beta : ℝ → ℝ) (qTwo : ℝ → Fin 3 → ℝ)
    (q : ℝ)
    (logDefect : (Fin 3 → ℝ) → Fin 2 → ℝ)
    (rA rU : RestartFourState → ℝ)
    (rB : RestartFourState → Fin 3 → ℝ)
    (rL : RestartFourState → Fin 2 → ℝ)
    (n : ℕ) (z : RestartFourState) : RestartFourState :=
  restartFourLogChartUnscale d q (n + 1)
    (restartFourWeightedTaylorLogReturn d beta qTwo q logDefect
      rA rU rB rL (restartFourLogChartScale d q n z))

private theorem exp_sub_two_log_nat
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.exp (x - 2 * Real.log (n : ℝ)) =
      Real.exp x / (n : ℝ) ^ 2 := by
  have hnpos : 0 < (n : ℝ) := by positivity
  calc
    Real.exp (x - 2 * Real.log (n : ℝ)) =
        Real.exp x / Real.exp (2 * Real.log (n : ℝ)) := by
          rw [Real.exp_sub]
    _ = Real.exp x /
        (Real.exp (Real.log (n : ℝ)) * Real.exp (Real.log (n : ℝ))) := by
          congr 1
          rw [show 2 * Real.log (n : ℝ) =
            Real.log (n : ℝ) + Real.log (n : ℝ) by ring,
            Real.exp_add]
    _ = Real.exp x / (n : ℝ) ^ 2 := by
          rw [Real.exp_log hnpos]
          ring

/-- The intrinsic-normal nonlinear term has exact weighted degree two under
the logarithmic scaling. -/
theorem restartFourLogTaylorNormalTerm_scale
    {d : RestartFourAlgebraicData} {beta : ℝ → ℝ} {q : ℝ}
    {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourLogTaylorNormalTerm d beta q
        (restartFourLogChartScale d q n z) =
      restartFourLogTaylorNormalTerm d beta q z / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp [restartFourLogTaylorNormalTerm, restartFourStateLogAmplitude,
    restartFourLogChartScale, Fin.sum_univ_two]
  rw [exp_sub_two_log_nat hn, exp_sub_two_log_nat hn]
  field_simp

/-- Every fixed-sheet nonlinear/source term has exact weighted degree two
under the logarithmic scaling. -/
theorem restartFourLogTaylorTangentTerm_scale
    {d : RestartFourAlgebraicData} {qTwo : ℝ → Fin 3 → ℝ} {q : ℝ}
    {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) (j : Fin 3) :
    restartFourLogTaylorTangentTerm d qTwo q
        (restartFourLogChartScale d q n z) j =
      restartFourLogTaylorTangentTerm d qTwo q z j / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp [restartFourLogTaylorTangentTerm,
    restartFourStateLogAmplitude, restartFourLogChartScale,
    Fin.sum_univ_two]
  rw [exp_sub_two_log_nat hn, exp_sub_two_log_nat hn]
  field_simp

/-- The exact `n⁻²` remainder left after subtracting the leading field from
the rescaled weighted Taylor map. Its coordinates are the minimal analytic
claims left by the algebraic reduction in the two-restart expansion. -/
def restartFourRescaledLogTaylorRemainder
    (d : RestartFourAlgebraicData)
    (beta : ℝ → ℝ) (qTwo : ℝ → Fin 3 → ℝ)
    (q : ℝ)
    (logDefect : (Fin 3 → ℝ) → Fin 2 → ℝ)
    (rA rU : RestartFourState → ℝ)
    (rB : RestartFourState → Fin 3 → ℝ)
    (rL : RestartFourState → Fin 2 → ℝ)
    (n : ℕ) (z : RestartFourState) : RestartFourState :=
  let c := restartFourLogChartScale d q n z
  let normal := restartFourLogTaylorNormalTerm d beta q z
  let tangent := restartFourLogTaylorTangentTerm d qTwo q z
  let B := restartFourStateB z
  ![(n : ℝ) ^ 2 * rA c,
    normal + (n : ℝ) ^ 2 * (n + 1 : ℝ) * rU c,
    tangent 0 + (n : ℝ) ^ 2 * (n + 1 : ℝ) * rB c 0,
    tangent 1 + (n : ℝ) ^ 2 * (n + 1 : ℝ) * rB c 1,
    tangent 2 + (n : ℝ) ^ 2 * (n + 1 : ℝ) * rB c 2,
    (n : ℝ) ^ 2 *
      (2 * (Real.log (n + 1 : ℝ) - Real.log (n : ℝ)) -
          2 / (n : ℝ) +
        (logDefect (restartFourStateB c) 0 -
          restartFourDApply d q 0 B / (n : ℝ)) + rL c 0),
    (n : ℝ) ^ 2 *
      (2 * (Real.log (n + 1 : ℝ) - Real.log (n : ℝ)) -
          2 / (n : ℝ) +
        (logDefect (restartFourStateB c) 1 -
          restartFourDApply d q 1 B / (n : ℝ)) + rL c 1)]

/-- Exact decomposition for the logarithmic weighted Taylor normal
form. No estimate or asymptotic notation occurs in this identity. -/
theorem restartFourRescaledWeightedTaylorLogReturn_decomposition
    {d : RestartFourAlgebraicData}
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    {q : ℝ}
    {logDefect : (Fin 3 → ℝ) → Fin 2 → ℝ}
    {rA rU : RestartFourState → ℝ}
    {rB : RestartFourState → Fin 3 → ℝ}
    {rL : RestartFourState → Fin 2 → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourRescaledWeightedTaylorLogReturn d beta qTwo q logDefect
        rA rU rB rL n z =
      z + ((n : ℝ)⁻¹) • restartFourLeadingField d beta qTwo q z +
        (((n : ℝ) ^ 2)⁻¹) •
          restartFourRescaledLogTaylorRemainder d beta qTwo q logDefect
            rA rU rB rL n z := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnormal := restartFourLogTaylorNormalTerm_scale
    (d := d) (beta := beta) (q := q) hn z
  have htangent := restartFourLogTaylorTangentTerm_scale
    (d := d) (qTwo := qTwo) (q := q) hn z
  funext i
  fin_cases i <;>
    simp [restartFourRescaledWeightedTaylorLogReturn,
      restartFourWeightedTaylorLogReturn,
      restartFourRescaledLogTaylorRemainder,
      restartFourStateB, restartFourStateLogAmplitude,
      restartFourLogChartUnscale]
  all_goals
    first
    | (rw [hnormal]; field_simp; ring)
    | (rw [htangent 0]; field_simp; ring)
    | (rw [htangent 1]; field_simp; ring)
    | (rw [htangent 2]; field_simp; ring)
    | (field_simp <;> ring)

/-- If a chosen analytic weight chart realizes the weighted Taylor normal
form, then the actual canonical two-block rescaled return has the exact decomposition above. -/
theorem restartFourExactLogRescaledChartReturn_decomposition_of_taylor
    {d : RestartFourAlgebraicData}
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    {q : ℝ}
    {chartToWeight : RestartFourState → Fin 8 → ℝ}
    {weightToChart : (Fin 8 → ℝ) → RestartFourState}
    {logDefect : (Fin 3 → ℝ) → Fin 2 → ℝ}
    {rA rU : RestartFourState → ℝ}
    {rB : RestartFourState → Fin 3 → ℝ}
    {rL : RestartFourState → Fin 2 → ℝ}
    (hTaylor : ∀ c,
      restartFourExactChartReturn d q chartToWeight weightToChart c =
        restartFourWeightedTaylorLogReturn d beta qTwo q logDefect
          rA rU rB rL c)
    {n : ℕ} (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourExactLogRescaledChartReturn
        d q chartToWeight weightToChart n z =
      z + ((n : ℝ)⁻¹) • restartFourLeadingField d beta qTwo q z +
        (((n : ℝ) ^ 2)⁻¹) •
          restartFourRescaledLogTaylorRemainder d beta qTwo q logDefect
            rA rU rB rL n z := by
  rw [restartFourExactLogRescaledChartReturn,
    hTaylor]
  exact restartFourRescaledWeightedTaylorLogReturn_decomposition hn z

/-- Combined interface: a rescaled orbit of the actual chart
return simultaneously satisfies the exact Euler-plus-remainder recurrence
and reconstructs to an orbit of one fixed canonical squared-weight map. -/
theorem restartFourExactLogRescaledOrbit_decomposition_and_covariance_of_taylor
    {d : RestartFourAlgebraicData}
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    {q : ℝ}
    {chartToWeight : RestartFourState → Fin 8 → ℝ}
    {weightToChart : (Fin 8 → ℝ) → RestartFourState}
    {logDefect : (Fin 3 → ℝ) → Fin 2 → ℝ}
    {rA rU : RestartFourState → ℝ}
    {rB : RestartFourState → Fin 3 → ℝ}
    {rL : RestartFourState → Fin 2 → ℝ}
    (hchart : ∀ w : Fin 8 → ℝ, chartToWeight (weightToChart w) = w)
    (hTaylor : ∀ c,
      restartFourExactChartReturn d q chartToWeight weightToChart c =
        restartFourWeightedTaylorLogReturn d beta qTwo q logDefect
          rA rU rB rL c)
    (N : ℕ) (hN : 1 ≤ N) (z : ℕ → RestartFourState)
    (hrec : ∀ n, z (n + 1) =
      restartFourExactLogRescaledChartReturn
        d q chartToWeight weightToChart (N + n) (z n)) :
    (∀ n, z (n + 1) =
      z n + (((N + n : ℕ) : ℝ)⁻¹) •
          restartFourLeadingField d beta qTwo q (z n) +
        ((((N + n : ℕ) : ℝ) ^ 2)⁻¹) •
          restartFourRescaledLogTaylorRemainder d beta qTwo q logDefect
            rA rU rB rL (N + n) (z n)) ∧
      ∀ n,
        chartToWeight
            (restartFourLogChartScale d q (N + (n + 1)) (z (n + 1))) =
          restartFourSelectedSquaredWeightReturn d q
            (chartToWeight
              (restartFourLogChartScale d q (N + n) (z n))) := by
  constructor
  · intro n
    rw [hrec n]
    exact restartFourExactLogRescaledChartReturn_decomposition_of_taylor
      hTaylor (by omega) (z n)
  · exact restartFourExactLogRescaledChartReturn_orbit_covariance
      hchart N z hrec

end

end ProofProject
