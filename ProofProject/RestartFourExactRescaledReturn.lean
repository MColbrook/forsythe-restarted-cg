module

public import ProofProject.RestartFourLeadingField
public import ProofProject.GeneralSquaredWeightOrbit

@[expose] public section


/-!
# Exact restart-four rescaling and two-block covariance

The local chart has physical coordinates `(a,U,b,E)` and the Hopf field
uses scaled logarithmic coordinates `(a,u,B,phi)`, with

`U = u / n`, `b = b_*(q) + B / n`, and
`E_g = amplitude(q,g) * exp(phi_g) / n^2`.

This file formalizes that change of coordinates separately from the local
analytic weight chart. Given chart encoding and decoding maps, it defines
the conjugate of the canonical two-block squared-weight return and proves
its exact covariance.
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

/-- The selected six core nodes followed by the two selected external nodes. -/
def restartFourSelectedSpectrum
    (d : RestartFourAlgebraicData) (q : ℝ) : RestartFourWeight :=
  ![restartFourCoreRoot d q 0,
    restartFourCoreRoot d q 1,
    restartFourCoreRoot d q 2,
    restartFourCoreRoot d q 3,
    restartFourCoreRoot d q 4,
    restartFourCoreRoot d q 5,
    restartFourExternalRoot d q 0,
    restartFourExternalRoot d q 1]

/-- Signed two-restart expansion in the logarithmic external-amplitude coordinates used by the
certified leading field. -/
def restartFourChartScale
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) : RestartFourState :=
  ![z 0,
    z 1 / (n : ℝ),
    restartFourCriticalB d q 0 + z 2 / (n : ℝ),
    restartFourCriticalB d q 1 + z 3 / (n : ℝ),
    restartFourCriticalB d q 2 + z 4 / (n : ℝ),
    d.amplitude q 0 * Real.exp (z 5) / (n : ℝ) ^ 2,
    d.amplitude q 1 * Real.exp (z 6) / (n : ℝ) ^ 2]

/-- Inverse scaling on the positive external-coordinate chart. -/
def restartFourChartUnscale
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (c : RestartFourState) : RestartFourState :=
  ![c 0,
    (n : ℝ) * c 1,
    (n : ℝ) * (c 2 - restartFourCriticalB d q 0),
    (n : ℝ) * (c 3 - restartFourCriticalB d q 1),
    (n : ℝ) * (c 4 - restartFourCriticalB d q 2),
    Real.log (((n : ℝ) ^ 2 * c 5) / d.amplitude q 0),
    Real.log (((n : ℝ) ^ 2 * c 6) / d.amplitude q 1)]

/-- Scaling and then unscaling is exactly the identity. -/
@[simp]
theorem restartFourChartUnscale_scale
    {d : RestartFourAlgebraicData} {q : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (z : RestartFourState) :
    restartFourChartUnscale d q n (restartFourChartScale d q n z) = z := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ha0 : d.amplitude q 0 ≠ 0 := (hamp 0).ne'
  have ha1 : d.amplitude q 1 ≠ 0 := (hamp 1).ne'
  have harg0 : (n : ℝ) ^ 2 *
      (d.amplitude q 0 * Real.exp (z 5) / (n : ℝ) ^ 2) /
        d.amplitude q 0 = Real.exp (z 5) := by
    field_simp
  have harg1 : (n : ℝ) ^ 2 *
      (d.amplitude q 1 * Real.exp (z 6) / (n : ℝ) ^ 2) /
        d.amplitude q 1 = Real.exp (z 6) := by
    field_simp
  have hlog0 : Real.log ((n : ℝ) ^ 2 *
      (d.amplitude q 0 * Real.exp (z 5) / (n : ℝ) ^ 2) /
        d.amplitude q 0) = z 5 := by
    rw [harg0, Real.log_exp]
  have hlog1 : Real.log ((n : ℝ) ^ 2 *
      (d.amplitude q 1 * Real.exp (z 6) / (n : ℝ) ^ 2) /
        d.amplitude q 1) = z 6 := by
    rw [harg1, Real.log_exp]
  funext i
  fin_cases i <;>
    simp [restartFourChartScale, restartFourChartUnscale,
      hlog0, hlog1] <;>
    field_simp

/-- On positive external chart coordinates, unscaling and then scaling is
exactly the identity. -/
@[simp]
theorem restartFourChartScale_unscale
    {d : RestartFourAlgebraicData} {q : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    {c : RestartFourState} (hext : 0 < c 5 ∧ 0 < c 6) :
    restartFourChartScale d q n (restartFourChartUnscale d q n c) = c := by
  have hnpos : 0 < (n : ℝ) := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have ha0 : 0 < d.amplitude q 0 := hamp 0
  have ha1 : 0 < d.amplitude q 1 := hamp 1
  have hratio0 : 0 < ((n : ℝ) ^ 2 * c 5) / d.amplitude q 0 :=
    div_pos (mul_pos (sq_pos_of_pos hnpos) hext.1) ha0
  have hratio1 : 0 < ((n : ℝ) ^ 2 * c 6) / d.amplitude q 1 :=
    div_pos (mul_pos (sq_pos_of_pos hnpos) hext.2) ha1
  funext i
  fin_cases i <;>
    simp [restartFourChartScale, restartFourChartUnscale,
      hn0, Real.exp_log hratio0, Real.exp_log hratio1] <;>
    field_simp

/-- The selected restart-four two-block canonical weight return. -/
def restartFourSelectedSquaredWeightReturn
    (d : RestartFourAlgebraicData) (q : ℝ)
    (w : RestartFourWeight) : RestartFourWeight :=
  generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
    (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q) w)

/-- The exact two-block return expressed in any chosen local chart. -/
def restartFourExactChartReturn
    (d : RestartFourAlgebraicData) (q : ℝ)
    (chartToWeight : RestartFourState → RestartFourWeight)
    (weightToChart : RestartFourWeight → RestartFourState)
    (c : RestartFourState) : RestartFourState :=
  weightToChart
    (restartFourSelectedSquaredWeightReturn d q (chartToWeight c))

/-- One fixed two-block weight return conjugated by the incoming
scale `n` and outgoing scale `n+1`. -/
def restartFourExactRescaledChartReturn
    (d : RestartFourAlgebraicData) (q : ℝ)
    (chartToWeight : RestartFourState → RestartFourWeight)
    (weightToChart : RestartFourWeight → RestartFourState)
    (n : ℕ) (z : RestartFourState) : RestartFourState :=
  restartFourChartUnscale d q (n + 1)
    (restartFourExactChartReturn d q chartToWeight weightToChart
      (restartFourChartScale d q n z))

/-- Exact chart covariance before applying the chart-to-weight map. -/
theorem restartFourExactRescaledChartReturn_scale
    {d : RestartFourAlgebraicData} {q : ℝ}
    {chartToWeight : RestartFourState → RestartFourWeight}
    {weightToChart : RestartFourWeight → RestartFourState}
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (n : ℕ) (z : RestartFourState)
    (hext :
      let c := restartFourExactChartReturn d q chartToWeight weightToChart
        (restartFourChartScale d q n z)
      0 < c 5 ∧ 0 < c 6) :
    restartFourChartScale d q (n + 1)
        (restartFourExactRescaledChartReturn d q chartToWeight weightToChart n z) =
      restartFourExactChartReturn d q chartToWeight weightToChart
        (restartFourChartScale d q n z) := by
  exact restartFourChartScale_unscale (by omega) hamp hext

/-- Exact covariance with the canonical squared-weight return. The
only chart assumption is the right-inverse identity at the returned weight. -/
theorem restartFourExactRescaledChartReturn_weight_covariance
    {d : RestartFourAlgebraicData} {q : ℝ}
    {chartToWeight : RestartFourState → RestartFourWeight}
    {weightToChart : RestartFourWeight → RestartFourState}
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (hchart : ∀ w : RestartFourWeight,
      chartToWeight (weightToChart w) = w)
    (n : ℕ) (z : RestartFourState)
    (hext :
      let c := restartFourExactChartReturn d q chartToWeight weightToChart
        (restartFourChartScale d q n z)
      0 < c 5 ∧ 0 < c 6) :
    chartToWeight
        (restartFourChartScale d q (n + 1)
          (restartFourExactRescaledChartReturn
            d q chartToWeight weightToChart n z)) =
      restartFourSelectedSquaredWeightReturn d q
        (chartToWeight (restartFourChartScale d q n z)) := by
  rw [restartFourExactRescaledChartReturn_scale hamp n z hext]
  exact hchart _

/-- Reconstructing a scaled-state orbit at the successive physical indices
`N+n` gives an exact orbit of one fixed two-block squared-weight map. -/
theorem restartFourExactRescaledChartReturn_orbit_covariance
    {d : RestartFourAlgebraicData} {q : ℝ}
    {chartToWeight : RestartFourState → RestartFourWeight}
    {weightToChart : RestartFourWeight → RestartFourState}
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (hchart : ∀ w : RestartFourWeight,
      chartToWeight (weightToChart w) = w)
    (N : ℕ) (z : ℕ → RestartFourState)
    (hrec : ∀ n, z (n + 1) =
      restartFourExactRescaledChartReturn d q chartToWeight weightToChart
        (N + n) (z n))
    (hext : ∀ n,
      let c := restartFourExactChartReturn d q chartToWeight weightToChart
        (restartFourChartScale d q (N + n) (z n))
      0 < c 5 ∧ 0 < c 6) :
    ∀ n,
      chartToWeight (restartFourChartScale d q (N + (n + 1)) (z (n + 1))) =
        restartFourSelectedSquaredWeightReturn d q
          (chartToWeight (restartFourChartScale d q (N + n) (z n))) := by
  intro n
  rw [hrec n]
  have hindex : N + (n + 1) = (N + n) + 1 := by omega
  rw [hindex]
  exact restartFourExactRescaledChartReturn_weight_covariance
    hamp hchart (N + n) (z n) (hext n)

/-! ## Equivalent logarithmic external chart -/

/-- The same scaling after replacing each positive external coordinate
`E_g` by `log (E_g / amplitude(q,g))`. This is the chart used by
`restartFourLeadingField`. -/
def restartFourLogChartScale
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (z : RestartFourState) : RestartFourState :=
  ![z 0,
    z 1 / (n : ℝ),
    restartFourCriticalB d q 0 + z 2 / (n : ℝ),
    restartFourCriticalB d q 1 + z 3 / (n : ℝ),
    restartFourCriticalB d q 2 + z 4 / (n : ℝ),
    z 5 - 2 * Real.log (n : ℝ),
    z 6 - 2 * Real.log (n : ℝ)]

/-- Inverse of the logarithmic scaling. -/
def restartFourLogChartUnscale
    (d : RestartFourAlgebraicData) (q : ℝ) (n : ℕ)
    (c : RestartFourState) : RestartFourState :=
  ![c 0,
    (n : ℝ) * c 1,
    (n : ℝ) * (c 2 - restartFourCriticalB d q 0),
    (n : ℝ) * (c 3 - restartFourCriticalB d q 1),
    (n : ℝ) * (c 4 - restartFourCriticalB d q 2),
    c 5 + 2 * Real.log (n : ℝ),
    c 6 + 2 * Real.log (n : ℝ)]

@[simp]
theorem restartFourLogChartUnscale_scale
    {d : RestartFourAlgebraicData} {q : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (z : RestartFourState) :
    restartFourLogChartUnscale d q n
        (restartFourLogChartScale d q n z) = z := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  funext i
  fin_cases i <;>
    simp [restartFourLogChartScale, restartFourLogChartUnscale] <;>
    field_simp

@[simp]
theorem restartFourLogChartScale_unscale
    {d : RestartFourAlgebraicData} {q : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (c : RestartFourState) :
    restartFourLogChartScale d q n
        (restartFourLogChartUnscale d q n c) = c := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  funext i
  fin_cases i <;>
    simp [restartFourLogChartScale, restartFourLogChartUnscale] <;>
    field_simp <;>
    ring

/-- The exact canonical two-block return in the logarithmic scaled chart. -/
def restartFourExactLogRescaledChartReturn
    (d : RestartFourAlgebraicData) (q : ℝ)
    (chartToWeight : RestartFourState → RestartFourWeight)
    (weightToChart : RestartFourWeight → RestartFourState)
    (n : ℕ) (z : RestartFourState) : RestartFourState :=
  restartFourLogChartUnscale d q (n + 1)
    (restartFourExactChartReturn d q chartToWeight weightToChart
      (restartFourLogChartScale d q n z))

/-- Exact covariance in the logarithmic chart. -/
theorem restartFourExactLogRescaledChartReturn_weight_covariance
    {d : RestartFourAlgebraicData} {q : ℝ}
    {chartToWeight : RestartFourState → RestartFourWeight}
    {weightToChart : RestartFourWeight → RestartFourState}
    (hchart : ∀ w : RestartFourWeight,
      chartToWeight (weightToChart w) = w)
    (n : ℕ) (z : RestartFourState) :
    chartToWeight
        (restartFourLogChartScale d q (n + 1)
          (restartFourExactLogRescaledChartReturn
            d q chartToWeight weightToChart n z)) =
      restartFourSelectedSquaredWeightReturn d q
        (chartToWeight (restartFourLogChartScale d q n z)) := by
  rw [restartFourExactLogRescaledChartReturn]
  rw [restartFourLogChartScale_unscale (by omega)]
  exact hchart _

/-- Orbit form of logarithmic chart covariance. -/
theorem restartFourExactLogRescaledChartReturn_orbit_covariance
    {d : RestartFourAlgebraicData} {q : ℝ}
    {chartToWeight : RestartFourState → RestartFourWeight}
    {weightToChart : RestartFourWeight → RestartFourState}
    (hchart : ∀ w : RestartFourWeight,
      chartToWeight (weightToChart w) = w)
    (N : ℕ) (z : ℕ → RestartFourState)
    (hrec : ∀ n, z (n + 1) =
      restartFourExactLogRescaledChartReturn d q chartToWeight weightToChart
        (N + n) (z n)) :
    ∀ n,
      chartToWeight
          (restartFourLogChartScale d q (N + (n + 1)) (z (n + 1))) =
        restartFourSelectedSquaredWeightReturn d q
          (chartToWeight
            (restartFourLogChartScale d q (N + n) (z n))) := by
  intro n
  rw [hrec n]
  have hindex : N + (n + 1) = (N + n) + 1 := by omega
  rw [hindex]
  exact restartFourExactLogRescaledChartReturn_weight_covariance
    hchart (N + n) (z n)

end

end ProofProject
