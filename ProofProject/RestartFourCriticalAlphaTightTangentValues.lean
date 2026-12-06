module

public import ProofProject.RestartFourCriticalAlphaQTightBasicCells
public import ProofProject.RestartFourCriticalAlphaQTightNumeratorValues

@[expose] public section


/-!
# Tight tangent values on the transported restart-four alpha collar

The expensive numerator evaluations are imported as scalar cells.  The four
tangent rates are then assembled by a small rational evaluator, avoiding a
second expansion of the reduced kernels.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourTangentRateValueCellsArithmetic
    (x y dy d0 d1 n0 n1 : ℝ) : ℝ :=
  (-2 / restartFourC) *
    (dy * restartFourEndpointLinearArithmetic (n0 / d0) (n1 / d1) y +
      2 * restartFourVCArithmetic x)

lemma restartFourTangentRatePlus_eq_valueCellsArithmetic
    (q a h0 h1 x y dy : ℝ) :
    restartFourTangentRatePlusArithmetic q a h0 h1 x y dy =
      restartFourTangentRateValueCellsArithmetic x y dy
        (restartFourDeltaQuotientArithmetic q h0 h1 0)
        (restartFourDeltaQuotientArithmetic q h0 h1 1)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x 1) := by
  rfl

macro "restart_four_tangent_value_cells_certificate" : tactic =>
  `(tactic| simp only [restartFourTangentRateValueCellsArithmetic,
      restartFourEndpointLinearArithmetic, restartFourVCArithmetic,
      restartFourPArithmeticValue, restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

private theorem restartFourCriticalAlphaTightTangentValue00_cells_raw :
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ dy0 ∈ Icc (-3417331 / 10000000 : ℝ) (-3417330 / 10000000 : ℝ),
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ n00 ∈ Icc (-2294520237 / 1000 : ℝ) (-2294520236 / 1000 : ℝ),
    ∀ n01 ∈ Icc (5152333775 / 1000 : ℝ) (5152333776 / 1000 : ℝ),
    restartFourTangentRateValueCellsArithmetic
        x0 x0 dy0 d0 d1 n00 n01 ∈
      Icc (-2027641 / 10 : ℝ) (-2027640 / 10 : ℝ) := by
  restart_four_tangent_value_cells_certificate

private theorem restartFourCriticalAlphaTightTangentValue01_cells_raw :
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ dy0 ∈ Icc (-3417331 / 10000000 : ℝ) (-3417330 / 10000000 : ℝ),
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ n10 ∈ Icc (-15824417 / 100000 : ℝ) (-15824415 / 100000 : ℝ),
    ∀ n11 ∈ Icc (7513789 / 100000 : ℝ) (7513791 / 100000 : ℝ),
    restartFourTangentRateValueCellsArithmetic
        x1 x0 dy0 d0 d1 n10 n11 ∈
      Icc (302522 / 10000 : ℝ) (302523 / 10000 : ℝ) := by
  restart_four_tangent_value_cells_certificate

private theorem restartFourCriticalAlphaTightTangentValue10_cells_raw :
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ dy1 ∈ Icc (-2265996 / 10000000 : ℝ) (-2265995 / 10000000 : ℝ),
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ n00 ∈ Icc (-2294520237 / 1000 : ℝ) (-2294520236 / 1000 : ℝ),
    ∀ n01 ∈ Icc (5152333775 / 1000 : ℝ) (5152333776 / 1000 : ℝ),
    restartFourTangentRateValueCellsArithmetic
        x0 x1 dy1 d0 d1 n00 n01 ∈
      Icc (2453671 / 10 : ℝ) (2453674 / 10 : ℝ) := by
  restart_four_tangent_value_cells_certificate

private theorem restartFourCriticalAlphaTightTangentValue11_cells_raw :
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ dy1 ∈ Icc (-2265996 / 10000000 : ℝ) (-2265995 / 10000000 : ℝ),
    ∀ d0 ∈ Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ),
    ∀ d1 ∈ Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ),
    ∀ n10 ∈ Icc (-15824417 / 100000 : ℝ) (-15824415 / 100000 : ℝ),
    ∀ n11 ∈ Icc (7513789 / 100000 : ℝ) (7513791 / 100000 : ℝ),
    restartFourTangentRateValueCellsArithmetic
        x1 x1 dy1 d0 d1 n10 n11 ∈
      Icc (-216854 / 10000 : ℝ) (-216853 / 10000 : ℝ) := by
  restart_four_tangent_value_cells_certificate

theorem restartFourCriticalAlphaTightTangentValue00_raw
    {q a h0 h1 x0 : ℝ}
    (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ)) :
    restartFourTangentRatePlusArithmetic q a h0 h1 x0 x0
        (restartFourDeltaPlusArithmetic h0 h1 x0) ∈
      Icc (-2027641 / 10 : ℝ) (-2027640 / 10 : ℝ) := by
  rw [restartFourTangentRatePlus_eq_valueCellsArithmetic]
  exact restartFourCriticalAlphaTightTangentValue00_cells_raw
    x0 hx0 _ (restartFourCriticalAlphaQTightDX0Value_raw h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaQTightD0Value_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQTightD1Value_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQTightNumeratorValue00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaQTightNumeratorValue01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)

theorem restartFourCriticalAlphaTightTangentValue01_raw
    {q a h0 h1 x0 x1 : ℝ}
    (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0
        (restartFourDeltaPlusArithmetic h0 h1 x0) ∈
      Icc (302522 / 10000 : ℝ) (302523 / 10000 : ℝ) := by
  rw [restartFourTangentRatePlus_eq_valueCellsArithmetic]
  exact restartFourCriticalAlphaTightTangentValue01_cells_raw
    x0 hx0 x1 hx1 _ (restartFourCriticalAlphaQTightDX0Value_raw h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaQTightD0Value_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQTightD1Value_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQTightNumeratorValue10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQTightNumeratorValue11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

theorem restartFourCriticalAlphaTightTangentValue10_raw
    {q a h0 h1 x0 x1 : ℝ}
    (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx0 : x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ))
    (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1
        (restartFourDeltaPlusArithmetic h0 h1 x1) ∈
      Icc (2453671 / 10 : ℝ) (2453674 / 10 : ℝ) := by
  rw [restartFourTangentRatePlus_eq_valueCellsArithmetic]
  exact restartFourCriticalAlphaTightTangentValue10_cells_raw
    x0 hx0 x1 hx1 _ (restartFourCriticalAlphaQTightDX1Value_raw h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQTightD0Value_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQTightD1Value_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQTightNumeratorValue00_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)
    _ (restartFourCriticalAlphaQTightNumeratorValue01_raw q hq a ha h0 hh0 h1 hh1 x0 hx0)

theorem restartFourCriticalAlphaTightTangentValue11_raw
    {q a h0 h1 x1 : ℝ}
    (hq : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    (ha : a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper)
    (hh0 : h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ))
    (hh1 : h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ))
    (hx1 : x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ)) :
    restartFourTangentRatePlusArithmetic q a h0 h1 x1 x1
        (restartFourDeltaPlusArithmetic h0 h1 x1) ∈
      Icc (-216854 / 10000 : ℝ) (-216853 / 10000 : ℝ) := by
  rw [restartFourTangentRatePlus_eq_valueCellsArithmetic]
  exact restartFourCriticalAlphaTightTangentValue11_cells_raw
    x1 hx1 _ (restartFourCriticalAlphaQTightDX1Value_raw h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQTightD0Value_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQTightD1Value_raw q hq h0 hh0 h1 hh1)
    _ (restartFourCriticalAlphaQTightNumeratorValue10_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)
    _ (restartFourCriticalAlphaQTightNumeratorValue11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1)

end

end ProofProject
