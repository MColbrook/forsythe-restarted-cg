module

public import ProofProject.RestartFourCriticalAlphaQPBaseXSlope11
public import ProofProject.RestartFourCriticalAlphaQPProductScalar01

@[expose] public section


namespace ProofProject

noncomputable section

open Set

private theorem restartFourCriticalAlphaQPProductScalar11_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ bz ∈ Icc (-183872 / 1000 : ℝ) (-183871 / 1000 : ℝ),
    ∀ bzq ∈ Icc (-77 / 1000 : ℝ) (-765 / 10000 : ℝ),
    ∀ bx ∈ Icc (351 / 1000 : ℝ) (353 / 1000 : ℝ),
    ∀ bxq ∈ Icc (87 / 1000 : ℝ) (88 / 1000 : ℝ),
    restartFourPProductQScalarCellsArithmetic
        x1 (restartFourPlusRootQDerivArithmetic x1)
        (restartFourPArithmeticValue x1)
        (restartFourPValueFixedAlphaQDerivArithmetic x1)
        (restartFourPArithmeticValue 1)
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq bx bxq 1 ∈ Icc (-1 : ℝ) (1 : ℝ) := by
  restart_four_qpartial_p_product_scalar_certificate

theorem restartFourCriticalAlphaQPProduct11_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic
        q a h0 h1 x1 1 ∈ Icc (-1 : ℝ) (1 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x1 hx1
  rw [restartFourNumeratorPProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQPProductScalar11_raw q hq x1 hx1
  · exact restartFourCriticalAlphaQPBaseZValue01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQPBaseZSlope01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQPBaseXValue11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQPBaseXSlope11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1

end

end ProofProject
