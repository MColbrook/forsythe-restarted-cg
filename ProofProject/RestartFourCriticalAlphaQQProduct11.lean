module

public import ProofProject.RestartFourCriticalAlphaQPProduct11
public import ProofProject.RestartFourCriticalAlphaQQPxBxSlope11
public import ProofProject.RestartFourCriticalAlphaQQProductScalar01

@[expose] public section


namespace ProofProject

noncomputable section

open Set

private theorem restartFourCriticalAlphaQQProductScalar11_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ bz ∈ Icc (-19485 / 1000 : ℝ) (-19484 / 1000 : ℝ),
    ∀ bzq ∈ Icc (11709 / 1000 : ℝ) (11711 / 1000 : ℝ),
    ∀ pxBx ∈ Icc (1208 / 1000 : ℝ) (1210 / 1000 : ℝ),
    ∀ pxBxq ∈ Icc (559 / 1000 : ℝ) (560 / 1000 : ℝ),
    restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue 1)
        x1 (restartFourPlusRootQDerivArithmetic x1) 1
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq pxBx pxBxq ∈ Icc (26 : ℝ) (27 : ℝ) := by
  restart_four_qpartial_q_product_scalar_certificate

theorem restartFourCriticalAlphaQQProduct11_raw :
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
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic
        q a h0 h1 x1 1 ∈ Icc (26 : ℝ) (27 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x1 hx1
  rw [restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQQProductScalar11_raw q hq x1 hx1
  · exact restartFourCriticalAlphaQQBaseZValue01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQQBaseZSlope01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQQPxBxValue11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1
  · exact restartFourCriticalAlphaQQPxBxSlope11_raw q hq a ha h0 hh0 h1 hh1 x1 hx1

end

end ProofProject
