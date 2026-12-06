module

public import ProofProject.RestartFourCriticalAlphaQVC11
public import ProofProject.RestartFourCriticalAlphaQNormalRatioProduct01

@[expose] public section


namespace ProofProject

noncomputable section

open Set

private theorem restartFourCriticalAlphaQNormalRatioProductScalar11_raw :
    ∀ normal ∈ Icc (77 / 1000 : ℝ) (78 / 1000 : ℝ),
    ∀ normalq ∈ Icc (358724 / 10000000 : ℝ) (358727 / 10000000 : ℝ),
    ∀ ratio ∈ Icc (67468 / 1000 : ℝ) (67470 / 1000 : ℝ),
    ∀ ratioq ∈ Icc (-591 / 100000 : ℝ) (-584 / 100000 : ℝ),
    restartFourNormalRatioProductQScalarCellsArithmetic
        normal normalq ratio ratioq ∈ Icc (241 / 100 : ℝ) (243 / 100 : ℝ) := by
  simp only [restartFourNormalRatioProductQScalarCellsArithmetic,
    RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQNormalRatioProduct11_raw :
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
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
        q a h0 h1 x1 1 ∈ Icc (241 / 100 : ℝ) (243 / 100 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x1 hx1
  rw [restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQNormalRatioProductScalar11_raw
  · exact restartFourCritical_alphaDeriv_normal1_raw q hq a ha x1 hx1
  · exact restartFourCriticalAlphaQNormal1_raw q hq a ha x1 hx1
  · exact restartFourCriticalAlphaQRatioValue01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQRatioSlope01_raw q hq a ha h0 hh0 h1 hh1

end

end ProofProject
