module

public import ProofProject.RestartFourCriticalAlphaQRatioSlope01
public import ProofProject.RestartFourCriticalAlphaDerivativeCertificate

@[expose] public section


namespace ProofProject

noncomputable section

open Set

private theorem restartFourCriticalAlphaQNormalRatioProductScalar01_raw :
    ∀ normal ∈ Icc (-664658 / 1000 : ℝ) (-664656 / 1000 : ℝ),
    ∀ normalq ∈ Icc (184436 / 1000000 : ℝ) (184440 / 1000000 : ℝ),
    ∀ ratio ∈ Icc (67468 / 1000 : ℝ) (67470 / 1000 : ℝ),
    ∀ ratioq ∈ Icc (-591 / 100000 : ℝ) (-584 / 100000 : ℝ),
    restartFourNormalRatioProductQScalarCellsArithmetic
        normal normalq ratio ratioq ∈ Icc (162 / 10 : ℝ) (165 / 10 : ℝ) := by
  simp only [restartFourNormalRatioProductQScalarCellsArithmetic,
    RestartFourScalarJet.mul]
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlphaQNormalRatioProduct01_raw :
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
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
        q a h0 h1 x0 1 ∈ Icc (162 / 10 : ℝ) (165 / 10 : ℝ) := by
  intro q hq a ha h0 hh0 h1 hh1 x0 hx0
  rw [restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells]
  apply restartFourCriticalAlphaQNormalRatioProductScalar01_raw
  · exact restartFourCritical_alphaDeriv_normal0_raw q hq a ha x0 hx0
  · exact restartFourCriticalAlphaQNormal0_raw q hq a ha x0 hx0
  · exact restartFourCriticalAlphaQRatioValue01_raw q hq a ha h0 hh0 h1 hh1
  · exact restartFourCriticalAlphaQRatioSlope01_raw q hq a ha h0 hh0 h1 hh1

end

end ProofProject
