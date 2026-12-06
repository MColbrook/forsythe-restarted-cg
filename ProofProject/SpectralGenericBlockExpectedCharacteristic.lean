module

public import ProofProject.SpectralParametricCriticalCharacteristic

@[expose] public section


/-!
# Generic block characteristic from its reduced theta factor

This small bridge composes the dimension-independent Schur reduction with
the scalar theta substitution used by the Hopf germ. It is
kept separate so the degree-elevation construction only has to identify its
actual derivative with the generic block matrix and verify the reduced
three-dimensional theta characteristic.
-/

namespace ProofProject

noncomputable section

open Matrix Polynomial

/-- If the three-dimensional critical theta block has the retained
linear-times-quadratic characteristic polynomial, then the full arbitrary-
restart block has exactly `scalarHopfExpectedCharpoly`. -/
theorem spectralGenericBlockJacobian_charpoly_eq_scalarHopfExpected
    {n : ℕ} (hn : 4 ≤ n)
    (k p : ℝ) (q : Fin (n - 1) → ℝ) (ac : Fin 2 → ℝ)
    (W : Fin (n - 1) → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → Fin (n - 1) → ℝ)
    (thetaTrace thetaConstant : ℝ)
    (htheta :
      (spectralGenericCriticalThetaMatrix
          k p q ac W ell D).charpoly =
        (X - C 2) *
          (X ^ 2 - C thetaTrace * X + C thetaConstant)) :
    (spectralGenericBlockJacobian
        k p q ac W ell D).charpoly =
      scalarHopfExpectedCharpoly n thetaTrace thetaConstant := by
  have hcard : 2 ≤ Fintype.card (Fin (n - 1)) := by
    simp only [Fintype.card_fin]
    omega
  have hgeneric := spectralGenericBlockJacobian_charpoly
    k p q ac W ell D hcard
  rw [hgeneric]
  unfold spectralGenericExpectedCharpoly
  rw [show Fintype.card (Fin (n - 1)) - 2 = n - 3 by
    simp only [Fintype.card_fin]
    omega]
  exact thetaReduced_charpoly_comp_eq_scalarHopfExpectedCharpoly
    n (spectralGenericCriticalThetaMatrix k p q ac W ell D)
      thetaTrace thetaConstant htheta

end

end ProofProject
