module

public import ProofProject.RestartFourCriticalAlphaRateArithmetic

@[expose] public section


/-!
# Fixed-alpha q-derivative cells for the restart-four direct normals

The scalar first jet differentiates the direct normal while `alpha` is held
fixed and the external plus root moves with its exact inverse-root derivative.
These two small kernel certificates are reusable inputs for the critical
residual q-partial certificate DAG.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourDirectNormalPlusFixedAlphaQDerivArithmetic
    (q a x : ℝ) : ℝ :=
  (restartFourDirectNormalPlusJet
    ⟨q, 1⟩ ⟨a, 0⟩ ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

macro "restart_four_qpartial_normal_cell_certificate" : tactic =>
  `(tactic| simp only [
      restartFourDirectNormalPlusFixedAlphaQDerivArithmetic,
      restartFourDirectNormalPlusJet,
      restartFourPArithmeticJet,
      restartFourQArithmeticJet,
      restartFourPlusRootQDerivArithmetic,
      restartFourPlusParameterDerivativeArithmetic,
      restartFourRDerivativeArithmetic,
      restartFourRArithmetic,
      RestartFourScalarJet.const,
      RestartFourScalarJet.add,
      RestartFourScalarJet.neg,
      RestartFourScalarJet.sub,
      RestartFourScalarJet.mul,
      RestartFourScalarJet.div,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQNormal0_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDirectNormalPlusFixedAlphaQDerivArithmetic q a x0 ∈
      Icc (184436 / 1000000 : ℝ) (184440 / 1000000 : ℝ) := by
  restart_four_qpartial_normal_cell_certificate

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQNormal1_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDirectNormalPlusFixedAlphaQDerivArithmetic q a x1 ∈
      Icc (358724 / 10000000 : ℝ) (358727 / 10000000 : ℝ) := by
  restart_four_qpartial_normal_cell_certificate

end

end ProofProject
