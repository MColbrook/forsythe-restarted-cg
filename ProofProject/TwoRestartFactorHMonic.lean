module

public import ProofProject.TwoRestartFactorCoordinateReconstruction

@[expose] public section


/-!
# The generic factor tail has the expected monic degree

This file discharges the degree hypothesis used by the exact factor-coordinate
reconstruction. It is purely polynomial algebra and is uniform in the
restart length.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- If the core factor has degree `r + 2` and both phase factors have degree
`r`, then the twice-divided phase product has monic degree `r - 2`. -/
theorem twoRestartPhaseFactorH_isMonicOfDegree
    {r : ℕ} (hr : 4 ≤ r) {Delta A B : ℝ[X]}
    (hDelta : IsMonicOfDegree Delta (r + 2))
    (hA : IsMonicOfDegree A r) (hB : IsMonicOfDegree B r)
    (a : ℝ) :
    IsMonicOfDegree
      (twoRestartPhaseFactorH Delta a A B) (r - 2) := by
  let F := twoRestartPhaseFactorProduct a A B
  let Q := twoRestartPhaseFactorQuotient Delta a A B
  have hF : IsMonicOfDegree F ((1 + r) + r) := by
    dsimp only [F, twoRestartPhaseFactorProduct]
    exact ((isMonicOfDegree_X_sub_one a).mul hA).mul hB
  have hQdegree : Q.natDegree = r - 1 := by
    dsimp only [Q, twoRestartPhaseFactorQuotient]
    rw [natDegree_divByMonic _ hDelta.monic,
      hF.natDegree_eq, hDelta.natDegree_eq]
    omega
  have hDeltaDegree : Delta.degree ≤ F.degree := by
    rw [degree_eq_natDegree hDelta.monic.ne_zero,
      degree_eq_natDegree hF.monic.ne_zero,
      hDelta.natDegree_eq, hF.natDegree_eq]
    exact_mod_cast (by omega : r + 2 ≤ (1 + r) + r)
  have hQmonic : Q.Monic := by
    rw [Monic.def]
    dsimp only [Q, twoRestartPhaseFactorQuotient]
    rw [leadingCoeff_divByMonic_of_monic hDelta.monic hDeltaDegree,
      hF.leadingCoeff_eq]
  have hQ : IsMonicOfDegree Q (r - 1) := ⟨hQdegree, hQmonic⟩
  refine ⟨?_, ?_⟩
  · rw [twoRestartPhaseFactorH,
      natDegree_divByMonic _ (monic_X_sub_C a),
      hQ.natDegree_eq, natDegree_X_sub_C]
    omega
  · rw [Monic.def, twoRestartPhaseFactorH,
      leadingCoeff_divByMonic_of_monic (monic_X_sub_C a)]
    · exact hQ.leadingCoeff_eq
    · rw [degree_eq_natDegree (monic_X_sub_C a).ne_zero,
        degree_eq_natDegree hQ.monic.ne_zero,
        natDegree_X_sub_C, hQ.natDegree_eq]
      exact_mod_cast (by omega : 1 ≤ r - 1)

/-- Exact factor-coordinate reconstruction with the expected monic-degree
data, with no separate hypothesis on the derived tail `H`. -/
theorem twoRestartPhaseFactorCoordinateReconstruction_exact_of_monicDegrees
    {r : ℕ} (hr : 4 ≤ r) {Delta A B : ℝ[X]}
    (hDelta : IsMonicOfDegree Delta (r + 2))
    (hA : IsMonicOfDegree A r) (hB : IsMonicOfDegree B r)
    (a : ℝ)
    (hrem :
      (twoRestartPhaseFactorRemainder Delta a A B).natDegree ≤ 1) :
    twoRestartPhaseFactorCoordinateReconstruction
        (by omega : 2 ≤ r) Delta
        (a, twoRestartPhaseFactorCoordinates
          (by omega : 2 ≤ r) Delta a A B) =
      twoRestartPhaseFactorProduct a A B := by
  exact twoRestartPhaseFactorCoordinateReconstruction_exact
    hr hDelta.monic a A B hrem
      (twoRestartPhaseFactorH_isMonicOfDegree
        hr hDelta hA hB a)

end

end ProofProject
