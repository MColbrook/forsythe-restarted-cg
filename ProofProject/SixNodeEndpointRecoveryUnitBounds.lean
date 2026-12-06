module

public import ProofProject.SixNodeEndpointHarmonicWeights
public import ProofProject.SixNodeRootRectangle
public import ProofProject.ThreeStepBounds
public import ProofProject.ThreeStepUniform

@[expose] public section


/-!
# Uniform lower bounds for the six-node endpoint recovery units

The four recovery units are ratios whose numerators have a fixed positive
spectral lower bound. Along a regular orbit, monotonicity supplies a positive
energy floor and compactness supplies a common upper bound for the four cubic
evaluations. This module gives the elementary scalar comparison and the four
resulting endpoint estimates.
-/

namespace ProofProject

noncomputable section

open Set

/-! ## Scalar ratio comparison -/

theorem div_lowerBound_of_num_den_bounds
    {numMin denMax num den : ℝ}
    (hnumMin : 0 < numMin) (hdenMax : 0 < denMax)
    (hnum : numMin ≤ num) (hden : 0 < den) (hdenUpper : den ≤ denMax) :
    numMin / denMax ≤ num / den := by
  apply (div_le_div_iff₀ hdenMax hden).2
  exact (mul_le_mul_of_nonneg_left hdenUpper hnumMin.le).trans
    (mul_le_mul_of_nonneg_right hnum hdenMax.le)

/-! ## Pointwise bounds at a positive strict phase -/

theorem sixNodeLowerLeftEndpointRecoveryUnit_lowerBound
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (phase : SixNodeFactorPhase lam) {rho sigma energyMin evalMax : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (henergyMin : 0 < energyMin) (henergy : energyMin ≤ phase.energy)
    (hevalMax : 0 < evalMax)
    (heval : |phase.cubic.eval (lam 1)| ≤ evalMax)
    (hunit : 0 < sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma) :
    energyMin * sixNodeNodalWeight lam 1 * (lam 3 - lam 1) /
          (evalMax * (lam 2 - lam 1)) ≤
      sixNodeLowerLeftEndpointRecoveryUnit phase rho sigma := by
  let num := phase.energy * sixNodeNodalWeight lam 1 * (sigma - lam 1)
  let den := phase.cubic.eval (lam 1) * (lam 2 - rho)
  have hc : 0 < sixNodeNodalWeight lam 1 := sixNodeNodalWeight_one_pos hord
  have h31 : 0 < lam 3 - lam 1 :=
    sub_pos.mpr (hord.2.1.trans hord.2.2.1)
  have h21 : 0 < lam 2 - lam 1 := sub_pos.mpr hord.2.1
  have hnumMin :
      0 < energyMin * sixNodeNodalWeight lam 1 * (lam 3 - lam 1) := by
    positivity
  have hdenMax : 0 < evalMax * (lam 2 - lam 1) := mul_pos hevalMax h21
  have hnumPos : 0 < num := by
    dsimp [num]
    exact mul_pos (mul_pos (henergyMin.trans_le henergy) hc)
      (sub_pos.mpr ((hord.2.1.trans hord.2.2.1).trans hsigma.1))
  have hdenPos : 0 < den := by
    have hquot : 0 < num / den := by
      simpa [sixNodeLowerLeftEndpointRecoveryUnit, num, den] using hunit
    rcases div_pos_iff.mp hquot with hsame | hsame
    · exact hsame.2
    · exact False.elim ((not_lt_of_ge hnumPos.le) hsame.1)
  have hnumLower :
      energyMin * sixNodeNodalWeight lam 1 * (lam 3 - lam 1) ≤ num := by
    dsimp [num]
    have hsigmaLower : lam 3 - lam 1 ≤ sigma - lam 1 :=
      sub_le_sub_right hsigma.1.le (lam 1)
    have hfirst :
        energyMin * sixNodeNodalWeight lam 1 ≤
          phase.energy * sixNodeNodalWeight lam 1 :=
      mul_le_mul_of_nonneg_right henergy hc.le
    exact mul_le_mul hfirst hsigmaLower h31.le
      (mul_nonneg (henergyMin.trans_le henergy).le hc.le)
  have hdenUpper : den ≤ evalMax * (lam 2 - lam 1) := by
    dsimp [den]
    calc
      phase.cubic.eval (lam 1) * (lam 2 - rho) ≤
          |phase.cubic.eval (lam 1)| * (lam 2 - rho) := by
        exact mul_le_mul_of_nonneg_right (le_abs_self _)
          (sub_pos.mpr hrho.2).le
      _ ≤ evalMax * (lam 2 - lam 1) := by
        exact mul_le_mul heval
          (sub_le_sub_left hrho.1.le (lam 2))
          (sub_pos.mpr hrho.2).le hevalMax.le
  simpa [sixNodeLowerLeftEndpointRecoveryUnit, num, den] using
    div_lowerBound_of_num_den_bounds hnumMin hdenMax hnumLower
      hdenPos hdenUpper

theorem sixNodeLowerRightEndpointRecoveryUnit_lowerBound
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (phase : SixNodeFactorPhase lam) {rho sigma energyMin evalMax : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (henergyMin : 0 < energyMin) (henergy : energyMin ≤ phase.energy)
    (hevalMax : 0 < evalMax)
    (heval : |phase.cubic.eval (lam 2)| ≤ evalMax)
    (hunit : 0 < sixNodeLowerRightEndpointRecoveryUnit phase rho sigma) :
    energyMin * (-sixNodeNodalWeight lam 2) * (lam 3 - lam 2) /
          (evalMax * (lam 2 - lam 1)) ≤
      sixNodeLowerRightEndpointRecoveryUnit phase rho sigma := by
  let num := phase.energy * (-sixNodeNodalWeight lam 2) * (sigma - lam 2)
  let den := phase.cubic.eval (lam 2) * (rho - lam 1)
  have hc : 0 < -sixNodeNodalWeight lam 2 :=
    neg_pos.mpr (sixNodeNodalWeight_two_neg hord)
  have h32 : 0 < lam 3 - lam 2 := sub_pos.mpr hord.2.2.1
  have h21 : 0 < lam 2 - lam 1 := sub_pos.mpr hord.2.1
  have hunitEq :
      sixNodeLowerRightEndpointRecoveryUnit phase rho sigma = num / den := by
    dsimp [sixNodeLowerRightEndpointRecoveryUnit, num, den]
    ring
  have hnumMin :
      0 < energyMin * (-sixNodeNodalWeight lam 2) * (lam 3 - lam 2) := by
    positivity
  have hdenMax : 0 < evalMax * (lam 2 - lam 1) := mul_pos hevalMax h21
  have hnumPos : 0 < num := by
    dsimp [num]
    exact mul_pos (mul_pos (henergyMin.trans_le henergy) hc)
      (sub_pos.mpr (hord.2.2.1.trans hsigma.1))
  have hdenPos : 0 < den := by
    have hquot : 0 < num / den := by rw [← hunitEq]; exact hunit
    rcases div_pos_iff.mp hquot with hsame | hsame
    · exact hsame.2
    · exact False.elim ((not_lt_of_ge hnumPos.le) hsame.1)
  have hnumLower :
      energyMin * (-sixNodeNodalWeight lam 2) * (lam 3 - lam 2) ≤ num := by
    dsimp [num]
    have hsigmaLower : lam 3 - lam 2 ≤ sigma - lam 2 :=
      sub_le_sub_right hsigma.1.le (lam 2)
    have hfirst :
        energyMin * (-sixNodeNodalWeight lam 2) ≤
          phase.energy * (-sixNodeNodalWeight lam 2) :=
      mul_le_mul_of_nonneg_right henergy hc.le
    exact mul_le_mul hfirst hsigmaLower h32.le
      (mul_nonneg (henergyMin.trans_le henergy).le hc.le)
  have hdenUpper : den ≤ evalMax * (lam 2 - lam 1) := by
    dsimp [den]
    calc
      phase.cubic.eval (lam 2) * (rho - lam 1) ≤
          |phase.cubic.eval (lam 2)| * (rho - lam 1) := by
        exact mul_le_mul_of_nonneg_right (le_abs_self _)
          (sub_pos.mpr hrho.1).le
      _ ≤ evalMax * (lam 2 - lam 1) := by
        exact mul_le_mul heval
          (sub_le_sub_right hrho.2.le (lam 1))
          (sub_pos.mpr hrho.1).le hevalMax.le
  rw [hunitEq]
  exact div_lowerBound_of_num_den_bounds hnumMin hdenMax hnumLower
    hdenPos hdenUpper

theorem sixNodeUpperLeftEndpointRecoveryUnit_lowerBound
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (phase : SixNodeFactorPhase lam) {rho sigma energyMin evalMax : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (henergyMin : 0 < energyMin) (henergy : energyMin ≤ phase.energy)
    (hevalMax : 0 < evalMax)
    (heval : |phase.cubic.eval (lam 3)| ≤ evalMax)
    (hunit : 0 < sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma) :
    energyMin * sixNodeNodalWeight lam 3 * (lam 3 - lam 2) /
          (evalMax * (lam 4 - lam 3)) ≤
      sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma := by
  let num := phase.energy * sixNodeNodalWeight lam 3 * (lam 3 - rho)
  let den := (-phase.cubic.eval (lam 3)) * (lam 4 - sigma)
  have hc : 0 < sixNodeNodalWeight lam 3 := sixNodeNodalWeight_three_pos hord
  have h32 : 0 < lam 3 - lam 2 := sub_pos.mpr hord.2.2.1
  have h43 : 0 < lam 4 - lam 3 := sub_pos.mpr hord.2.2.2.1
  have hcubic : phase.cubic.eval (lam 3) ≠ 0 := by
    intro hzero
    simp [sixNodeUpperLeftEndpointRecoveryUnit, hzero] at hunit
  have hunitEq :
      sixNodeUpperLeftEndpointRecoveryUnit phase rho sigma = num / den := by
    dsimp [sixNodeUpperLeftEndpointRecoveryUnit, num, den]
    field_simp [hcubic, (sub_pos.mpr hsigma.2).ne']
    ring
  have hnumMin :
      0 < energyMin * sixNodeNodalWeight lam 3 * (lam 3 - lam 2) := by
    positivity
  have hdenMax : 0 < evalMax * (lam 4 - lam 3) := mul_pos hevalMax h43
  have hnumPos : 0 < num := by
    dsimp [num]
    exact mul_pos (mul_pos (henergyMin.trans_le henergy) hc)
      (sub_pos.mpr (hrho.2.trans hord.2.2.1))
  have hdenPos : 0 < den := by
    have hquot : 0 < num / den := by rw [← hunitEq]; exact hunit
    rcases div_pos_iff.mp hquot with hsame | hsame
    · exact hsame.2
    · exact False.elim ((not_lt_of_ge hnumPos.le) hsame.1)
  have hnumLower :
      energyMin * sixNodeNodalWeight lam 3 * (lam 3 - lam 2) ≤ num := by
    dsimp [num]
    have hrhoLower : lam 3 - lam 2 ≤ lam 3 - rho :=
      sub_le_sub_left hrho.2.le (lam 3)
    have hfirst :
        energyMin * sixNodeNodalWeight lam 3 ≤
          phase.energy * sixNodeNodalWeight lam 3 :=
      mul_le_mul_of_nonneg_right henergy hc.le
    exact mul_le_mul hfirst hrhoLower h32.le
      (mul_nonneg (henergyMin.trans_le henergy).le hc.le)
  have hdenUpper : den ≤ evalMax * (lam 4 - lam 3) := by
    dsimp [den]
    calc
      (-phase.cubic.eval (lam 3)) * (lam 4 - sigma) ≤
          |-phase.cubic.eval (lam 3)| * (lam 4 - sigma) := by
        exact mul_le_mul_of_nonneg_right (le_abs_self _)
          (sub_pos.mpr hsigma.2).le
      _ = |phase.cubic.eval (lam 3)| * (lam 4 - sigma) := by rw [abs_neg]
      _ ≤ evalMax * (lam 4 - lam 3) := by
        exact mul_le_mul heval
          (sub_le_sub_left hsigma.1.le (lam 4))
          (sub_pos.mpr hsigma.2).le hevalMax.le
  rw [hunitEq]
  exact div_lowerBound_of_num_den_bounds hnumMin hdenMax hnumLower
    hdenPos hdenUpper

theorem sixNodeUpperRightEndpointRecoveryUnit_lowerBound
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (phase : SixNodeFactorPhase lam) {rho sigma energyMin evalMax : ℝ}
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (henergyMin : 0 < energyMin) (henergy : energyMin ≤ phase.energy)
    (hevalMax : 0 < evalMax)
    (heval : |phase.cubic.eval (lam 4)| ≤ evalMax)
    (hunit : 0 < sixNodeUpperRightEndpointRecoveryUnit phase rho sigma) :
    energyMin * (-sixNodeNodalWeight lam 4) * (lam 4 - lam 2) /
          (evalMax * (lam 4 - lam 3)) ≤
      sixNodeUpperRightEndpointRecoveryUnit phase rho sigma := by
  let num := phase.energy * (-sixNodeNodalWeight lam 4) * (lam 4 - rho)
  let den := (-phase.cubic.eval (lam 4)) * (sigma - lam 3)
  have hc : 0 < -sixNodeNodalWeight lam 4 :=
    neg_pos.mpr (sixNodeNodalWeight_four_neg hord)
  have h42 : 0 < lam 4 - lam 2 :=
    sub_pos.mpr (hord.2.2.1.trans hord.2.2.2.1)
  have h43 : 0 < lam 4 - lam 3 := sub_pos.mpr hord.2.2.2.1
  have hcubic : phase.cubic.eval (lam 4) ≠ 0 := by
    intro hzero
    simp [sixNodeUpperRightEndpointRecoveryUnit, hzero] at hunit
  have hunitEq :
      sixNodeUpperRightEndpointRecoveryUnit phase rho sigma = num / den := by
    dsimp [sixNodeUpperRightEndpointRecoveryUnit, num, den]
    field_simp [hcubic, (sub_pos.mpr hsigma.1).ne']
  have hnumMin :
      0 < energyMin * (-sixNodeNodalWeight lam 4) * (lam 4 - lam 2) := by
    positivity
  have hdenMax : 0 < evalMax * (lam 4 - lam 3) := mul_pos hevalMax h43
  have hnumPos : 0 < num := by
    dsimp [num]
    exact mul_pos (mul_pos (henergyMin.trans_le henergy) hc)
      (sub_pos.mpr (hrho.2.trans
        (hord.2.2.1.trans hord.2.2.2.1)))
  have hdenPos : 0 < den := by
    have hquot : 0 < num / den := by rw [← hunitEq]; exact hunit
    rcases div_pos_iff.mp hquot with hsame | hsame
    · exact hsame.2
    · exact False.elim ((not_lt_of_ge hnumPos.le) hsame.1)
  have hnumLower :
      energyMin * (-sixNodeNodalWeight lam 4) * (lam 4 - lam 2) ≤ num := by
    dsimp [num]
    have hrhoLower : lam 4 - lam 2 ≤ lam 4 - rho :=
      sub_le_sub_left hrho.2.le (lam 4)
    have hfirst :
        energyMin * (-sixNodeNodalWeight lam 4) ≤
          phase.energy * (-sixNodeNodalWeight lam 4) :=
      mul_le_mul_of_nonneg_right henergy hc.le
    exact mul_le_mul hfirst hrhoLower h42.le
      (mul_nonneg (henergyMin.trans_le henergy).le hc.le)
  have hdenUpper : den ≤ evalMax * (lam 4 - lam 3) := by
    dsimp [den]
    calc
      (-phase.cubic.eval (lam 4)) * (sigma - lam 3) ≤
          |-phase.cubic.eval (lam 4)| * (sigma - lam 3) := by
        exact mul_le_mul_of_nonneg_right (le_abs_self _)
          (sub_pos.mpr hsigma.1).le
      _ = |phase.cubic.eval (lam 4)| * (sigma - lam 3) := by rw [abs_neg]
      _ ≤ evalMax * (lam 4 - lam 3) := by
        exact mul_le_mul heval
          (sub_le_sub_right hsigma.2.le (lam 3))
          (sub_pos.mpr hsigma.1).le hevalMax.le
  rw [hunitEq]
  exact div_lowerBound_of_num_den_bounds hnumMin hdenMax hnumLower
    hdenPos hdenUpper

end

end ProofProject
