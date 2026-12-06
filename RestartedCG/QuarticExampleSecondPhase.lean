module

public import RestartedCG.QuarticExampleSecondPhaseStatement
public import RestartedCG.QuarticExamplePositivity

@[expose] public section


namespace ForsytheCG

open ProofProject

theorem prescribedSecondCoreWeightMargin : PrescribedSecondCoreWeightMargin := by
  intro d hd q hq a ha i
  let ξ := restartFourCoreRoot d q i
  let α := d.alpha q
  have hgap : 1 / 4 < |ξ - α| := prescribedCoreAlphaGap hd hq i
  have hξ : ξ - α ≠ 0 := abs_pos.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans hgap)
  have htiny : supplementDyadic (-24) < 1 / 8 := by norm_num [supplementDyadic]
  have hratio : (a - α) / (ξ - α) < 1 / 2 := by
    apply (le_abs_self _).trans_lt
    rw [abs_div]
    exact (div_lt_iff₀ ((by norm_num : (0 : ℝ) < 1 / 4).trans hgap)).mpr
      (by linarith only [ha.trans_lt htiny, hgap])
  have hrel : ξ - a = (1 - (a - α) / (ξ - α)) * (ξ - α) := by
    field_simp [hξ]
    ring
  have hfac : restartFourWeightQ d q a i =
      (1 - (a - α) / (ξ - α)) * restartFourWeightQ d q α i := by
    unfold restartFourWeightQ
    change (ξ - a) * _ / _ = (1 - (a - α) / (ξ - α)) * ((ξ - α) * _ / _)
    rw [hrel]
    ring
  obtain ⟨_, _, _, _, _, hdata, _⟩ := hd
  obtain ⟨_, _, _, _, _, _, _, hw, _⟩ := hdata q hq
  have hwα : 1 / (2 : ℝ) ^ 19 < restartFourWeightQ d q α i := (hw i).2.1
  have hwpos : 0 < restartFourWeightQ d q α i := (by norm_num : (0 : ℝ) < 1 / 2 ^ 19).trans hwα
  rw [hfac]
  calc
    _ = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 19) := by norm_num [supplementDyadic]
    _ < (1 / 2 : ℝ) * restartFourWeightQ d q α i := mul_lt_mul_of_pos_left hwα (by norm_num)
    _ < _ := mul_lt_mul_of_pos_right (by linarith only [hratio]) hwpos

end ForsytheCG