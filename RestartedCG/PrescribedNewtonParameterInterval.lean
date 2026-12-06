module

public import RestartedCG.PrescribedNewtonParameterIntervalStatement

@[expose] public section


open ProofProject Set

namespace ForsytheCG

theorem prescribedNewtonParameterInterval : PrescribedNewtonParameterInterval := by
  intro d hd r q hq
  obtain ⟨_,_,_,_,_,_,_,hLeft,hRight,_⟩ := hd
  have hr : r < 1/(2 : ℝ)^41 := by
    have h : r < supplementDyadic (-41) :=
      zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    simpa only [show supplementDyadic (-41) = 1/(2 : ℝ)^41 by norm_num [supplementDyadic]] using h
  rw [restartFourQInterval,interior_Icc]
  exact ⟨by linarith only [hq.1,hLeft,hr],by linarith only [hq.2,hRight,hr]⟩

end ForsytheCG
