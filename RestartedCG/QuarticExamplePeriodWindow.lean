module

public import RestartedCG.QuarticExamplePeriodWindowStatement
public import RestartedCG.QuarticExampleData
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section


namespace ForsytheCG

open ProofProject

theorem prescribedPeriodWindow : PrescribedPeriodWindow := by
  intro d hd μ ν hμ hν
  refine ⟨prescribedParameterWindow d hd μ hμ, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlo, hhi, _⟩ := hd
  have hRadius : prescribedHopfRadius < (1 : ℝ) / 100 := by
    calc
      _ < supplementDyadic (-41) := supplementHopfContractionScalars.2.2.2.1
      _ < _ := by norm_num [supplementDyadic]
  have hνBounds := abs_le.mp hν
  have hΩlo : (371 : ℝ) / 100 < d.omegaStar + ν := by linarith only [hlo, hνBounds.1, hRadius]
  have hΩhi : d.omegaStar + ν < (3734 : ℝ) / 1000 := by linarith only [hhi, hνBounds.2, hRadius]
  have hΩ : 0 < d.omegaStar + ν := by linarith only [hΩlo]
  refine ⟨hΩ, (lt_div_iff₀ hΩ).2 ?_, (div_lt_iff₀ hΩ).2 ?_⟩
  · linarith only [hΩhi, Real.pi_gt_three]
  · linarith only [hΩlo, Real.pi_lt_d2]

end ForsytheCG

#print axioms ForsytheCG.prescribedPeriodWindow
