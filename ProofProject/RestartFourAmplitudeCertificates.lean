module

public import ProofProject.RestartFourCriticalNumericalPackage

@[expose] public section


/-!
# Restart-four amplitude margins

The two amplitude bounds use only the already factored normal cells and one
new upper enclosure for the common positive directional rate.
-/

namespace ProofProject

noncomputable section

open Set

private theorem restartFourCritical_normalZero_upper
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    restartFourDirectNormal q a 0 ≤ (-664656 / 1000 : ℝ) := by
  rw [restartFourDirectNormal_eq_plusArithmetic hq ha]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  exact (restartFourCritical_alphaDeriv_normal0_raw q hq' a ha'
    _ (restartFourCritical_externalZero_mem hq)).2

private theorem restartFourCritical_normalOne_lower
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    (77 / 1000 : ℝ) ≤ restartFourDirectNormal q a 1 := by
  rw [restartFourDirectNormal_eq_plusArithmetic hq ha]
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  exact (restartFourCritical_alphaDeriv_normal1_raw q hq' a ha'
    _ (restartFourCritical_externalOne_mem hq)).1

theorem restartFourCriticalAmplitude_zero_certified
    (hb : RestartFourCriticalAlphaBounds)
    (q : ℝ) (hq : q ∈ restartFourQInterval) :
    1 / (2 : ℝ) ^ 15 < restartFourCriticalAmplitudeBranch hb q 0 := by
  let a := restartFourCriticalAlpha hb q
  have ha : a ∈ restartFourAlphaInterval :=
    (restartFourCriticalAlpha_spec hb hq).1
  have hrpos := restartFourCritical_rateZero_certified q hq a ha
  have hrupper := restartFourCritical_rateZero_upper_certified q hq a ha
  have hn := restartFourCritical_normalOne_lower hq ha
  unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
  simp only [restartFourCriticalDirection]
  change 1 / (2 : ℝ) ^ 15 <
    2 * restartFourDirectNormal q a 1 /
      restartFourCriticalDirectionalRate q a 0
  apply (lt_div_iff₀ hrpos).2
  norm_num at hn ⊢
  nlinarith

theorem restartFourCriticalAmplitude_one_certified
    (hb : RestartFourCriticalAlphaBounds)
    (q : ℝ) (hq : q ∈ restartFourQInterval) :
    1 / 4 < restartFourCriticalAmplitudeBranch hb q 1 := by
  let a := restartFourCriticalAlpha hb q
  have ha : a ∈ restartFourAlphaInterval :=
    (restartFourCriticalAlpha_spec hb hq).1
  have hrpos := restartFourCritical_rateZero_certified q hq a ha
  have hrupper := restartFourCritical_rateZero_upper_certified q hq a ha
  have hn := restartFourCritical_normalZero_upper hq ha
  unfold restartFourCriticalAmplitudeBranch restartFourCriticalAmplitude
  simp only [restartFourCriticalDirection]
  change 1 / 4 <
    2 * (-restartFourDirectNormal q a 0) /
      restartFourCriticalDirectionalRate q a 0
  apply (lt_div_iff₀ hrpos).2
  norm_num at hn ⊢
  nlinarith

end

end ProofProject
