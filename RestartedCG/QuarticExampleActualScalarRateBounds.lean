module

public import RestartedCG.QuarticExampleActualScalarRateBoundsStatement
public import ProofProject.RestartFourSpectralRateBounds
public import ProofProject.RestartFourSpectralAlphaBranchBounds

@[expose] public section


namespace ForsytheCG

open ProofProject

private theorem abs_le_of_rational_interval {l r x R : ℝ}
    (h : x ∈ Set.Icc l r) (hl : -R ≤ l) (hr : r ≤ R) : |x| ≤ R :=
  abs_le.mpr ⟨hl.trans h.1, h.2.trans hr⟩

theorem prescribedActualScalarRateBounds : PrescribedActualScalarRateBounds := by
  intro hb q hq
  dsimp only
  let d := restartFourBranchSelectedData hb
  have hRate (a : ℝ) (h g : Fin 2) :
      restartFourTangentRate d q a h g = restartFourDirectTangentRate q a h g :=
    (restartFourDirectTangentRate_eq (restartFourCriticalAlpha hb)
      (restartFourCriticalAmplitudeBranch hb) d.qStar d.omegaStar q a h g).symm
  have hA : d.alpha q = restartFourCriticalAlpha hb q := rfl
  refine ⟨?_, ?_⟩
  · intro g
    fin_cases g
    · have h := restartFourCriticalAmplitude_zero_spectralBounds hb hq
      change 0 < restartFourCriticalAmplitudeBranch hb q 0 ∧
        restartFourCriticalAmplitudeBranch hb q 0 < 1
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    · have h := restartFourCriticalAmplitude_one_spectralBounds hb hq
      change 0 < restartFourCriticalAmplitudeBranch hb q 1 ∧
        restartFourCriticalAmplitudeBranch hb q 1 < 1
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · intro h g
    change |restartFourTangentRate d q (d.alpha q) h g| ≤ (2 : ℝ) ^ 18 ∧
      |deriv (fun a ↦ restartFourTangentRate d q a h g) (d.alpha q)| ≤ (2 : ℝ) ^ 19
    rw [show (fun a ↦ restartFourTangentRate d q a h g) =
      (fun a ↦ restartFourDirectTangentRate q a h g) from funext (fun a ↦ hRate a h g)]
    rw [hRate, hA]
    fin_cases h <;> fin_cases g
    · have h := restartFourDirectTangentRate00_integerBounds hb hq
      have hd := restartFourDirectTangentRateAlpha00_branch_certified hb hq
      exact ⟨abs_le_of_rational_interval h (by norm_num) (by norm_num),
        abs_le_of_rational_interval hd (by norm_num) (by norm_num)⟩
    · have h := restartFourDirectTangentRate01_integerBounds hb hq
      have hd := restartFourDirectTangentRateAlpha01_branch_certified hb hq
      exact ⟨abs_le_of_rational_interval h (by norm_num) (by norm_num),
        abs_le_of_rational_interval hd (by norm_num) (by norm_num)⟩
    · have h := restartFourDirectTangentRate10_integerBounds hb hq
      have hd := restartFourDirectTangentRateAlpha10_branch_certified hb hq
      exact ⟨abs_le_of_rational_interval h (by norm_num) (by norm_num),
        abs_le_of_rational_interval hd (by norm_num) (by norm_num)⟩
    · have h := restartFourDirectTangentRate11_integerBounds hb hq
      have hd := restartFourDirectTangentRateAlpha11_branch_certified hb hq
      exact ⟨abs_le_of_rational_interval h (by norm_num) (by norm_num),
        abs_le_of_rational_interval hd (by norm_num) (by norm_num)⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedActualScalarRateBounds
