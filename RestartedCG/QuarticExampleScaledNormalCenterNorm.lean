module

public import RestartedCG.QuarticExampleConcreteWeightSpectralNorms
public import RestartedCG.QuarticExampleActualTangentBounds
public import RestartedCG.QuarticExampleActualScalarRateBounds

@[expose] public section


namespace ForsytheCG

open ProofProject

theorem prescribedScaledNormalCenterNorm
    (hb : RestartFourCriticalAlphaBounds)
    {d : RestartFourAlgebraicData} (hdActual : d = restartFourBranchSelectedData hb)
    (hd : IsRestartFourAlgebraicHopfCertificate d) (q : ℝ) (hq : q ∈ restartFourQInterval) :
    ‖prescribedScaledNormalCenter d q‖ + |d.amplitude q 0| + |d.amplitude q 1| <
      (2 : ℝ) ^ (500001 : ℕ) := by
  subst d
  let d := restartFourBranchSelectedData hb
  let nStar : Fin 4 → ℝ := ![0, restartFourCriticalB d q 0,
    restartFourCriticalB d q 1, restartFourCriticalB d q 2]
  obtain ⟨_, hCentre, _⟩ := prescribedActualTangentBounds hb hd q hq
  have hnStar (j : Fin 4) : |nStar j| ≤ (2 : ℝ) ^ 44 := by
    fin_cases j
    · norm_num [nStar]
    · exact hCentre 0
    · exact hCentre 1
    · exact hCentre 2
  have hV : ‖prescribedScaledNormalCenter d q‖ ≤ (2 : ℝ) ^ 98 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    change |prescribedKwt d q (d.alpha q) nStar i| ≤ _
    have h := ((prescribedConcreteWeightSpectralNorms hb hd q hq).1
      nStar ((2 : ℝ) ^ 44) (by positivity) hnStar i).1
    linarith only [h]
  obtain ⟨hMass, _⟩ := prescribedActualScalarRateBounds hb q hq
  change ‖prescribedScaledNormalCenter d q‖ + |d.amplitude q 0| + |d.amplitude q 1| < _
  rw [abs_of_pos (hMass 0).1, abs_of_pos (hMass 1).1]
  calc
    _ ≤ (2 : ℝ) ^ 100 := by linarith only [hV, (hMass 0).2, (hMass 1).2]
    _ < _ := pow_lt_pow_right₀ (by norm_num) (by decide)

end ForsytheCG

#print axioms ForsytheCG.prescribedScaledNormalCenterNorm
