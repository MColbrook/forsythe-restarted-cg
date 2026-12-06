module

public import RestartedCG.CertifiedQuarticExampleStatement
public import RestartedCG.QuarticExampleScaledNormalCenterNorm
public import RestartedCG.QuarticExampleNormalizedTimeJetStatement
public import ProofProject.RestartFourAlgebraicHopfCertificateCertified

@[expose] public section


open Set

namespace ForsytheCG

open ProofProject

theorem prescribedBranchCertificate :
    IsRestartFourAlgebraicHopfCertificate
      (restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified) := by
  let hb := restartFourCriticalAlphaBounds_certified
  let ha := restartFourBranchSpectralArithmeticDerivativeBounds_certified hb
  let hz := restartFourBranchSpectralDerivativeBounds_of_arithmetic hb ha
  let hn := restartFourRemainingNumericalBounds_of_derivativeBounds hb hz
  exact restartFourBranchSelectedData_isCertificate hb restartFourCriticalPositivityBounds_certified hn

theorem prescribedBranchAlphaInterior :
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    d.alpha d.qStar ∈ Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint := by
  intro d
  exact restartFourCriticalAlpha_mem_interior restartFourCriticalAlphaBounds_certified
    prescribedBranchCertificate.2.2.2.2.2.2.1

theorem prescribedWeightedCenterBelowTimeMagnitude
    (hb : RestartFourCriticalAlphaBounds) {d : RestartFourAlgebraicData}
    (hD : d = restartFourBranchSelectedData hb)
    (hd : IsRestartFourAlgebraicHopfCertificate d) (q : ℝ) (hq : q ∈ restartFourQInterval) :
    ‖prescribedWeightedCenter d q‖ < prescribedTimeMagnitude := by
  let V := prescribedScaledNormalCenter d q
  let M := supplementDyadic 500001
  have hV : ‖V‖+|d.amplitude q 0|+|d.amplitude q 1| < M := by
    change _ < (2:ℝ)^(500001:ℤ)
    rw [show (500001:ℤ) = ((500001:ℕ):ℤ) from rfl,zpow_natCast]
    exact prescribedScaledNormalCenterNorm hb hD hd q hq
  have hA := (hd.2.2.2.2.2.1 q hq).2.2.2.1
  have hα : |d.alpha q| ≤ 1 := by
    unfold restartFourAlphaInterval at hA
    exact abs_le.mpr ⟨by linarith only [hA.1],by linarith only [hA.2]⟩
  have h1 : (1:ℝ) ≤ M := by
    simpa only [M,supplementDyadic,zpow_zero] using
      (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℤ) ≤ 500001))
  have hn (i : Fin 4) : ‖V i‖ ≤ M := (norm_le_pi_norm V i).trans (by
    linarith only [hV,abs_nonneg (d.amplitude q 0),abs_nonneg (d.amplitude q 1)])
  have hc (i : Fin 2) : ‖d.amplitude q i‖ ≤ M := by
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |d.amplitude q 0| ≤ M
      linarith only [hV,norm_nonneg V,abs_nonneg (d.amplitude q 1)]
    · change |d.amplitude q 1| ≤ M
      linarith only [hV,norm_nonneg V,abs_nonneg (d.amplitude q 0)]
  have hm : ‖prescribedWeightedCenter d q‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans h1)).mpr
    intro j
    fin_cases j <;>
      first | exact hα.trans h1 | exact hn 0 | exact hn 1 | exact hn 2 | exact hn 3 | exact hc 0 | exact hc 1
  exact hm.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))

end ForsytheCG
