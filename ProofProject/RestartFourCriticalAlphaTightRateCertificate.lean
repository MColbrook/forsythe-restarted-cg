module

public import ProofProject.RestartFourCriticalAlphaRateCertificate
public import ProofProject.RestartFourCriticalAlphaQSharperPartialCertificate
public import ProofProject.RestartFourCriticalAlphaTightPartialScalar

@[expose] public section


/-!
# Tight certified derivative collar for the critical alpha branch
-/

namespace ProofProject
noncomputable section
open Set

private theorem restartFourCriticalAlpha_implicitRatio_tight_raw :
    ∀ fq ∈ Icc (-68117.1 : ℝ) (-68116.6 : ℝ),
    ∀ fa ∈ Icc (-161517 : ℝ) (-161516.5 : ℝ),
    -fq / fa ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ) := by
  set_option leancert.trust "kernel" in checked_multivariate_mem

theorem restartFourCriticalAlpha_deriv_tightBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    deriv (restartFourCriticalAlpha hb) q ∈
      Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ) := by
  rw [restartFourCriticalAlpha_deriv_eq_implicit hb hq]
  exact restartFourCriticalAlpha_implicitRatio_tight_raw
    _ (restartFourCriticalResidual_fixedAlphaQ_sharperBounds hb hq)
    _ (restartFourCriticalResidual_alphaDeriv_transportedTightBounds hb hq)

end
end ProofProject
