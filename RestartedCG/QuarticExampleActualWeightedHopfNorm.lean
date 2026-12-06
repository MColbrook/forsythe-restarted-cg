module

public import RestartedCG.QuarticExampleActualWeightedHopfNormStatement
public import RestartedCG.QuarticExampleActualScalarHopfNorm

@[expose] public section


namespace ForsytheCG

open ProofProject

theorem prescribedActualWeightedHopfNorm : PrescribedActualWeightedHopfNorm := by
  intro hb
  dsimp only
  intro hd T L J v hCoord hT hCov hL hv hEigen
  let d := restartFourBranchSelectedData hb
  let x := T.symm v
  have hTx : T x = v := T.apply_symm_apply v
  have hx : x.ofLp 0 = 1 := by
    rw [← hCoord x, hTx]
    exact hv
  have hEq : prescribedScalarJacobian d d.qStar x = ((d.omegaStar : ℂ) * Complex.I) • x := by
    apply T.injective
    rw [← hCov, map_smul, hTx, hEigen]
  have hNorm := prescribedActualScalarHopfNorm hb hd x hx hEq
  let z := prescribedLogMassScale (d.amplitude d.qStar) x
  have hLz : L z = v := (hT x).symm.trans hTx
  calc
    ‖v‖ = ‖L z‖ := congrArg norm hLz.symm
    _ ≤ ‖L‖ * ‖z‖ := L.le_opNorm _
    _ ≤ (2 : ℝ) ^ 5000 * (2 : ℝ) ^ 142 := mul_le_mul hL hNorm (norm_nonneg _) (by positivity)
    _ < _ := by
      rw [← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) (by decide)

end ForsytheCG

#print axioms ForsytheCG.prescribedActualWeightedHopfNorm
