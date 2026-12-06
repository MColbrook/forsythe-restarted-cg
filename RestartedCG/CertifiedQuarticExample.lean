module

public import RestartedCG.CertifiedQuarticExampleStatement
public import RestartedCG.PrescribedConfigurationFromRealChart
public import RestartedCG.PrescribedBranchSelection
public import RestartedCG.PrescribedScalarToWeightChartRegularity
public import RestartedCG.PrescribedAdditiveWeightChange
public import RestartedCG.QuarticExampleActualChartAtZero
public import RestartedCG.QuarticExampleLocalWeightedCenterJacobianFromChart
public import RestartedCG.QuarticExampleRealWeightDifferentialAnalytic
public import RestartedCG.QuarticExampleAdditiveWeightDifferentialRows
public import RestartedCG.QuarticExampleConcreteWeightNormalInjective

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem prescribedConfigurationAtFour : CertifiedQuarticExample := by
  let hb := restartFourCriticalAlphaBounds_certified
  let d := restartFourBranchSelectedData hb
  have hd : IsRestartFourAlgebraicHopfCertificate d := prescribedBranchCertificate
  have hAlpha := prescribedBranchAlphaInterior
  have hq := hd.2.2.2.2.2.2.1
  have hSize := prescribedWeightedCenterBelowTimeMagnitude hb (d := d) rfl hd d.qStar hq
  have hReg := prescribedScalarToWeightChartRegularity d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd
  have hL := prescribedRealWeightDifferentialAnalyticFromChart prescribedActualChartAtZero
    d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd hAlpha
  have hRows := prescribedAdditiveWeightDifferentialRowsFromChart prescribedActualChartAtZero
    d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd hAlpha
  have hdEq : restartFourDataOf d.alpha d.amplitude d.tangent d.qStar d.omegaStar = d := rfl
  rw [hdEq] at hRows
  let L := prescribedRealWeightDifferential d d.qStar
  let M := prescribedAdditiveWeightDifferential L (d.amplitude d.qStar)
  have hM : HasPrescribedAdditiveWeightRows d d.qStar M := by
    refine ⟨fun x ↦ (hRows x).1,?_,?_⟩
    · intro x j
      have h := (hRows x).2.1 j
      have hIndex : prescribedCoreNormalChartIndex j = j.succ.castAdd 2 := by fin_cases j <;> rfl
      have hVec : (![x 1,x 2,x 3,x 4] : Fin 4 → ℝ) = fun i ↦ x (i.succ.castAdd 2) := by
        funext i
        fin_cases i <;> rfl
      simpa only [hIndex,hVec,mul_comm,M,L] using h
    · intro x i
      have he : prescribedChartExterior i = Fin.natAdd 5 i := by fin_cases i <;> rfl
      simpa only [he,M,L] using (hRows x).2.2 i
  have hAlphaClosed := (hd.2.2.2.2.2.1 d.qStar hq).2.2.2.1
  have hKernel (n : Fin 4 → ℝ) : prescribedKwt d d.qStar (d.alpha d.qStar) n = 0 → n = 0 :=
    prescribedKwt_eq_zero_imp d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd
      d.qStar (d.alpha d.qStar) hq hAlphaClosed n
  obtain ⟨hIn,hMNorm⟩ := prescribedAdditiveWeightChange hb hd d.qStar hq L hM hKernel
  have hLocal := prescribedLocalWeightedCenterJacobianFromChart prescribedActualChartAtZero
    d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd hAlpha hSize hReg
  exact prescribedConfigurationFromRealChart hb hd hL hIn hMNorm hLocal

end ForsytheCG
