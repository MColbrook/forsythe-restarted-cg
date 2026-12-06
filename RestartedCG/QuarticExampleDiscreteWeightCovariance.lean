module

public import RestartedCG.QuarticExampleDiscreteWeightCovarianceStatement
public import RestartedCG.QuarticExampleRawCanonicalCovariance
public import RestartedCG.QuarticExampleRawAffineChart

@[expose] public section


open Filter

namespace ForsytheCG

open ProofProject

private theorem cancelDiscreteWeightScaling (n : ℕ) (hn : 1 ≤ n) (z : Fin 7 → ℝ) :
    prescribedWeightScale ((n : ℝ)⁻¹) (prescribedWeightScale n z) = z := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  funext i
  fin_cases i <;> simp [prescribedWeightScale] <;> field_simp <;> ring

private theorem advanceDiscreteWeightScaling (n : ℕ) (hn : 1 ≤ n) (z : Fin 7 → ℝ) :
    prescribedWeightUnscale ((n : ℝ)⁻¹) z = prescribedWeightScale (↑(n + 1) : ℝ) z := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  funext i
  fin_cases i <;> simp [prescribedWeightScale, prescribedWeightUnscale] <;> field_simp <;> ring

theorem prescribedDiscreteWeightCovariance : PrescribedDiscreteWeightCovariance := by
  intro α c v qStar omega d hd
  filter_upwards [restartFourCurrentExactLogRescaledReturn_weight_covariance_eventually hd] with pt h
  intro n hn ht q z w w' hq hmass hP hQ
  have hreturn := prescribedRawCanonicalCovariance α c v qStar omega q w hP hQ
  have hAffine := (prescribedRawAffineChart α c v qStar omega q hq).2.2.2 w hmass
  have hLogReturnGerm := h n hn ht
  unfold prescribedWeightRescaledReturn prescribedLogToScaledWeight
  rw [cancelDiscreteWeightScaling n hn]
  have hin : prescribedJointChartInv d (q, prescribedRawChart d q w) = (q, w) := Prod.ext rfl hAffine
  have he :
      prescribedConjugatedReturn d (q, prescribedRawChart d q w) =
        (q, prescribedRawChart d q (restartFourSelectedSquaredWeightReturn d q w)) := by
    unfold prescribedConjugatedReturn
    simp only [Function.comp_apply, hin, hreturn]
    rfl
  change prescribedWeightUnscale ((n : ℝ)⁻¹)
    (prescribedConjugatedReturn d (q, prescribedRawChart d q w)).2 = _
  rw [he, advanceDiscreteWeightScaling n hn]
  change prescribedWeightScale (↑(n+1) : ℝ) (prescribedRawChart d q
    (restartFourSelectedSquaredWeightReturn d q w)) =
    prescribedWeightScale (↑(n+1) : ℝ) (prescribedRawChart d q
      (restartFourCurrentIntrinsicLogChartToWeight hd q
        (restartFourLogChartScale d q (n+1) (restartFourCurrentExactLogRescaledReturn d hd q n z))))
  rw [hLogReturnGerm]

end ForsytheCG
