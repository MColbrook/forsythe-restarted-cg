module

public import RestartedCG.QuarticExamplePeriodicParsevalStatement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section


namespace ForsytheCG

/-- The continuous representative of a periodic Fourier derivative is a
classical derivative. The factor is (ik) for period (2π). -/
def PrescribedContinuousFourierDerivative : Prop :=
  ∀ W V : PrescribedPeriodCircle → ℂ, Continuous W → Continuous V →
    (∀ k : ℤ, fourierCoeff V k = (k : ℂ) * Complex.I * fourierCoeff W k) →
    ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ W (s : PrescribedPeriodCircle))
      (V (t : PrescribedPeriodCircle)) t

end ForsytheCG
