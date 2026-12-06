module

public import RestartedCG.PrescribedVectorFourierStatement

@[expose] public section


namespace ForsytheCG

/-- The finite Euclidean real inclusion, real part and conjugation used
by the periodic Fourier realization. -/
structure PrescribedComplexVectorCoordinates (n : ℕ) where
  ofReal : PeriodicRealVector n →L[ℝ] PeriodicComplexVector n
  re : PeriodicComplexVector n →L[ℝ] PeriodicRealVector n
  conj : PeriodicComplexVector n →L[ℝ] PeriodicComplexVector n
  ofReal_apply : ∀ v i, (ofReal v).ofLp i = ((v.ofLp i : ℝ) : ℂ)
  re_apply : ∀ v i, (re v).ofLp i = (v.ofLp i).re
  conj_apply : ∀ v i, (conj v).ofLp i = star (v.ofLp i)
  ofReal_isometry : ∀ v, ‖ofReal v‖ = ‖v‖
  re_norm : ‖re‖ ≤ 1
  conj_isometry : ∀ v, ‖conj v‖ = ‖v‖
  conj_smul : ∀ c : ℂ, ∀ v, conj (c • v) = star c • conj v
  conj_invol : Function.Involutive conj
  re_ofReal : ∀ v, re (ofReal v) = v
  ofReal_re : ∀ v, conj v = v → ofReal (re v) = v

end ForsytheCG
