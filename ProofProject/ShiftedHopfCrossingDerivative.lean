module

public import ProofProject.HopfSpectralRootBranch

@[expose] public section


/-!
# Recovering the crossing speed from a shifted scalar germ

The spectral branch itself proves differentiability of the specified scalar
functional: no separate expansion of that functional is needed.
-/

namespace ProofProject

noncomputable section

open Filter

/-- If the scalar functional translated to a base parameter agrees as a germ
with the Hopf crossing expression, then the real spectral derivative is the
standard quotient involving the ordinary derivative of the unshifted
functional at that base parameter. -/
theorem realHopfSpectral_realPartDeriv_eq_shiftedCrossingQuotient
    (H sigma omega : ℝ → ℝ) (q₀ omega₀ dsigma domega : ℝ)
    (hsigma : HasDerivAt sigma dsigma 0)
    (homega : HasDerivAt omega domega 0)
    (hsigma₀ : sigma 0 = 0) (homega₀ : omega 0 = omega₀)
    (hformula : (fun q => H (q₀ + q)) =ᶠ[nhds 0]
      hopfSpectralCrossingExpression sigma omega) :
    dsigma = -deriv H q₀ / (1 + 4 * omega₀ ^ 2) := by
  have hExpr := hopfSpectralCrossingExpression_hasDerivAt
    sigma omega omega₀ dsigma domega hsigma homega hsigma₀ homega₀
  have hshift : HasDerivAt (fun q => H (q₀ + q))
      (-(1 + 4 * omega₀ ^ 2) * dsigma) 0 :=
    hExpr.congr_of_eventuallyEq hformula
  have hsub : HasDerivAt (fun q : ℝ => q - q₀) 1 q₀ := by
    simpa using (hasDerivAt_id (x := q₀)).sub_const q₀
  have hshift' : HasDerivAt (fun q => H (q₀ + q))
      (-(1 + 4 * omega₀ ^ 2) * dsigma) (q₀ - q₀) := by
    simpa using hshift
  have hraw := HasDerivAt.comp
    (h₂ := fun t : ℝ => H (q₀ + t))
    (h := fun q : ℝ => q - q₀) (x := q₀) hshift' hsub
  have hH : HasDerivAt H (-(1 + 4 * omega₀ ^ 2) * dsigma) q₀ := by
    have hHraw := hraw.congr_of_eventuallyEq (by
      filter_upwards [] with q
      change H q = H (q₀ + (q - q₀))
      congr 1
      ring)
    exact hHraw.congr_deriv (mul_one _)
  have hderiv : deriv H q₀ = -(1 + 4 * omega₀ ^ 2) * dsigma :=
    hH.deriv
  have hden : 1 + 4 * omega₀ ^ 2 ≠ 0 := by positivity
  apply (eq_div_iff hden).2
  rw [hderiv]
  ring

end

end ProofProject
