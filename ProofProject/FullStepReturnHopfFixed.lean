module

public import ProofProject.FullStepReturnLinearization
public import ProofProject.HopfHarmonicLinearPicard

@[expose] public section


/-!
# The Hopf plane is fixed by the full-period return derivative

An explicit harmonic solution of the linear Volterra equation, together with
the derivative-identification theorem for the nonlinear Picard branch, shows
that both real directions of a Hopf pair are fixed by the full-period return.
-/

namespace ProofProject

noncomputable section

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- The second vector in a real Hopf pair is fixed by the nonlinear
full-period return derivative. -/
theorem fullStepReturnLinearization_hopf_second
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0)
    (u v : E) (omega : ℝ) (homega : 0 < omega)
    (hu : fderiv ℝ (fun x : E ↦ G (0, x)) 0 u = -(omega • v))
    (hv : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v = omega • u) :
    fullStepReturnLinearization G hG hzero (hopfBasePeriod omega) v = v := by
  let A : E →L[ℝ] E := fderiv ℝ (fun x : E ↦ G (0, x)) 0
  apply fullStepReturnLinearization_apply_eq_of_linearPicard
    G hG hzero (hopfBasePeriod omega) v
      (hopfHarmonicUnitTimeCurve u v)
  · exact hopfHarmonicUnitTimeCurve_linearPicard
      A u v omega homega (by simpa only [A] using hu)
        (by simpa only [A] using hv)
  · exact hopfHarmonicUnitTimeCurve_endpoint u v

/-- The first vector in a real Hopf pair is also fixed by the nonlinear
full-period return derivative. -/
theorem fullStepReturnLinearization_hopf_first
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0)
    (u v : E) (omega : ℝ) (homega : 0 < omega)
    (hu : fderiv ℝ (fun x : E ↦ G (0, x)) 0 u = -(omega • v))
    (hv : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v = omega • u) :
    fullStepReturnLinearization G hG hzero (hopfBasePeriod omega) u = u := by
  let A : E →L[ℝ] E := fderiv ℝ (fun x : E ↦ G (0, x)) 0
  apply fullStepReturnLinearization_apply_eq_of_linearPicard
    G hG hzero (hopfBasePeriod omega) u
      (hopfHarmonicUnitTimeCurve (-v) u)
  · apply hopfHarmonicUnitTimeCurve_linearPicard A (-v) u omega homega
    · change A (-v) = -(omega • u)
      rw [map_neg, hv]
    · change A u = omega • (-v)
      rw [hu, smul_neg]
  · exact hopfHarmonicUnitTimeCurve_endpoint (-v) u

/-- The full-period return fixes every real linear combination of the Hopf
pair. -/
theorem fullStepReturnLinearization_hopf_plane
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0)
    (u v : E) (omega : ℝ) (homega : 0 < omega)
    (hu : fderiv ℝ (fun x : E ↦ G (0, x)) 0 u = -(omega • v))
    (hv : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v = omega • u)
    (a b : ℝ) :
    fullStepReturnLinearization G hG hzero (hopfBasePeriod omega)
        (a • u + b • v) = a • u + b • v := by
  rw [map_add, map_smul, map_smul,
    fullStepReturnLinearization_hopf_first G hG hzero u v omega homega hu hv,
    fullStepReturnLinearization_hopf_second G hG hzero u v omega homega hu hv]

/-- Choosing the second vector of a real Hopf pair as shooting direction
solves the amplitude-divided shooting equation at zero amplitude.  The two
gauge components vanish at the base independently of the chosen gauges. -/
theorem amplitudeDividedEquation_hopfShooting_hopf_base
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0)
    (u v : E) (omega : ℝ) (homega : 0 < omega)
    (hu : fderiv ℝ (fun x : E ↦ G (0, x)) 0 u = -(omega • v))
    (hv : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v = omega • u)
    (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) :
    amplitudeDividedEquation
        (hopfShootingRaw G hG hzero (hopfBasePeriod omega) v ℓ₁ ℓ₂)
        (0, (((0, hopfBasePeriod omega), 0) : HopfShootingUnknown E)) = 0 := by
  rw [amplitudeDividedEquation_hopfShooting_base]
  rw [fullStepReturnLinearization_hopf_second
    G hG hzero u v omega homega hu hv]
  simp

end

end ProofProject
