module

public import RestartedCG.PrescribedComplexVectorCoordinatesStatement

@[expose] public section


namespace ForsytheCG

noncomputable def prescribedHarmonicPairProfile {n : ℕ} (C : PrescribedComplexVectorCoordinates n)
    (v : PeriodicComplexVector n) : C(PrescribedPeriodCircle,PeriodicComplexVector n) :=
  ⟨fun t ↦ fourier 1 t • v + fourier (-1) t • C.conj v,
    ((map_continuous (fourier 1)).smul continuous_const).add
      ((map_continuous (fourier (-1))).smul continuous_const)⟩

/-- The two harmonics form a real continuous profile with exactly the
specified positive and negative Fourier coefficients. -/
def PrescribedHarmonicPair : Prop :=
  ∀ (n : ℕ) (C : PrescribedComplexVectorCoordinates n) (v : PeriodicComplexVector n),
    let P := prescribedHarmonicPairProfile C v
    (∀ θ, C.conj (P θ) = P θ) ∧
    (∀ θ, ‖P θ‖ ≤ 2 * ‖v‖) ∧
    ∀ k, fourierCoeff P k = if k = 1 then v else if k = -1 then C.conj v else 0

end ForsytheCG
