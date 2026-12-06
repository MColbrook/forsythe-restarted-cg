module

public import RestartedCG.FloquetDisksStatement

@[expose] public section


open Metric Set

namespace ForsytheCG

/-- Principal powers of the scalar spectral parameter on the four disks. -/
noncomputable def floquetScalarPower (T t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((↑(t/T) : ℂ)*Complex.log z)

/-- The common bounds and the sharper stable and complementary rates
on the four prescribed contours. -/
def FloquetScalarBounds : Prop :=
  ∀ T : ℝ, 3/2 < T → T < 2 →
    let c := fun i ↦ (floquetDiskCentre T i : ℂ)
    let r := floquetDiskRadius
    ∀ i z, z ∈ closedBall (c i) (r i) →
      1/16 < ‖z‖ ∧ ‖z‖ < 128 ∧ ‖Complex.log z‖ < 12 ∧
      (∀ t ∈ Icc (0 : ℝ) T, ‖floquetScalarPower T t z‖ ≤ 128 ∧
        ‖floquetScalarPower T (-t) z‖ ≤ 128) ∧
      (i = 0 → ∀ t, 0 ≤ t → ‖floquetScalarPower T t z‖ ≤ Real.exp (-(7*t/8))) ∧
      (i ≠ 0 → ∀ t, 0 ≤ t → ‖floquetScalarPower T (-t) z‖ ≤ Real.exp (t/8))

end ForsytheCG
