module

public import RestartedCG.FloquetDisksStatement
public import RestartedCG.QuarticExampleFourierStatement

@[expose] public section


open Metric Set

namespace ForsytheCG

/-- The circle containing each of the seven comparison eigenvalues,
in the same order as the Fourier spectrum. -/
def floquetComparisonDisk : Fin 7 → Fin 4 := ![0, 3, 1, 1, 2, 2, 2]

/-- The comparison eigenvalues of the monodromy lie strictly inside
the prescribed disks. Every point outside the disks is separated
from each comparison eigenvalue by at least the stable radius. -/
def PrescribedFloquetSpectralLocations : Prop :=
  ∀ (T ω : ℝ), 3/2 < T → T < 2 → |T*ω - 2*Real.pi| ≤ 1/2048 →
    let c := fun i ↦ (floquetDiskCentre T i : ℂ)
    let r := floquetDiskRadius
    let eig := fun i ↦ Complex.exp ((T : ℂ) * fourierSpectrumValue ω i)
    (∀ j, eig j ∈ ball (c (floquetComparisonDisk j)) (r (floquetComparisonDisk j))) ∧
    (∀ z, (∀ i, z ∉ ball (c i) (r i)) → ∀ j, 1/64 ≤ ‖z-eig j‖)

end ForsytheCG
