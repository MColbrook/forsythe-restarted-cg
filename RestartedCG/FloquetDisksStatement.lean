module

public import Mathlib

@[expose] public section


open Metric Set

namespace ForsytheCG

/-- Centres and radii of the four circles in (S.7.4c). -/
noncomputable def floquetDiskCentre (T : ℝ) : Fin 4 → ℝ :=
  ![Real.exp (-T), 1, Real.exp T, Real.exp (2*T)]

noncomputable def floquetDiskRadius : Fin 4 → ℝ := ![1/64, 1/16, 1/16, 1/16]

/-- The four Riesz disks are disjoint and lie in the positive half-plane.
The stable and complementary moduli give the two contour rates in S.7. -/
def PrescribedFloquetDisks : Prop :=
  ∀ T : ℝ, 3/2 < T → T < 2 →
    let c := floquetDiskCentre T
    let r := floquetDiskRadius
    (∀ i j, i ≠ j → Disjoint (closedBall (c i : ℂ) (r i)) (closedBall (c j : ℂ) (r j))) ∧
    (∀ i z, z ∈ closedBall (c i : ℂ) (r i) → 0 < z.re) ∧
    (∀ z, z ∈ closedBall (c 0 : ℂ) (r 0) → ‖z‖ < Real.exp (-(7*T/8))) ∧
    (∀ i, i ≠ 0 → ∀ z, z ∈ closedBall (c i : ℂ) (r i) → Real.exp (-(T/8)) < ‖z‖)

end ForsytheCG
